import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
# A reduction to requests resisting selection from opposite labels

Greedy selection of single rows can fail even before the first choice.
Select disjoint pairs instead. Different advice columns may predict
both bits of different pairs correctly. No common clean subset is needed.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open ComplexityTheory

/-- Only requests for which every sufficiently large matching of opposite
labels has an advice column whose mean product exceeds m² remain. -/
def H1 : Prop :=
  let wins := fun (L : DecisionProblem)
      (t : (List Bool × List Bool → Bool) × Polynomial ℕ) =>
    ∃ n : ℕ,
      let m := 6 * (n+1)
      let z := (t.2.eval n + 2)^2
      ∃ U B : Finset (List Bool),
        (∀ a, a ∈ U ↔ a.length ≤ z) ∧ U.card < 2^(z+1) ∧
        (∀ y ∈ B, y.length = n) ∧ B.card = m*m*(z+1) ∧
        let score := fun (f : DecisionProblem) =>
          ∑ a ∈ U, ∏ y ∈ B, if t.1 (a,y) = f y then m+1 else m-1
        B.powerset.card * score L ≤
          ∑ D ∈ B.powerset, score (fun y => decide (y ∈ D))
  let paired := fun (L : DecisionProblem)
      (t : (List Bool × List Bool → Bool) × Polynomial ℕ) =>
    ∃ n : ℕ,
      let m := 6*(n+1)
      let z := (t.2.eval n+2)^2
      ∃ W : Finset (List Bool), ∃ f : List Bool × Bool → List Bool,
        m*m*(z+1) ≤ 2*W.card ∧
        Set.InjOn f ↑(W ×ˢ (Finset.univ : Finset Bool)) ∧
        (∀ w ∈ W, ∀ b, (f (w,b)).length = n ∧ L (f (w,b)) = b) ∧
        ∀ a : List Bool, a.length ≤ z →
          (∑ w ∈ W, (if t.1 (a,f (w,false)) = false then m+1 else m-1) *
            (if t.1 (a,f (w,true)) = true then m+1 else m-1)) ≤ W.card*m^2
  ∃ L : DecisionProblem, L ∈ NP ∧
    ∀ t : (List Bool × List Bool → Bool) × Polynomial ℕ,
      IsPolyTime t.1 → ¬ paired L t → wins L t

/-- Selection is independent of the running time of the predictor. -/
def H2 : Prop :=
  let wins := fun (L : DecisionProblem)
      (t : (List Bool × List Bool → Bool) × Polynomial ℕ) =>
    ∃ n : ℕ,
      let m := 6 * (n+1)
      let z := (t.2.eval n + 2)^2
      ∃ U B : Finset (List Bool),
        (∀ a, a ∈ U ↔ a.length ≤ z) ∧ U.card < 2^(z+1) ∧
        (∀ y ∈ B, y.length = n) ∧ B.card = m*m*(z+1) ∧
        let score := fun (f : DecisionProblem) =>
          ∑ a ∈ U, ∏ y ∈ B, if t.1 (a,y) = f y then m+1 else m-1
        B.powerset.card * score L ≤
          ∑ D ∈ B.powerset, score (fun y => decide (y ∈ D))
  let paired := fun (L : DecisionProblem)
      (t : (List Bool × List Bool → Bool) × Polynomial ℕ) =>
    ∃ n : ℕ,
      let m := 6*(n+1)
      let z := (t.2.eval n+2)^2
      ∃ W : Finset (List Bool), ∃ f : List Bool × Bool → List Bool,
        m*m*(z+1) ≤ 2*W.card ∧
        Set.InjOn f ↑(W ×ˢ (Finset.univ : Finset Bool)) ∧
        (∀ w ∈ W, ∀ b, (f (w,b)).length = n ∧ L (f (w,b)) = b) ∧
        ∀ a : List Bool, a.length ≤ z →
          (∑ w ∈ W, (if t.1 (a,f (w,false)) = false then m+1 else m-1) *
            (if t.1 (a,f (w,true)) = true then m+1 else m-1)) ≤ W.card*m^2
  ∀ L : DecisionProblem, ∀ t : (List Bool × List Bool → Bool) × Polynomial ℕ,
    paired L t → wins L t

-- Reuse the singleton construction and exact-table lemma from the local
-- F.H3 proof and the dyadic sum estimate from D.H2. These are separate
-- checker modules, so the local names are scoped to this reduction.
open Finset

/-- A reference cover with a singleton block per known positive. -/
lemma singletons (T : Finset (List Bool)) :
    ∃ C : ℕ → Finset (List Bool),
      (∀ y ∈ T, 1 ≤ ((range T.card).filter (fun k => y ∈ C k)).card) ∧
      ∀ k < T.card, ∀ x ∈ C k, ∀ y ∈ C k, x = y := by
  let f := T.equivFin
  let C := fun k : ℕ =>
    if h : k < T.card then {(f.symm ⟨k,h⟩).val} else (∅ : Finset (List Bool))
  refine ⟨C,?_,?_⟩
  · intro y hy
    let a : T := ⟨y,hy⟩
    apply card_pos.mpr
    refine ⟨(f a).val,mem_filter.mpr ⟨mem_range.mpr (f a).isLt,?_⟩⟩
    unfold C
    rw [dif_pos (f a).isLt]
    change y ∈ ({(f.symm (f a)).val} : Finset (List Bool))
    rw [f.symm_apply_apply]
    exact mem_singleton_self _
  · intro k hk x hx y hy
    unfold C at hx hy
    rw [dif_pos hk,mem_singleton] at hx hy
    exact hx.trans hy.symm

/-- The cover formulation loses no generality. A complete table is a
special case with no additional positives allowed. -/
lemma complete_table (h : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1) :
    OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  classical
  obtain ⟨lib,c,pos,load,stop⟩ := h
  have repr (i : ℕ) : ∃ q : Polynomial ℕ, ∃ V : List Bool × List Bool → Bool,
      IsPolyTime V ∧ ∀ y, (lib i).val y = true ↔
        ∃ w : List Bool, w.length ≤ q.eval y.length ∧ V (y,w) = true := (lib i).property
  choose q V time spec using repr
  refine ⟨q,V,time,c,pos,load,?_⟩
  intro S eligible
  obtain ⟨d,i,E,paid,good⟩ := stop S eligible
  refine ⟨d,i,E,paid,?_⟩
  intro j hj free
  obtain ⟨n,U,B,pool,small,rows,size,score⟩ := good j hj free
  let A := B.filter (fun y => (lib i).val y = true)
  obtain ⟨C,hits,one⟩ := singletons A
  refine ⟨n,U,B,A,pool,small,rows,size,filter_subset _ _,?_,
    0,1,A.card,C,by decide,by simp,?_,?_,?_⟩
  · intro y hy
    exact (spec i y).mp (mem_filter.mp hy).2
  · intro y hy yes
    exact hits y (mem_filter.mpr ⟨hy,(spec i y).mpr yes⟩)
  · intro k hk x hx y hy _ _
    exact one k hk x hx y hy
  · let m := 6 * (n+1)
    let value := fun f : DecisionProblem =>
      ∑ a ∈ U, ∏ y ∈ B, if (S j).1 (a,y) = f y then m+1 else m-1
    have exactScore : value (fun y => decide (y ∈ A)) = value (lib i).val := by
      apply sum_congr rfl
      intro a _
      apply prod_congr rfl
      intro y hy
      simp [A,hy]
    simp only [pow_zero, Nat.mul_one]
    change B.powerset.card * value (fun y => decide (y ∈ A)) ≤
      ∑ D ∈ B.powerset, value (fun y => decide (y ∈ D))
    rw [exactScore]
    exact score


lemma dyadic_load (n d : ℕ) : (∑ i ∈ range n, d / 2^(i+1)) ≤ d := by
  induction n generalizing d with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    have small := ih (d / 2)
    simp only [Nat.div_div_eq_div_mul, ← pow_succ'] at small
    simp only [zero_add, pow_one]
    exact le_trans (Nat.add_le_add_right small _) (by omega)




theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  classical
  rintro ⟨L,mem,remaining⟩ selectPairs
  apply complete_table
  refine ⟨fun _ => ⟨L,mem⟩,fun i => 2^(i+1),?_,fun d => dyadic_load d d,?_⟩
  · intro i
    exact lt_trans (Nat.lt_succ_self i) (Nat.lt_two_pow_self)
  intro S ok
  refine ⟨2,0,∅,by simp,?_⟩
  intro j _ _
  exact Classical.byCases (selectPairs L (S j)) (remaining (S j) (ok j))

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
