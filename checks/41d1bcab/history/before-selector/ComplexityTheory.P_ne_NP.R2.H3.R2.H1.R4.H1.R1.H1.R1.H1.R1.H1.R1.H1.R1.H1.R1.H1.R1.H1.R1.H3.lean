import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
# Bounding positive labels by counting incidences

Every accepted row must consume at least r block incidences. No block
can contribute two distinct accepted rows to that count.
-/

open Finset

namespace OMA.ExclusiveRows

open ComplexityTheory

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

/-- If e additional labels are budgeted, the provisional column needs
strictly more than the old threshold plus e errors. -/
lemma reserve (m k u e t x y : ℕ) (ht : t ≤ k) (counts : x+y = k)
    (threshold : 2^u * m^k ≤ (m+1)^(k-t) * (m-1)^t)
    (margin : (m+1)^x * (m-1)^y * (m+1)^e < 2^u * m^k * (m-1)^e) :
    t+e < y := by
  by_contra bad
  let s := t+e-y
  have left : k-t+s = x+e := by unfold s; omega
  have right : s+y = t+e := by unfold s; omega
  apply (Nat.not_le_of_gt margin)
  calc
    _ ≤ (m+1)^(k-t) * (m-1)^t * (m-1)^e := Nat.mul_le_mul_right _ threshold
    _ = (m+1)^(k-t) * ((m-1)^s * (m-1)^y) := by
      rw [Nat.mul_assoc, ← pow_add, ← right, pow_add (m-1) s]
    _ ≤ (m+1)^(k-t) * ((m+1)^s * (m-1)^y) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
    _ = _ := by
      rw [← Nat.mul_assoc, ← pow_add, left, pow_add]
      ring

/-- Apply the two previously checked R4 arithmetic hypotheses to the
margin in the cover formulation. The exact sum over labelings is the
same as in the earlier score reduction. -/
lemma column_obstruction
    (mean : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1.H2)
    (tail : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1.H3)
    (b u e : ℕ) (hb : 1 ≤ b) (U B A : Finset (List Bool))
    (test : List Bool × List Bool → Bool) (a : List Bool) (ha : a ∈ U)
    (small : U.card < 2^u) (size : B.card = (2*b)*(2*b)*u) :
    let m := 2*b
    let score := fun D : Finset (List Bool) =>
      ∑ v ∈ U, ∏ y ∈ B, if test (v,y) = decide (y ∈ D) then m+1 else m-1
    B.powerset.card * score A * (m+1)^e ≤
      (∑ D ∈ B.powerset, score D) * (m-1)^e →
    (b-1)*(m*u)+e < (B.filter (fun y => test (a,y) ≠ decide (y ∈ A))).card := by
  intro m score margin
  have pos : 2 ≤ m := by unfold m; omega
  have average : (∑ D ∈ B.powerset, score D) = B.powerset.card * (U.card * m^B.card) := by
    dsimp only [score]
    rw [sum_comm]
    calc
      _ = ∑ _v ∈ U, (2*m)^B.card := by
        apply sum_congr rfl
        intro v _
        exact mean m (by omega) B (fun y => test (v,y))
      _ = _ := by rw [sum_const,smul_eq_mul,card_powerset,mul_pow,Nat.mul_left_comm U.card]
  rw [average,Nat.mul_assoc,Nat.mul_assoc B.powerset.card] at margin
  have cap := Nat.le_of_mul_le_mul_left margin (card_pos.mpr (powerset_nonempty B))
  let good := fun y => test (a,y) = decide (y ∈ A)
  let C := B.filter good
  let E := B.filter (fun y => ¬good y)
  let weight := fun y => if good y then m+1 else m-1
  have value : (m+1)^C.card * (m-1)^E.card ≤ score A := by
    have first : (∏ y ∈ C, weight y) = (m+1)^C.card := by
      rw [← prod_const]
      exact prod_congr rfl (fun y hy => if_pos (mem_filter.mp hy).2)
    have second : (∏ y ∈ E, weight y) = (m-1)^E.card := by
      rw [← prod_const]
      exact prod_congr rfl (fun y hy => if_neg (mem_filter.mp hy).2)
    rw [← first,← second]
    have merge : (∏ y ∈ C, weight y) * (∏ y ∈ E, weight y) = ∏ y ∈ B, weight y :=
      prod_filter_mul_prod_filter_not B good weight
    rw [merge]
    exact single_le_sum (f := fun v => ∏ y ∈ B,
      if test (v,y) = decide (y ∈ A) then m+1 else m-1) (fun _ _ => Nat.zero_le _) ha
  let t := (b-1)*(m*u)
  have same : B.card = m * (m*u) := by rw [size]; unfold m; ring
  have ht : t ≤ B.card := by
    rw [same]
    exact Nat.mul_le_mul_right _ (by omega)
  have threshold : 2^u * m^B.card ≤ (m+1)^(B.card-t) * (m-1)^t := by
    have h := tail b u (B.card-t) t hb
    dsimp only at h
    rw [← size] at h
    apply h (Nat.sub_add_cancel ht)
    change m * t ≤ (b-1)*B.card
    rw [same]
    unfold t
    exact le_of_eq (Nat.mul_left_comm _ _ _)
  apply reserve m B.card u e t C.card E.card ht (card_filter_add_card_filter_not good) threshold
  exact lt_of_le_of_lt ((Nat.mul_le_mul_right _ value).trans cap)
    (Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_right small (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega)))

lemma complementary_cap (b u e x y : ℕ) (hb : 1 ≤ b)
    (sum : x+y = (2*b)*(2*b)*u)
    (first : (b-1)*(2*b*u)+e < x) (second : (b-1)*(2*b*u)+e < y) :
    e < 2*b*u := by
  have h : b-1+1 = b := by omega
  nlinarith only [sum,first,second,congrArg (fun z => z*(2*b*u)) h]

end OMA.ExclusiveRows

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro T r N C hit exclusive
  have atMost (k : ℕ) (hk : k ∈ range N) :
      (T.filter (fun y => y ∈ C k)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xt,xc⟩ := mem_filter.mp hx
    obtain ⟨yt,yc⟩ := mem_filter.mp hy
    exact exclusive k (mem_range.mp hk) x xt y yt xc yc
  calc
    _ = ∑ _y ∈ T, r := by simp [Nat.mul_comm]
    _ ≤ ∑ y ∈ T, ((range N).filter (fun k => y ∈ C k)).card := sum_le_sum hit
    _ = ∑ y ∈ T, ∑ k ∈ range N, if y ∈ C k then 1 else 0 := by simp
    _ = ∑ k ∈ range N, ∑ y ∈ T, if y ∈ C k then 1 else 0 := sum_comm
    _ = ∑ k ∈ range N, (T.filter (fun y => y ∈ C k)).card := by
      apply sum_congr rfl
      intro k _
      rw [← sum_filter]
      simp
    _ ≤ ∑ _k ∈ range N, 1 := sum_le_sum atMost
    _ = N := by simp
