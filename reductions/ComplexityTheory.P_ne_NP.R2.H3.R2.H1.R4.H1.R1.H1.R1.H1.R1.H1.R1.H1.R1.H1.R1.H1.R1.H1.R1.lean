import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
# Certifying a slice by partial positives and mutually exclusive blocks

Only the rows in A require explicit positive witnesses. A repeated cover
of possible positives by exclusive blocks bounds the number of additional
positive rows. The score comparison reserves space for that many changes.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open ComplexityTheory Finset

/-- A fixed family of polynomial verifiers. A block contains at most one
accepted input. The bounds may depend on the selected request. -/
def H1 : Prop :=
  ∃ q : ℕ → Polynomial ℕ, ∃ V : ℕ → List Bool × List Bool → Bool,
    (∀ i, IsPolyTime (V i)) ∧ ∃ c : ℕ → ℕ,
    (∀ i, i < c i) ∧ (∀ d : ℕ, (∑ i ∈ range d, d / c i) ≤ d) ∧
    ∀ S : ℕ → (List Bool × List Bool → Bool) × Polynomial ℕ,
      (∀ j, IsPolyTime (S j).1) →
      ∃ d i : ℕ, ∃ E : Finset ℕ, c i * (E.card+1) ≤ d ∧
      ∀ j < d, j ∉ E →
        let yes := fun y : List Bool =>
          ∃ w : List Bool, w.length ≤ (q i).eval y.length ∧ V i (y,w) = true
        ∃ n : ℕ,
          let m := 6 * (n+1)
          let z := ((S j).2.eval n + 2)^2
          ∃ U B A : Finset (List Bool),
            (∀ a, a ∈ U ↔ a.length ≤ z) ∧ U.card < 2^(z+1) ∧
            (∀ y ∈ B, y.length = n) ∧ B.card = m*m*(z+1) ∧
            A ⊆ B ∧ (∀ y ∈ A, yes y) ∧
            ∃ e r N : ℕ, ∃ C : ℕ → Finset (List Bool),
              0 < r ∧ N ≤ r * (A.card + e) ∧
              (∀ y ∈ B, yes y → r ≤ ((range N).filter (fun k => y ∈ C k)).card) ∧
              (∀ k < N, ∀ x ∈ C k, ∀ y ∈ C k, yes x → yes y → x = y) ∧
              let score := fun D : Finset (List Bool) =>
                ∑ a ∈ U, ∏ y ∈ B,
                  if (S j).1 (a,y) = decide (y ∈ D) then m+1 else m-1
              B.powerset.card * score A * (m+1)^e ≤
                (∑ D ∈ B.powerset, score D) * (m-1)^e

/-- The maximum possible multiplicative change to a sum of products
when at most e additional rows turn positive. -/
def H2 : Prop :=
  ∀ (m e : ℕ) (U B A T : Finset (List Bool)) (test : List Bool × List Bool → Bool),
    2 ≤ m → A ⊆ T → T.card ≤ A.card + e →
    let score := fun D : Finset (List Bool) =>
      ∑ a ∈ U, ∏ y ∈ B, if test (a,y) = decide (y ∈ D) then m+1 else m-1
    score T * (m-1)^e ≤ score A * (m+1)^e

/-- Multiplicities of a cover compared with the number of available blocks. -/
def H3 : Prop :=
  ∀ (T : Finset (List Bool)) (r N : ℕ) (C : ℕ → Finset (List Bool)),
    (∀ y ∈ T, r ≤ ((range N).filter (fun k => y ∈ C k)).card) →
    (∀ k < N, ∀ x ∈ T, ∀ y ∈ T, x ∈ C k → y ∈ C k → x = y) →
    r * T.card ≤ N

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  classical
  rintro ⟨q,V,time,c,pos,load,stop⟩ perturb cover
  let yes := fun (i : ℕ) (y : List Bool) =>
    ∃ w : List Bool, w.length ≤ (q i).eval y.length ∧ V i (y,w) = true
  let L := fun i => (fun y => decide (yes i y) : DecisionProblem)
  have mem (i : ℕ) : L i ∈ NP := by
    refine ⟨q i,V i,time i,?_⟩
    intro x
    exact decide_eq_true_iff
  refine ⟨fun i => ⟨L i,mem i⟩,c,pos,load,?_⟩
  intro S ok
  obtain ⟨d,i,E,price,good⟩ := stop S ok
  refine ⟨d,i,E,price,?_⟩
  intro j hj free
  obtain ⟨n,U,B,A,pool,small,rows,size,sub,known,e,r,N,C,hr,slots,hit,exclusive,margin⟩ :=
    good j hj free
  refine ⟨n,U,B,pool,small,rows,size,?_⟩
  let T := B.filter (yes i)
  have st : A ⊆ T := fun y hy => mem_filter.mpr ⟨sub hy,known y hy⟩
  have cap : T.card ≤ A.card + e := by
    apply Nat.le_of_mul_le_mul_left _ hr
    refine le_trans (cover T r N C ?_ ?_) slots
    · intro y hy
      exact hit y (mem_filter.mp hy).1 (mem_filter.mp hy).2
    · intro k hk x hx y hy cx cy
      exact exclusive k hk x cx y cy (mem_filter.mp hx).2 (mem_filter.mp hy).2
  let m := 6 * (n+1)
  let score := fun f : DecisionProblem =>
    ∑ a ∈ U, ∏ y ∈ B, if (S j).1 (a,y) = f y then m+1 else m-1
  let label := fun D : Finset (List Bool) => fun y => decide (y ∈ D)
  have agree : score (L i) = score (label T) := by
    apply sum_congr rfl
    intro a _
    apply prod_congr rfl
    intro y hy
    simp [label,L,T,hy]
  have bound : score (label T) * (m-1)^e ≤ score (label A) * (m+1)^e :=
    perturb m e U B A T (S j).1 (by unfold m; omega) st cap
  change B.powerset.card * score (L i) ≤ ∑ D ∈ B.powerset, score (label D)
  rw [agree]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (m-1)^e from Nat.pow_pos (by unfold m; omega))
  rw [Nat.mul_assoc]
  exact le_trans (Nat.mul_le_mul_left _ bound) (by rw [← Nat.mul_assoc]; exact margin)

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
