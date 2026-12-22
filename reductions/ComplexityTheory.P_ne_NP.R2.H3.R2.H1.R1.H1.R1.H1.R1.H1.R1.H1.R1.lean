import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1

/-
# Distinguishing a uniform language from the average of finite tables

A correct vote multiplies a column's score by m+1 and an error by m-1.
H1 asks for a uniform verifier whose aggregate score on some suitably
large slice is at most the mean score of all Boolean labelings of that slice.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open ComplexityTheory

/-- Uniformity question. The language is fixed before the test and the
polynomial. The mean on the right is taken over all subsets of B. -/
def H1 : Prop :=
  ∃ L : DecisionProblem, L ∈ NP ∧
    ∀ test : List Bool × List Bool → Bool, IsPolyTime test →
    ∀ p : Polynomial ℕ, ∃ n : ℕ,
      let m := 6 * (n + 1)
      let z := (p.eval n + 2) ^ 2
      ∃ U B : Finset (List Bool),
        (∀ a, a ∈ U ↔ a.length ≤ z) ∧ U.card < 2 ^ (z + 1) ∧
        (∀ y ∈ B, y.length = n) ∧ B.card = m * m * (z + 1) ∧
        let score := fun (f : DecisionProblem) =>
          ∑ a ∈ U, ∏ y ∈ B, if test (a,y) = f y then m + 1 else m - 1
        B.powerset.card * score L ≤
          ∑ D ∈ B.powerset, score (fun y => decide (y ∈ D))

/-- Sum over every labeling of a finite set of inputs. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ (B : Finset (List Bool)) (f : DecisionProblem),
    (∑ D ∈ B.powerset, ∏ y ∈ B,
      if f y = decide (y ∈ D) then m + 1 else m - 1) = (2 * m) ^ B.card

/-- Too few errors on the slice force one column alone to exceed
the budget available for all columns. -/
def H3 : Prop :=
  ∀ b u c e : ℕ, 1 ≤ b →
    let m := 2 * b
    c + e = m * m * u →
    m * e ≤ (b - 1) * (m * m * u) →
    2 ^ u * m ^ (m * m * u) ≤ (m + 1) ^ c * (m - 1) ^ e

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨L,mem,typical⟩ mean tail
  refine ⟨L,mem,?_⟩
  intro test ht p
  obtain ⟨n,U,B,words,size,rows,number,compare⟩ := typical test ht p
  let m := 6 * (n + 1)
  let z := (p.eval n + 2) ^ 2
  let score := fun (f : DecisionProblem) =>
    ∑ a ∈ U, ∏ y ∈ B, if test (a,y) = f y then m + 1 else m - 1
  have pos : 0 < m := by unfold m; omega
  have total : score L ≤ U.card * m ^ B.card := by
    apply Nat.le_of_mul_le_mul_left _ (Finset.card_pos.mpr (Finset.powerset_nonempty B))
    refine le_trans compare ?_
    change (∑ D ∈ B.powerset, score (fun y => decide (y ∈ D))) ≤
      B.powerset.card * (U.card * m ^ B.card)
    dsimp only [score]
    rw [Finset.sum_comm]
    calc
      _ = ∑ _a ∈ U, (2 * m) ^ B.card := by
        refine Finset.sum_congr rfl ?_
        intro a _
        exact mean m pos B (fun y => test (a,y))
      _ ≤ B.powerset.card * (U.card * m ^ B.card) := by
        rw [Finset.sum_const,smul_eq_mul,Finset.card_powerset,mul_pow,Nat.mul_left_comm U.card]
  have many : 0 < B.card := by
    rw [number]
    exact Nat.mul_pos (Nat.mul_pos pos pos) (Nat.succ_pos _)
  refine ⟨n,B,rows,fun _ => 1,by simpa using many,?_⟩
  intro a ha
  let good := fun y => test (a,y) = L y
  let C := B.filter good
  let E := B.filter (fun y => ¬ good y)
  have sum : (∑ y ∈ B, if test (a,y) = L y then 0 else (1 : ℕ)) = E.card := by
    calc
      _ = ∑ _y ∈ E, (1 : ℕ) := by
        dsimp only [E,good]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl ?_
        intro y _
        by_cases h : test (a,y) = L y <;> simp [h]
      _ = E.card := by simp
  rw [sum, Finset.sum_const,smul_eq_mul,Nat.mul_one]
  by_contra notEnough
  have cnt : C.card + E.card = B.card := Finset.card_filter_add_card_filter_not good
  have high : 2 ^ (z + 1) * m ^ B.card ≤ (m+1) ^ C.card * (m-1) ^ E.card := by
    let b := 3 * (n + 1)
    have eq : 2 * b = m := by unfold b m; omega
    have h := tail b (z + 1) C.card E.card (by unfold b; omega)
    dsimp only at h
    rw [eq, ← show B.card = m * m * (z+1) from number] at h
    exact h cnt (Nat.le_of_not_lt notEnough)
  have value : (m+1) ^ C.card * (m-1) ^ E.card =
      ∏ y ∈ B, if test (a,y) = L y then m + 1 else m - 1 := by
    let reward := fun y => if test (a,y) = L y then m + 1 else m - 1
    have first : (∏ y ∈ C, reward y) = (m+1) ^ C.card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl ?_
      intro y hy
      exact if_pos (Finset.mem_filter.mp hy).2
    have second : (∏ y ∈ E, reward y) = (m-1) ^ E.card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl ?_
      intro y hy
      exact if_neg (Finset.mem_filter.mp hy).2
    rw [← first,← second]
    exact Finset.prod_filter_mul_prod_filter_not B good reward
  rw [value] at high
  have one : 2 ^ (z+1) * m ^ B.card ≤ score L :=
    le_trans high (Finset.single_le_sum
      (f := fun d => ∏ y ∈ B, if test (d,y) = L y then m + 1 else m - 1)
      (fun _ _ => Nat.zero_le _) ((words a).mpr ha))
  exact Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right size (Nat.pow_pos pos)) (le_trans one total)

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
