import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1_H1_R1_H1_R1

/-
# A weighted error bound for individual advice words

If every row has a strict majority of correct votes, one column must have
small weighted error on any distribution over the rows. Use integer weights
to avoid rounding the target gap, which is the reciprocal of the list size.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1

open ComplexityTheory

/-- For every test and polynomial bound, some weighted set of inputs
prevents every single admissible advice word from reaching the required edge. -/
def H1 : Prop :=
  ∃ L : DecisionProblem, L ∈ NP ∧
    ∀ test : List Bool × List Bool → Bool, IsPolyTime test →
    ∀ p : Polynomial ℕ, ∃ n : ℕ,
      ∃ B : Finset (List Bool), (∀ y ∈ B, y.length = n) ∧
      ∃ w : List Bool → ℕ, 0 < ∑ y ∈ B, w y ∧
      ∀ a : List Bool, a.length ≤ (p.eval n + 2) ^ 2 →
        (3 * (n + 1) - 1) * (∑ y ∈ B, w y) <
          6 * (n + 1) * (∑ y ∈ B, if test (a,y) = L y then 0 else w y)

/-- A list with at most b errors per row has a member with weighted
error at most the b/s.length fraction of the total weight. -/
def H2 : Prop :=
  ∀ (s : List (List Bool)) (B : Finset (List Bool)) (w : List Bool → ℕ)
    (test : List Bool × List Bool → Bool) (L : DecisionProblem) (b : ℕ),
    0 < s.length →
    (∀ y ∈ B, (s.filter (fun a => test (a,y) != L y)).length ≤ b) →
    ∃ a ∈ s, s.length * (∑ y ∈ B, if test (a,y) = L y then 0 else w y) ≤
      b * (∑ y ∈ B, w y)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨L,mem,hard⟩ average
  refine ⟨L,mem,?_⟩
  intro test ht p
  obtain ⟨n,B,words,w,_,gap⟩ := hard test ht p
  refine ⟨n,?_⟩
  intro s len small
  by_contra none
  have few (y : List Bool) (hy : y ∈ B) :
      (s.filter (fun a => test (a,y) != L y)).length ≤ 3 * (n + 1) - 1 := by
    have strict : 2 * (s.filter (fun a => test (a,y) != L y)).length < s.length :=
      Nat.lt_of_not_ge (fun e => none ⟨y,words y hy,e⟩)
    omega
  obtain ⟨a,ha,low⟩ := average s B w test L _ (by omega) few
  rw [len] at low
  exact Nat.not_lt_of_le low (gap a (small a ha))

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1
