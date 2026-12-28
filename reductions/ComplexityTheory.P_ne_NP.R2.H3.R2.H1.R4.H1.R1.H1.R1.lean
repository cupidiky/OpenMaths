import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1

/-!
# Replacing conditional prediction by a short vote

A single list of advice words can represent all the answers of a pool
that has a three-quarter margin on each input. The resulting lower
bound makes no reference to training histories or conditional pools.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1

open ComplexityTheory

/-- No polynomially bounded list of this linear size always votes correctly.
A tie also witnesses failure of a strict majority. -/
def H1 : Prop :=
  ∃ L : DecisionProblem, L ∈ NP ∧
    ∀ test : List Bool × List Bool → Bool, IsPolyTime test →
    ∀ p : Polynomial ℕ, ∃ n : ℕ,
      ∀ s : List (List Bool), s.length = 6 * (n + 1) →
        (∀ a ∈ s, a.length ≤ (p.eval n + 2) ^ 2) →
        ∃ y : List Bool, y.length = n ∧
          s.length ≤ 2 * (s.filter (fun a => test (a,y) != L y)).length

/-- Finite amplification. Repeated words are allowed in the sample. -/
def H2 : Prop :=
  ∀ (n : ℕ) (A : Finset (List Bool)), A.Nonempty →
    ∀ (test : List Bool × List Bool → Bool) (L : DecisionProblem),
      (∀ y : List Bool, y.length = n →
        3 * A.card < 4 * (A.filter (fun a => test (a,y) = L y)).card) →
      ∃ s : List (List Bool), s.length = 6 * (n + 1) ∧ (∀ a ∈ s, a ∈ A) ∧
        ∀ y : List Bool, y.length = n →
          2 * (s.filter (fun a => test (a,y) != L y)).length < s.length

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1.H1 := by
  rintro ⟨L,mem,hard⟩ amplify
  refine ⟨L,mem,?_⟩
  intro test ht p
  obtain ⟨n,lose⟩ := hard test ht p
  refine ⟨n,fun _ _ _ A pool large => ?_⟩
  let k := p.eval n + 2
  let d := k * (k - 1)
  by_contra noCut
  have margin (y : List Bool) (hy : y.length = n) :
      3 * A.card < 4 * (A.filter (fun a => test (a,y) = L y)).card :=
    Nat.lt_of_not_ge (fun e => noCut ⟨y,hy,e⟩)
  have pos : A.Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) large)
  obtain ⟨s,size,inside,vote⟩ := amplify n A pos test L margin
  have bound : d + k = k ^ 2 := by
    dsimp only [d]
    rw [← Nat.mul_succ, show (k - 1).succ = k by unfold k; omega, pow_two]
  obtain ⟨y,hy,bad⟩ := lose s size (fun a ha =>
    le_trans ((pool a).mp (inside a ha)).1 (le_of_eq bound))
  exact Nat.not_lt_of_le bad (vote y hy)

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1
