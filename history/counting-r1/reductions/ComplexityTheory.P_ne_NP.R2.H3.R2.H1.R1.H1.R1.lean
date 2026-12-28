import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1

/-!
# Eliminating bounded advice with short lists of examples

We keep only tests agreeing with every example on the current list.
If the surviving set is too large, a single further example must
eliminate at least one quarter of it. Three such updates halve the
size, so a linear number of examples suffices for the desired count.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1_H1_R1

open ComplexityTheory

/-- The open condition only concerns predictions conditional on a short history.
A blank history tests the full pool of allowed advice. -/
def H1 : Prop :=
  ∃ L : DecisionProblem, L ∈ NP ∧
    ∀ test : List Bool × List Bool → Bool, IsPolyTime test →
    ∀ p : Polynomial ℕ, ∃ n : ℕ,
      let k := p.eval n + 2
      let d := k * (k - 1)
      ∀ h : List (List Bool), h.length < 3 * (k + 1) → (∀ x ∈ h, x.length = n) →
      ∀ A : Finset (List Bool),
        (∀ a, a ∈ A ↔ a.length ≤ d + k ∧ ∀ x ∈ h, test (a,x) = L x) →
        2 ^ d < A.card →
        ∃ y : List Bool, y.length = n ∧
          4 * (A.filter (fun a => test (a,y) = L y)).card ≤ 3 * A.card

/-- A finite initial pool for the halving argument, including the empty word. -/
def H2 : Prop :=
  ∀ m : ℕ, ∃ U : Finset (List Bool),
    (∀ a, a ∈ U ↔ a.length ≤ m) ∧ U.card + 1 = 2 ^ (m + 1)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1.H1 := by
  rintro ⟨L,memNP,step⟩ init
  refine ⟨L,memNP,?_⟩
  intro test ht p
  obtain ⟨n,shrink⟩ := step test ht p
  refine ⟨n,?_⟩
  let k := p.eval n + 2
  let d := k * (k - 1)
  let budget := 3 * (k + 1)
  obtain ⟨U,all,size⟩ := init (d + k)
  let A := fun h : List (List Bool) =>
    U.filter (fun a => ∀ x ∈ h, test (a,x) = L x)
  have belongs (h : List (List Bool)) (a : List Bool) :
      a ∈ A h ↔ a.length ≤ d + k ∧ ∀ x ∈ h, test (a,x) = L x := by
    rw [Finset.mem_filter, all]
  have update (h : List (List Bool)) (y : List Bool) :
      A (y :: h) = (A h).filter (fun a => test (a,y) = L y) := by
    ext a
    simp only [A, Finset.mem_filter, List.forall_mem_cons, and_left_comm, and_comm]
  have gain (j : ℕ) (hj : j ≤ budget) :
      ∃ h : List (List Bool), h.length ≤ j ∧ (∀ x ∈ h, x.length = n) ∧
        ((A h).card ≤ 2 ^ d ∨ 4 ^ j * (A h).card ≤ 3 ^ j * U.card) := by
    induction j with
    | zero =>
      refine ⟨[], Nat.le_refl _, by simp, Or.inr ?_⟩
      simp [A]
    | succ j ih =>
      obtain ⟨h,hlen,hgood,hcard⟩ := ih (by omega)
      by_cases enough : (A h).card ≤ 2 ^ d
      · exact ⟨h,by omega,hgood,Or.inl enough⟩
      have progress := hcard.resolve_left enough
      obtain ⟨y,hy,cut⟩ := shrink h (by change h.length < budget; omega)
        hgood (A h) (belongs h) (Nat.lt_of_not_le enough)
      refine ⟨y :: h, by rw [List.length_cons]; omega, ?_, Or.inr ?_⟩
      · exact List.forall_mem_cons.mpr ⟨hy,hgood⟩
      rw [update, pow_succ, pow_succ, Nat.mul_assoc, Nat.mul_assoc]
      calc
        _ ≤ 4 ^ j * (3 * (A h).card) := Nat.mul_le_mul_left _ cut
        _ = 3 * (4 ^ j * (A h).card) := Nat.mul_left_comm _ _ _
        _ ≤ 3 * (3 ^ j * U.card) := Nat.mul_le_mul_left _ progress
        _ = _ := Nat.mul_left_comm _ _ _
  obtain ⟨h,_,hgood,hcard⟩ := gain budget le_rfl
  refine ⟨A h,?_,?_⟩
  · change (A h).card ≤ 2 ^ d
    rcases hcard with small | ratio
    · exact small
    have factor : 3 ^ budget * 2 ^ (k+1) ≤ 4 ^ budget := by
      unfold budget
      rw [pow_mul, pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left (by decide) _
    have total : U.card ≤ 2 ^ (k+1) * 2 ^ d := by
      rw [← pow_add, show k + 1 + d = d + k + 1 by omega, ← size]
      omega
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 4) : 0 < 4 ^ budget)
    calc
      _ ≤ 3 ^ budget * U.card := ratio
      _ ≤ 3 ^ budget * (2 ^ (k+1) * 2 ^ d) := Nat.mul_le_mul_left _ total
      _ = (3 ^ budget * 2 ^ (k+1)) * 2 ^ d := (Nat.mul_assoc _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ factor
  · intro a ha good
    refine (belongs h a).mpr ⟨ha,?_⟩
    intro x hx
    exact Bool.eq_iff_iff.mpr (good x (hgood x hx))

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1_H1_R1
