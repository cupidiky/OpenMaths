import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
# Protection against additional positive rows

Factor off the unchanged rows. On the changed rows use the two extreme
weights. No independence or assumptions about the advice are needed.
-/

namespace OMA.ScorePerturbation

open Finset

/-- Every 2(m+1) balanced pairs can absorb one additional positive.
The proof uses an integer Bernoulli estimate as in the R4 score bound. -/
lemma pair_margin (m b e : ℕ) (hm : 2 ≤ m) (room : 2*(m+1)*e ≤ b) :
    ((m+1)*(m-1))^b * (m+1)^e ≤ m^(2*b) * (m-1)^e := by
  let v := (m+1)*(m-1)
  let j := 2*(m+1)
  have sub : m-1+1 = m := by omega
  have vx : v+1 = m^2 := by
    unfold v
    nlinarith only [sub,congrArg (fun t : ℕ => m*t) sub]
  have bern (i : ℕ) : (v+i)*v^i ≤ v*(v+1)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ v i,pow_succ (v+1) i]
      nlinarith only [Nat.mul_le_mul_right (v+1) ih,Nat.zero_le (i*v^i)]
  have block : v^j * (m+1) ≤ (m^2)^j * (m-1) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos m)
    have eq : v + j = (m+1)*(m+1) := by
      unfold v j
      nlinarith only [sub,congrArg (fun t : ℕ => m*t) sub]
    have a := bern j
    rw [eq,vx] at a
    unfold v at a ⊢
    nlinarith only [a]
  have scale := Nat.pow_le_pow_left block e
  rw [mul_pow (v^j) (m+1), mul_pow ((m^2)^j) (m-1),
    ← pow_mul v j e, ← pow_mul (m^2) j e] at scale
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le room
  change b = j*e+k at hk
  change v^b * (m+1)^e ≤ _
  rw [pow_mul m 2, hk, pow_add v, pow_add (m^2),
    Nat.mul_right_comm (v^(j*e)), Nat.mul_right_comm ((m^2)^(j*e))]
  exact Nat.mul_le_mul scale (Nat.pow_le_pow_left (by omega) k)

lemma product_bound {α : Type} [DecidableEq α] (B C : Finset α) (sub : C ⊆ B)
    (l h e : ℕ) (lh : l ≤ h) (few : C.card ≤ e)
    (f g : α → ℕ) (same : ∀ x ∈ B, x ∉ C → f x = g x)
    (upper : ∀ x ∈ C, f x ≤ h) (lower : ∀ x ∈ C, l ≤ g x) :
    (∏ x ∈ B, f x) * l^e ≤ (∏ x ∈ B, g x) * h^e := by
  have eq : (∏ x ∈ B \ C, f x) = ∏ x ∈ B \ C, g x := by
    apply prod_congr rfl
    intro x hx
    exact same x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
  have up : (∏ x ∈ C, f x) ≤ h^C.card := by
    simpa using (prod_le_prod' upper : (∏ x ∈ C, f x) ≤ ∏ _x ∈ C, h)
  have lo : l^C.card ≤ ∏ x ∈ C, g x := by
    simpa using (prod_le_prod' lower : (∏ _x ∈ C, l) ≤ ∏ x ∈ C, g x)
  have cross : (∏ x ∈ C, f x) * l^C.card ≤ (∏ x ∈ C, g x) * h^C.card := by
    exact le_trans (Nat.mul_le_mul_right _ up)
      (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ lo)
  rw [← prod_sdiff (f := f) sub, ← prod_sdiff (f := g) sub, eq,
    Nat.mul_assoc, Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le few
  rw [pow_add, pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.mul_le_mul cross (Nat.pow_le_pow_left lh k)

end OMA.ScorePerturbation

open Finset

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro m e U B A T test _ sub small
  let C := B ∩ (T \ A)
  have few : C.card ≤ e := by
    have h : C.card ≤ (T \ A).card := card_le_card inter_subset_right
    rw [card_sdiff_of_subset sub] at h
    omega
  dsimp only
  rw [sum_mul, sum_mul]
  apply sum_le_sum
  intro a _
  refine OMA.ScorePerturbation.product_bound B C inter_subset_left (m-1) (m+1) e
    (by omega) few _ _ ?_ ?_ ?_
  · intro x bx free
    have iff : x ∈ T ↔ x ∈ A := by
      refine ⟨fun xt => ?_, fun xa => sub xa⟩
      by_contra na
      exact free (mem_inter.mpr ⟨bx,mem_sdiff.mpr ⟨xt,na⟩⟩)
    simp [iff]
  · intro x _
    split <;> omega
  · intro x _
    split <;> omega
