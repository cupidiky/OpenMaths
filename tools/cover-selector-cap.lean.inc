namespace OMA.ExclusiveRows

/-- For this one eligible request, the unused witness allowance has a
strict ceiling at every possible slice. The advice polynomial is X. -/
lemma selector_cap
    (mean : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1.H2)
    (tail : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1.H3)
    (n e : ℕ) (U B A : Finset (List Bool)) (sub : A ⊆ B)
    (rows : ∀ y ∈ B, List.length y = n) :
    let m := 6*(n+1)
    let z := (n+2)^2
    let score := fun D : Finset (List Bool) =>
      ∑ v ∈ U, ∏ y ∈ B, if OMA.Selector.spot (v,y) = decide (y ∈ D) then m+1 else m-1
    (∀ a, a ∈ U ↔ a.length ≤ z) → U.card < 2^(z+1) →
    B.card = m*m*(z+1) →
    B.powerset.card * score A * (m+1)^e ≤
      (∑ D ∈ B.powerset, score D) * (m-1)^e →
    e+1 < m*(z+1) := by
  intro m z score pool small size margin
  let b := 3*(n+1)
  have hb : 1 ≤ b := by unfold b; omega
  have hm : 2*b = m := by unfold b m; omega
  have even : B.card = 2 * (b * (m*(z+1))) := by
    rw [size,← hm]
    ring
  have pos : 0 < b * (m*(z+1)) :=
    Nat.mul_pos hb (Nat.mul_pos (by omega) (Nat.succ_pos z))
  obtain ⟨a,short,few⟩ := OMA.Selector.imbalance n _ pos B A sub rows even
  have necessary := column_obstruction mean tail b (z+1) e hb U B A
    OMA.Selector.spot a ((pool a).mpr short) small (by rw [hm]; exact size)
  dsimp only at necessary
  rw [hm] at necessary
  have gap := lt_of_le_of_lt (Nat.succ_le_of_lt (necessary margin)) few
  have split : b * (m*(z+1)) = (b-1)*(m*(z+1)) + m*(z+1) := by
    rw [← Nat.succ_mul, show (b-1).succ = b by omega]
  rw [split] at gap
  exact Nat.lt_of_add_lt_add_left gap

end OMA.ExclusiveRows
