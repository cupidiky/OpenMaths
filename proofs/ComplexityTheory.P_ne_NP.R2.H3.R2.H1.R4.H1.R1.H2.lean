import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1

-- Prefix each shorter word by either bit and insert the empty word separately.
theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1.H2 := by
  intro m
  induction m with
  | zero =>
    refine ⟨{[]}, ?_, by decide⟩
    intro a
    simp
  | succ m ih =>
    obtain ⟨U,all,size⟩ := ih
    let push : List Bool × Bool → List Bool := fun t => t.2 :: t.1
    let pairs := U ×ˢ (Finset.univ : Finset Bool)
    have inj : Function.Injective push := by
      rintro ⟨u,a⟩ ⟨v,b⟩ h
      have eq : a = b ∧ u = v := List.cons.inj h
      exact Prod.ext eq.2 eq.1
    have empty : ([] : List Bool) ∉ pairs.image push := by
      simp [push]
    refine ⟨insert [] (pairs.image push),?_,?_⟩
    · intro a
      cases a with
      | nil => simp
      | cons b bs =>
        rw [Finset.mem_insert, or_iff_right (by simp), Finset.mem_image]
        constructor
        · rintro ⟨⟨w,c⟩,hw,eq⟩
          have hlen := (all w).mp (Finset.mem_product.mp hw).1
          have eq' : c = b ∧ w = bs := List.cons.inj eq
          rw [List.length_cons, ← eq'.2]
          omega
        · intro h
          refine ⟨(bs,b), Finset.mem_product.mpr ⟨(all bs).mpr ?_, Finset.mem_univ _⟩, rfl⟩
          rw [List.length_cons] at h
          omega
    · rw [Finset.card_insert_of_notMem empty, Finset.card_image_of_injective _ inj]
      dsimp only [pairs]
      rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, pow_succ, ← size]
      omega
