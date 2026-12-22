import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1

/-
# Double counting errors with repeated advice words
-/

open ComplexityTheory

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro s B w test L b pos rows
  let miss := fun (a y : List Bool) => if test (a,y) = L y then 0 else w y
  let E := fun a => ∑ y ∈ B, miss a y
  let count := fun (t : List (List Bool)) y =>
    (t.filter (fun a => test (a,y) != L y)).length
  have swap (t : List (List Bool)) :
      (t.map E).sum = ∑ y ∈ B, count t y * w y := by
    induction t with
    | nil => simp [count]
    | cons a t ih =>
      rw [List.map_cons,List.sum_cons,ih]
      dsimp only [E]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro y _
      by_cases h : test (a,y) = L y
      · simp [count,miss,h]
      · simp [count,miss,bne_iff_ne,h,Nat.add_mul,Nat.add_comm]
  let cap := b * (∑ y ∈ B, w y)
  have total : (s.map E).sum ≤ cap := by
    rw [swap]
    dsimp only [cap]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun y hy => Nat.mul_le_mul_right _ (rows y hy))
  by_contra none
  have large (a : List Bool) (ha : a ∈ s) : cap + 1 ≤ s.length * E a :=
    Nat.lt_of_not_ge (fun h => none ⟨a,ha,h⟩)
  have add (t : List (List Bool)) (sub : ∀ a ∈ t, a ∈ s) :
      t.length * (cap + 1) ≤ s.length * (t.map E).sum := by
    induction t with
    | nil => simp
    | cons a t ih =>
      rw [List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul,Nat.mul_add s.length,
        Nat.add_comm (t.length * (cap+1))]
      exact Nat.add_le_add (large a (sub a List.mem_cons_self))
        (ih (fun c hc => sub c (List.mem_cons_of_mem a hc)))
  have bound := le_trans (add s (fun _ h => h)) (Nat.mul_le_mul_left s.length total)
  exact Nat.not_succ_le_self cap (Nat.le_of_mul_le_mul_left bound pos)
