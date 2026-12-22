import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-
# Exact mean of a column over all Boolean tables
-/

open ComplexityTheory

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro m hm B f
  let point := fun (D : Finset (List Bool)) (y : List Bool) =>
    if f y = decide (y ∈ D) then m + 1 else m - 1
  let cost := fun (S D : Finset (List Bool)) => ∏ y ∈ S, point D y
  change (∑ D ∈ B.powerset, cost B D) = (2 * m) ^ B.card
  induction B using Finset.induction_on with
  | empty => simp [cost]
  | @insert x S hx ih =>
    have out (D : Finset (List Bool)) (hD : D ∈ S.powerset) : x ∉ D :=
      fun h => hx (Finset.mem_powerset.mp hD h)
    have separate : Disjoint S.powerset (S.powerset.image (insert x)) := by
      refine Finset.disjoint_left.mpr ?_
      intro D hD hin
      obtain ⟨E,_,rfl⟩ := Finset.mem_image.mp hin
      exact out _ hD (Finset.mem_insert_self _ _)
    have inj : Set.InjOn (insert x) (↑S.powerset : Set (Finset (List Bool))) := by
      intro D hD E hE heq
      have same := congrArg (fun t : Finset (List Bool) => t.erase x) heq
      simpa only [Finset.erase_insert (out D hD), Finset.erase_insert (out E hE)] using same
    have pair (D : Finset (List Bool)) (hD : D ∈ S.powerset) :
        cost (insert x S) D + cost (insert x S) (insert x D) = 2 * m * cost S D := by
      have old : cost S (insert x D) = cost S D := by
        refine Finset.prod_congr rfl ?_
        intro y hy
        have ne : y ≠ x := by
          rintro rfl
          exact hx hy
        simp [point,ne]
      have weight : point D x + point (insert x D) x = 2 * m := by
        cases h : f x <;> simp [point,h,out D hD] <;> omega
      have split (E : Finset (List Bool)) : cost (insert x S) E = point E x * cost S E :=
        Finset.prod_insert hx
      rw [split,split,old,← Nat.add_mul,weight]
    rw [Finset.powerset_insert,Finset.sum_union separate,Finset.sum_image inj,
      ← Finset.sum_add_distrib]
    calc
      _ = ∑ D ∈ S.powerset, 2 * m * cost S D := Finset.sum_congr rfl pair
      _ = _ := by
        rw [← Finset.mul_sum,ih,Finset.card_insert_of_notMem hx,pow_succ,Nat.mul_comm]
