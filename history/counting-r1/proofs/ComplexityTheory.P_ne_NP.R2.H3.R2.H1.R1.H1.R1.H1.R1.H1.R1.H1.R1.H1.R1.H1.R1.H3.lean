import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-
# The exact budget for assigning failed requests to codes

The upper construction places consecutive disjoint intervals. The lower
bound charges at most one owner per position. It is sharp for the family
in which request i is the only failure of candidate i.
-/

namespace OMA.Budget

open Finset

def size (d : ℕ) := ∑ i ∈ range d, d / (i+1)

lemma intervals (d k : ℕ) :
    ∃ owner : ℕ → ℕ, ∀ i < k, ∃ J : Finset ℕ,
      (∀ j ∈ J, j < (∑ t ∈ range k, d / (t+1)) ∧ owner j = i) ∧
        J.card = d / (i+1) := by
  induction k with
  | zero => exact ⟨fun _ => 0,fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ k ih =>
    obtain ⟨old,blocks⟩ := ih
    let b := ∑ t ∈ range k, d / (t+1)
    refine ⟨fun j => if j < b then old j else k,?_⟩
    intro i hi
    rw [sum_range_succ]
    by_cases same : i = k
    · subst i
      refine ⟨Ico b (b + d / (k+1)),?_,?_⟩
      · intro j hj
        obtain ⟨lo,up⟩ := mem_Ico.mp hj
        exact ⟨up,if_neg (Nat.not_lt_of_le lo)⟩
      · rw [Nat.card_Ico]
        exact Nat.add_sub_cancel_left b (d / (k+1))
    obtain ⟨J,located,sz⟩ := blocks i (by omega)
    refine ⟨J,?_,sz⟩
    intro j hj
    obtain ⟨lo,eq⟩ := located j hj
    exact ⟨lt_of_lt_of_le lo (Nat.le_add_right _ _),(if_pos lo).trans eq⟩

lemma budget_lt_product_iff (d i e : ℕ) :
    d < (i+1)*(e+1) ↔ d / (i+1) ≤ e := by
  rw [Nat.mul_comm,← Nat.div_lt_iff_lt_mul (Nat.succ_pos i)]
  exact Nat.lt_succ_iff

/-- If every code has enough positions, the total must reach size d. -/
lemma necessary (d k : ℕ) (owner : ℕ → ℕ)
    (price : ∀ i < d, d < (i+1) * (((range k).filter (fun j => owner j = i)).card + 1)) :
    size d ≤ k := by
  unfold size
  calc
    _ ≤ ∑ i ∈ range d, ((range k).filter (fun j => owner j = i)).card := by
      refine sum_le_sum ?_
      intro i hi
      exact (budget_lt_product_iff _ _ _).mp (price i (mem_range.mp hi))
    _ = ((range k).filter (fun j => owner j ∈ range d)).card :=
      sum_card_fiberwise_eq_card_filter _ _ _
    _ ≤ k := by simpa only [card_range] using card_filter_le (range k) (fun j => owner j ∈ range d)

/-- The sharp lower example. Candidate i fails just request i.
Every batch shorter than size d fits, yet no candidate is universal. -/
lemma below_threshold (d k : ℕ) (small : k < size d) (S : ℕ → ℕ) :
    ∃ i < d, ∃ E : Finset ℕ, (i+1)*(E.card+1) ≤ d ∧
      ∀ j < k, j ∉ E → S j ≠ i := by
  by_contra bad
  apply Nat.not_le_of_lt small
  apply necessary d k S
  intro i hi
  apply Nat.lt_of_not_ge
  intro ok
  apply bad
  refine ⟨i,hi,(range k).filter (fun j => S j = i),ok,?_⟩
  intro j hj free eq
  exact free (mem_filter.mpr ⟨mem_range.mpr hj,eq⟩)

lemma exact_threshold (d k : ℕ) :
    size d ≤ k ↔ ∃ S : ℕ → ℕ,
      ∀ i < d, ∀ E : Finset ℕ, (i+1)*(E.card+1) ≤ d →
        ∃ j < k, j ∉ E ∧ S j = i := by
  constructor
  · intro large
    obtain ⟨S,blocks⟩ := intervals d d
    refine ⟨S,?_⟩
    intro i hi E low
    obtain ⟨J,loc,number⟩ := blocks i hi
    by_contra bad
    have sub : J ⊆ E := by
      intro j hj
      obtain ⟨bound,own⟩ := loc j hj
      exact Classical.byContradiction fun free => bad ⟨j,lt_of_lt_of_le bound large,free,own⟩
    have high := card_le_card sub
    rw [number] at high
    exact Nat.not_lt_of_le low ((budget_lt_product_iff _ _ _).mpr high)
  · rintro ⟨S,blocks⟩
    by_contra low
    obtain ⟨i,hi,E,price,ok⟩ := below_threshold d k (Nat.lt_of_not_ge low) S
    obtain ⟨j,hj,free,eq⟩ := blocks i hi E price
    exact ok j hj free eq

end OMA.Budget

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro d
  obtain ⟨owner,blocks⟩ := OMA.Budget.intervals d d
  refine ⟨owner,?_⟩
  intro i hi
  obtain ⟨J,loc,number⟩ := blocks i hi
  exact ⟨J,loc,(OMA.Budget.budget_lt_product_iff _ _ _).mpr number.ge⟩
