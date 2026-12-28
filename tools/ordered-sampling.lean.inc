/- Sampling without replacement. The sum is over ordered sequences of
distinct elements. All weights and normalizers are natural numbers. -/

namespace OMA.WithoutReplacement

open Finset

variable {α β : Type} [DecidableEq β]

def mass (f : β → ℕ) (W : Finset β) : ℕ → ℕ
  | 0 => 1
  | n+1 => ∑ x ∈ W, f x * mass f (W.erase x) n

lemma swap (W : Finset β) (f : β → β → ℕ) :
    (∑ x ∈ W, ∑ y ∈ W.erase x, f x y) =
      ∑ y ∈ W, ∑ x ∈ W.erase y, f x y := by
  simp only [← filter_ne',sum_filter]
  rw [sum_comm]
  exact sum_congr rfl (fun y _ => sum_congr rfl (fun x _ => by
    by_cases h : x = y
    · subst y
      rfl
    · simp [h,Ne.symm h]))

lemma commute (W : Finset β) (x y : β) :
    (W.erase x).erase y = (W.erase y).erase x := by
  ext z
  simp only [mem_erase]
  tauto

lemma erase_sum (f : β → ℕ) (W : Finset β) (n : ℕ) :
    (∑ x ∈ W, mass f (W.erase x) n) = (W.card-n)*mass f W n := by
  induction n generalizing W with
  | zero => simp [mass]
  | succ n ih =>
    simp only [mass]
    rw [swap, mul_sum]
    apply sum_congr rfl
    intro y hy
    have comm (x : β) : (W.erase x).erase y = (W.erase y).erase x := commute _ _ _
    simp_rw [comm]
    rw [← mul_sum,ih,card_erase_of_mem hy, Nat.mul_left_comm]
    rw [Nat.sub_sub,Nat.add_comm 1 n]

lemma reverse_order (f : β → ℕ) (W : Finset β) (n : ℕ)
    (x y : β) (hx : x ∈ W) (hy : y ∈ W) (order : f x ≤ f y) :
    mass f (W.erase y) n ≤ mass f (W.erase x) n := by
  by_cases same : x = y
  · subst y; exact le_rfl
  induction n generalizing W with
  | zero => simp [mass]
  | succ n ih =>
    rw [mass,mass]
    have a := sum_erase_add (W.erase y) (fun z => f z * mass f ((W.erase y).erase z) n)
      (mem_erase.mpr ⟨same,hx⟩)
    have b := sum_erase_add (W.erase x) (fun z => f z * mass f ((W.erase x).erase z) n)
      (mem_erase.mpr ⟨Ne.symm same,hy⟩)
    rw [← a,← b,commute W y x]
    apply Nat.add_le_add _ (Nat.mul_le_mul_right _ order)
    apply sum_le_sum
    intro z hz
    obtain ⟨zy,hz⟩ := mem_erase.mp hz
    obtain ⟨zx,zw⟩ := mem_erase.mp hz
    rw [commute W y z,commute W x z]
    exact Nat.mul_le_mul_left _ (ih (W.erase z) (mem_erase.mpr ⟨Ne.symm zx,hx⟩)
      (mem_erase.mpr ⟨Ne.symm zy,hy⟩))

omit [DecidableEq β] in
lemma opposite (W : Finset β) (f g : β → ℕ)
    (rev : ∀ x ∈ W, ∀ y ∈ W, f x ≤ f y → g y ≤ g x) :
    W.card * (∑ x ∈ W, f x * g x) ≤ (∑ x ∈ W, f x) * (∑ x ∈ W, g x) := by
  have pair (x : β) (hx : x ∈ W) (y : β) (hy : y ∈ W) :
      f x * g x + f y * g y ≤ f x * g y + f y * g x := by
    rcases le_total (f x) (f y) with lo|lo
    · nlinarith only [lo,rev x hx y hy lo]
    · nlinarith only [lo,rev y hy x hx lo]
  have both := sum_le_sum (fun x hx => sum_le_sum (fun y hy => pair x hx y hy))
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,← sum_mul] at both
  omega

lemma product_mean (f : β → ℕ) (W : Finset β) (M : ℕ)
    (avg : (∑ x ∈ W, f x) ≤ W.card*M) (n : ℕ) :
    mass f W n ≤ mass (fun _ => 1) W n * M^n := by
  by_cases pos : 0 < W.card
  · induction n with
    | zero => simp [mass]
    | succ n ih =>
      have one : mass (fun _ : β => 1) W (n+1) = (W.card-n)*mass (fun _ => 1) W n := by
        rw [mass]
        simpa only [one_mul] using erase_sum (fun _ => 1) W n
      apply Nat.le_of_mul_le_mul_left _ pos
      rw [one,mass]
      have neg := opposite W f (fun x => mass f (W.erase x) n)
        (fun x hx y hy => reverse_order f W n x y hx hy)
      rw [erase_sum] at neg
      refine le_trans neg ?_
      calc
        _ ≤ W.card*M * ((W.card-n)*(mass (fun _ => 1) W n*M^n)) :=
          Nat.mul_le_mul avg (Nat.mul_le_mul_left _ ih)
        _ = _ := by rw [pow_succ]; ring
  · have eq := card_eq_zero.mp (Nat.eq_zero_of_not_pos pos)
    subst W
    cases n <;> simp [mass]

lemma choose_weighted (U : Finset α) (f : α → β → ℕ) (b : ℕ) (n : ℕ)
    (W : Finset β) (w : α → ℕ) (room : n ≤ W.card)
    (avg : (∑ a ∈ U, w a * mass (f a) W n) ≤ mass (fun _ => 1) W n * b) :
    ∃ S ⊆ W, S.card = n ∧ (∑ a ∈ U, w a * ∏ x ∈ S, f a x) ≤ b := by
  induction n generalizing W w with
  | zero =>
    refine ⟨∅,empty_subset _,rfl,?_⟩
    simpa [mass] using avg
  | succ n ih =>
    let cost := fun x => ∑ a ∈ U, (w a * f a x) * mass (f a) (W.erase x) n
    have total : (∑ x ∈ W, cost x) ≤ ∑ x ∈ W, mass (fun _ => 1) (W.erase x) n * b := by
      unfold cost
      rw [sum_comm,← sum_mul]
      simpa only [mass,one_mul,mul_sum,Nat.mul_assoc] using avg
    have pick : ∃ x ∈ W, cost x ≤ mass (fun _ => 1) (W.erase x) n * b := by
      by_contra none
      apply (Nat.not_lt_of_le total)
      apply sum_lt_sum_of_nonempty (card_pos.mp (by omega : 0 < W.card))
      intro x hx
      exact Nat.lt_of_not_ge (fun h => none ⟨x,hx,h⟩)
    obtain ⟨x,hx,bound⟩ := pick
    obtain ⟨S,sub,count,low⟩ := ih (W.erase x) (fun a => w a * f a x)
      (by rw [card_erase_of_mem hx]; omega) bound
    have fresh : x ∉ S := fun h => notMem_erase x W (sub h)
    refine ⟨insert x S,insert_subset_iff.mpr ⟨hx,sub.trans (erase_subset _ _)⟩,
      by rw [card_insert_of_notMem fresh,count],?_⟩
    simpa only [prod_insert fresh,Nat.mul_assoc] using low

lemma select_rows (U : Finset α) (W : Finset β) (pay : α → β → ℕ) (M : ℕ)
    (avg : ∀ a ∈ U, (∑ w ∈ W, pay a w) ≤ W.card*M) (r : ℕ) (big : r ≤ W.card) :
    ∃ S ⊆ W, S.card = r ∧ (∑ a ∈ U, ∏ w ∈ S, pay a w) ≤ U.card * M^r := by
  have bound : (∑ a ∈ U, mass (pay a) W r) ≤ mass (fun _ => 1) W r * (U.card * M^r) := by
    calc
      _ ≤ ∑ _a ∈ U, mass (fun _ => 1) W r * M^r :=
        sum_le_sum (fun a ha => product_mean (pay a) W M (avg a ha) r)
      _ = _ := by rw [sum_const,smul_eq_mul]; ring
  simpa only [one_mul] using choose_weighted U pay (U.card*M^r) r W (fun _ => 1) big
    (by simpa only [one_mul] using bound)

end OMA.WithoutReplacement
