import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1

/-
# A simultaneous strict majority on all inputs of a given length

Weight each input by four to the number of errors so far. The average
weight after appending a vote is at most seven quarters of its old value.
A tie would grow at rate two, so six votes per bit suffice.
-/

open ComplexityTheory

set_option maxHeartbeats 1400000 in
theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1.H2 := by
  intro n A nonempty test L margin
  have inputs (r : ℕ) : ∃ Y : Finset (List Bool),
      (∀ y, y ∈ Y ↔ y.length = r) ∧ Y.card ≤ 2 ^ r := by
    induction r with
    | zero =>
      refine ⟨{[]}, ?_, by simp⟩
      intro y
      simp
    | succ r ih =>
      obtain ⟨B,words,count⟩ := ih
      let addBit : List Bool × Bool → List Bool := fun z => z.2 :: z.1
      let pairs := B ×ˢ (Finset.univ : Finset Bool)
      refine ⟨pairs.image addBit,?_,?_⟩
      · intro y
        rw [Finset.mem_image]
        constructor
        · rintro ⟨⟨w,b⟩,hw,rfl⟩
          have len := (words w).mp (Finset.mem_product.mp hw).1
          simp [addBit,len]
        · intro len
          cases y with
          | nil => simp at len
          | cons b w =>
            refine ⟨(w,b), Finset.mem_product.mpr ⟨(words w).mpr ?_,Finset.mem_univ _⟩, rfl⟩
            exact Nat.succ.inj (by simpa only [List.length_cons] using len)
      · apply le_trans Finset.card_image_le
        dsimp only [pairs]
        rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, pow_succ]
        exact Nat.mul_le_mul_right _ count
  obtain ⟨Y,all,size⟩ := inputs n
  let err := fun (s : List (List Bool)) (y : List Bool) =>
    (s.filter (fun a => test (a,y) != L y)).length
  let cost := fun s y => (4 : ℕ) ^ err s y
  let W := fun s => ∑ y ∈ Y, cost s y
  have column (s : List (List Bool)) (y : List Bool) (hy : y ∈ Y) :
      (∑ a ∈ A, 4 * cost (a :: s) y) ≤ A.card * (7 * cost s y) := by
    let G := A.filter (fun a => test (a,y) = L y)
    have balance : (∑ a ∈ A, 4 * cost (a :: s) y) + G.card * (12 * cost s y) =
        A.card * (16 * cost s y) := by
      calc
        _ = (∑ a ∈ A, 4 * cost (a :: s) y) + ∑ _a ∈ G, 12 * cost s y := by
          rw [Finset.sum_const, smul_eq_mul]
        _ = ∑ _a ∈ A, 16 * cost s y := by
          dsimp only [G]
          rw [Finset.sum_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl ?_
          intro a _
          by_cases h : test (a,y) = L y
          · have ok : err (a :: s) y = err s y := by simp [err,h]
            rw [if_pos h]
            dsimp only [cost]
            rw [ok]
            omega
          · have bad : err (a :: s) y = err s y + 1 := by
              simp [err,bne_iff_ne,h]
            rw [if_neg h]
            dsimp only [cost]
            rw [bad,pow_succ]
            omega
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    have many : 3 * A.card ≤ 4 * G.card := (margin y ((all y).mp hy)).le
    have lower := Nat.mul_le_mul_right (cost s y) many
    rw [Nat.mul_assoc,Nat.mul_assoc] at lower
    rw [Nat.mul_left_comm G.card, Nat.mul_left_comm A.card] at balance
    rw [Nat.mul_left_comm A.card]
    omega
  have update (s : List (List Bool)) : ∃ a ∈ A, 4 * W (a :: s) ≤ 7 * W s := by
    have total : (∑ a ∈ A, 4 * W (a :: s)) ≤ ∑ _a ∈ A, 7 * W s := by
      calc
        _ = ∑ y ∈ Y, ∑ a ∈ A, 4 * cost (a :: s) y := by
          simp only [W,Finset.mul_sum]
          rw [Finset.sum_comm]
        _ ≤ ∑ y ∈ Y, A.card * (7 * cost s y) := Finset.sum_le_sum (column s)
        _ = _ := by
          rw [Finset.sum_const,smul_eq_mul]
          simp only [W,Finset.mul_sum]
    by_contra none
    have worse (a : List Bool) (ha : a ∈ A) : 7 * W s < 4 * W (a :: s) :=
      Nat.lt_of_not_ge (fun h => none ⟨a,ha,h⟩)
    obtain ⟨a,ha⟩ := nonempty
    exact (Nat.not_lt_of_le total) (Finset.sum_lt_sum
      (fun b hb => (worse b hb).le) ⟨a,ha,worse a ha⟩)
  have build (j : ℕ) : ∃ s : List (List Bool), s.length = j ∧ (∀ a ∈ s, a ∈ A) ∧
      4 ^ j * W s ≤ 7 ^ j * 2 ^ n := by
    induction j with
    | zero => exact ⟨[],rfl,by simp,by simpa [W,cost,err] using size⟩
    | succ j ih =>
      obtain ⟨s,len,inside,bound⟩ := ih
      obtain ⟨a,ha,gain⟩ := update s
      refine ⟨a :: s,by rw [List.length_cons,len],List.forall_mem_cons.mpr ⟨ha,inside⟩,?_⟩
      rw [pow_succ, pow_succ, Nat.mul_assoc, Nat.mul_assoc]
      calc
        _ ≤ 4 ^ j * (7 * W s) := Nat.mul_le_mul_left _ gain
        _ = 7 * (4 ^ j * W s) := Nat.mul_left_comm _ _ _
        _ ≤ 7 * (7 ^ j * 2 ^ n) := Nat.mul_le_mul_left _ bound
        _ = _ := Nat.mul_left_comm _ _ _
  let m := 6 * (n + 1)
  obtain ⟨s,len,inside,bound⟩ := build m
  refine ⟨s,len,inside,?_⟩
  intro y hy
  change 2 * err s y < s.length
  rw [len]
  have cap : 7 ^ m * 2 ^ n < 8 ^ m := by
    calc
      _ < 7 ^ m * 2 ^ (n+1) := by
        apply Nat.mul_lt_mul_of_pos_left _ (Nat.pow_pos (by decide))
        have hp : 0 < 2 ^ n := Nat.pow_pos (by decide)
        rw [pow_succ]
        omega
      _ ≤ 8 ^ m := by
        unfold m
        rw [pow_mul, pow_mul, ← mul_pow]
        exact Nat.pow_le_pow_left (by decide) _
  by_contra lose
  have high : 2 ^ m ≤ W s := by
    calc
      _ ≤ 2 ^ (2 * err s y) := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt lose)
      _ = cost s y := by rw [pow_mul]; rfl
      _ ≤ W s := Finset.single_le_sum (f := cost s) (fun _ _ => Nat.zero_le _) ((all y).mpr hy)
  apply (Nat.not_le_of_lt cap)
  calc
    8 ^ m = 4 ^ m * 2 ^ m := by rw [← mul_pow, show (4 : ℕ) * 2 = 8 by decide]
    _ ≤ 4 ^ m * W s := Nat.mul_le_mul_left _ high
    _ ≤ _ := bound
