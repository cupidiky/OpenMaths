namespace OpenMaths.Padding

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib
open WitnessMachinePrimitives CounterMachine BoundedWitness StreamingAddresses

-- COMMON

-- A false initial marker freezes the tape. A true marker consumes a pair.
private def tick (t : Tape) : Tape :=
  if readBit t.1 then (t.1.tail.tail, readBit t.1.tail :: t.2.1, t.2.2) else t

private def finish (t : Tape) : W × W := (t.2.1.reverse, t.1.tail)

private def decode (x : W) : W × W := finish (tick^[x.length] (x,[],[]))

private theorem decode_time : IsPolyTime decode := by
  have left : IsPolyTime (fun t : Tape => t.1) := isPolyTime_fst
  have mid : IsPolyTime (fun t : Tape => t.2.1) := isPolyTime_comp' isPolyTime_fst isPolyTime_snd
  have right : IsPolyTime (fun t : Tape => t.2.2) := isPolyTime_comp' isPolyTime_snd isPolyTime_snd
  have rest := isPolyTime_comp' isPolyTime_tail left
  have pair := isPolyTime_comp' isPolyTime_cons (isPolyTime_pair (isPolyTime_comp' read_time rest) mid)
  have next := isPolyTime_pair (isPolyTime_comp' isPolyTime_tail rest) (isPolyTime_pair pair right)
  have act := isPolyTime_ite (isPolyTime_comp' read_time left) next isPolyTime_id
  have loop := isPolyTime_iterate tick act 6 (by
    rintro ⟨a,b,c⟩
    unfold tick
    split
    · simp only [sizeTape, List.length_cons, List.length_tail]
      omega
    · exact Nat.le_add_right _ _)
  have start : IsPolyTime (fun x : W => (x,([] : W),([] : W))) :=
    isPolyTime_pair isPolyTime_id (isPolyTime_const (([] : W),([] : W)))
  have result := isPolyTime_comp' loop (isPolyTime_pair start isPolyTime_id)
  have last := isPolyTime_pair (isPolyTime_comp' isPolyTime_reverse mid) rest
  have done := isPolyTime_comp' last result
  exact done

-- Malformed inputs always leave an empty suffix, which cannot be valid padding.
private theorem parse (n : ℕ) (x acc : W) (h : x.length ≤ n) :
    match undelimit x with
    | none => (finish (tick^[n] (x,acc,[]))).2 = []
    | some q => finish (tick^[n] (x,acc,[])) = (acc.reverse ++ q.1, q.2) := by
  induction n generalizing x acc with
  | zero =>
    have : x = [] := List.length_eq_zero_iff.mp (by omega)
    subst x
    rfl
  | succ n ih =>
    cases x with
    | nil =>
      have stop : tick ([],acc,[]) = ([],acc,[]) := rfl
      rw [Function.iterate_fixed stop]
      rfl
    | cons b xs =>
      cases b with
      | false =>
        have stop : tick (false :: xs,acc,[]) = (false :: xs,acc,[]) := rfl
        rw [Function.iterate_fixed stop]
        simp [undelimit, finish]
      | true =>
        rw [Function.iterate_succ_apply]
        cases xs with
        | nil =>
          exact ih [] (false :: acc) (Nat.zero_le _)
        | cons b bs =>
          have smaller := ih bs (b :: acc) (by simp only [List.length_cons] at h; omega)
          have step : tick (true :: b :: bs,acc,[]) = (bs,b :: acc,[]) := rfl
          rw [step, undelimit]
          cases e : undelimit bs with
          | none => rw [e] at smaller; exact smaller
          | some q =>
            rw [e] at smaller
            simpa only [Option.map_some, List.reverse_cons, List.append_assoc, List.singleton_append]
              using smaller

private theorem decode_spec (x : W) :
    match undelimit x with
    | none => (decode x).2 = []
    | some q => decode x = q := by
  have h := parse x.length x [] le_rfl
  cases e : undelimit x with
  | none => rw [e] at h; exact h
  | some q =>
    rw [e] at h
    simpa only [List.reverse_nil, List.nil_append, Prod.mk.eta, decode] using h

private theorem zeros (n : ℕ) : index (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, index_cons, ih]

private theorem pow_time (p : Polynomial ℕ) :
    IsPolyTime (fun x : W => 2 ^ p.eval x.length) := by
  have bits := isPolyTime_comp' isPolyTime_cons
    (isPolyTime_pair (isPolyTime_const true) (isPolyTime_unaryPoly p))
  have val := isPolyTime_comp' AddressMachine.isPolyTime_index bits
  have eq : (fun x : W => index (true :: List.replicate (p.eval x.length) false)) =
      (fun x : W => 2 ^ p.eval x.length) := by
    funext x
    simp [index_cons, zeros]
  rw [← eq]
  exact val

private theorem ones (xs : W) :
    index xs + 1 = 2 ^ xs.length ↔ xs = List.replicate xs.length true := by
  induction xs with
  | nil => decide
  | cons b bs ih =>
    have bound := address_bound bs
    rw [index_cons, List.length_cons, pow_succ, List.replicate_succ]
    cases b with
    | false => simp only [cond_false, Nat.mul_zero, Nat.zero_add, List.cons.injEq]; simp; omega
    | true =>
      simp only [cond_true, Nat.mul_one, List.cons.injEq, true_and, ← ih]
      omega

private def allOnes (w : W) := decide (index w + 1 = 2 ^ w.length)

private theorem ones_time : IsPolyTime allOnes := by
  have next := isPolyTime_comp' isPolyTime_natSucc AddressMachine.isPolyTime_index
  have pow : IsPolyTime (fun w : W => 2 ^ w.length) := by
    simpa using pow_time Polynomial.X
  have both := isPolyTime_comp' StreamingNumbers.time_nat_eq (isPolyTime_pair next pow)
  exact both

private theorem check_pad (w : W) (m : ℕ) :
    (decide (w.length = m) && allOnes w) = decide (w = List.replicate m true) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, allOnes, ones]
  constructor
  · rintro ⟨h,all⟩
    rwa [h] at all
  · intro h
    subst w
    simp

private def verify (p : Polynomial ℕ) (R : W × W → Bool) (t : W × W) :=
  let q := decode t.1
  (decide (q.2.length = 2 ^ p.eval q.1.length) && allOnes q.2) &&
    (!decide (q.2.length < t.2.length)) && R (q.1,t.2)

private theorem verify_time (p : Polynomial ℕ) (R : W × W → Bool) (hr : IsPolyTime R) :
    IsPolyTime (verify p R) := by
  have y : IsPolyTime (Prod.fst : W × W → W) := isPolyTime_fst
  have w : IsPolyTime (Prod.snd : W × W → W) := isPolyTime_snd
  have parseTime := isPolyTime_comp' decode_time y
  have first := isPolyTime_comp' isPolyTime_fst parseTime
  have pad := isPolyTime_comp' isPolyTime_snd parseTime
  have padSize := isPolyTime_comp' time_length pad
  have target := isPolyTime_comp' (pow_time p) first
  have equal := isPolyTime_comp' StreamingNumbers.time_nat_eq (isPolyTime_pair padSize target)
  have bits := isPolyTime_comp' ones_time pad
  have ok := isPolyTime_comp' StreamingNumbers.time_and (isPolyTime_pair equal bits)
  have exceedsBudget := isPolyTime_comp' isPolyTime_natLt
    (isPolyTime_pair padSize (isPolyTime_comp' time_length w))
  have valid := isPolyTime_comp' StreamingNumbers.time_and
    (isPolyTime_pair ok (isPolyTime_comp' isPolyTime_not exceedsBudget))
  have run := isPolyTime_comp' hr (isPolyTime_pair first w)
  have h := isPolyTime_comp' StreamingNumbers.time_and (isPolyTime_pair valid run)
  exact h

theorem solve : OMA.R_ComplexityTheory_P_ne_NP_R11.H2 := by
  intro p R hr
  convert verify_time p R hr using 1
  funext t
  rcases t with ⟨y,w⟩
  have h := decode_spec y
  cases e : undelimit y with
  | none =>
    rw [e] at h
    have noPad : (decode y).2 = [] := h
    have positive : 0 < 2 ^ p.eval (decode y).1.length := Nat.pow_pos (by decide)
    simp [verify, noPad, Nat.ne_of_lt positive]
  | some q =>
    rw [e] at h
    have yes : decode y = q := h
    simp only [verify, yes, check_pad]
    have bound : (!decide (q.2.length < w.length)) = decide (w.length ≤ q.2.length) := by
      apply Bool.eq_iff_iff.mpr
      simp
    rw [bound]

end OpenMaths.Padding

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R11.H2 :=
  OpenMaths.Padding.solve
