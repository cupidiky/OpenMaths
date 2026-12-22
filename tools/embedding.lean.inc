namespace OpenMaths.Embedding

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib
open WitnessMachinePrimitives CounterMachine BoundedWitness StreamingAddresses

-- COMMON

-- Complement the address to count from the right-hand end.
private def flipStep (t : Tape) : Tape :=
  (t.1.tail, (!readBit t.1) :: t.2.1, t.2.2)

private theorem flip_loop (bs acc : W) :
    ((flipStep^[bs.length]) (bs, acc, ([] : W))).2.1 =
      (bs.map Bool.not).reverse ++ acc := by
  induction bs generalizing acc with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    change ((flipStep^[bs.length]) (bs, (!b) :: acc, ([] : W))).2.1 = _
    rw [ih]
    simp

private theorem flip_time : IsPolyTime (fun bs : W => bs.map Bool.not) := by
  have first : IsPolyTime (fun a : Tape => a.1) := isPolyTime_fst
  have acc : IsPolyTime (fun a : Tape => a.2.1) := isPolyTime_comp' isPolyTime_fst isPolyTime_snd
  have last : IsPolyTime (fun a : Tape => a.2.2) := isPolyTime_comp' isPolyTime_snd isPolyTime_snd
  have b := isPolyTime_comp' isPolyTime_not (isPolyTime_comp' read_time first)
  have push := isPolyTime_comp' isPolyTime_cons (isPolyTime_pair b acc)
  have tick : IsPolyTime flipStep :=
    isPolyTime_pair (isPolyTime_comp' isPolyTime_tail first) (isPolyTime_pair push last)
  have loop := isPolyTime_iterate flipStep tick 6 (by
    rintro ⟨a,b,c⟩
    simp only [flipStep, sizeTape, List.length_cons, List.length_tail]
    omega)
  have inp : IsPolyTime (fun w : W => w) := isPolyTime_id
  have init := isPolyTime_pair inp (isPolyTime_const (([] : W),([] : W)))
  have done := isPolyTime_comp' acc (isPolyTime_comp' loop (isPolyTime_pair init inp))
  have h := isPolyTime_comp' isPolyTime_reverse done
  have eq : (fun w : W => (((flipStep^[w.length]) (w, ([] : W), ([] : W))).2.1).reverse) =
      (fun w : W => w.map Bool.not) := by
    funext w
    rw [flip_loop, List.append_nil, List.reverse_reverse]
  rw [← eq]
  exact h

private theorem opposite (addr : W) :
    index (addr.map Bool.not) + index addr + 1 = 2 ^ addr.length := by
  induction addr with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons, index_cons, index_cons, List.length_map, List.length_cons, pow_succ]
    cases b <;> simp only [Bool.not_true, Bool.not_false, cond_true, cond_false,
      Nat.mul_zero, Nat.mul_one] <;> omega

-- The tape contains the complemented address, a unary counter and the remaining word.
private def scan (t : Tape) : Tape :=
  (t.1, false :: t.2.1,
    if decide (t.2.1.length < index t.1) then t.2.2.tail else t.2.2)

private theorem scan_time : IsPolyTime scan := by
  have addr : IsPolyTime (fun a : Tape => a.1) := isPolyTime_fst
  have used : IsPolyTime (fun a : Tape => a.2.1) := isPolyTime_comp' isPolyTime_fst isPolyTime_snd
  have word : IsPolyTime (fun a : Tape => a.2.2) := isPolyTime_comp' isPolyTime_snd isPolyTime_snd
  have inc := isPolyTime_comp' isPolyTime_cons (isPolyTime_pair (isPolyTime_const false) used)
  have small := isPolyTime_comp' isPolyTime_natLt (isPolyTime_pair
    (isPolyTime_comp' time_length used) (isPolyTime_comp' AddressMachine.isPolyTime_index addr))
  have next := isPolyTime_ite small (isPolyTime_comp' isPolyTime_tail word) word
  have h := isPolyTime_pair addr (isPolyTime_pair inc next)
  exact h

private theorem scan_drop (a : W) (n : ℕ) (u w : W) :
    (scan^[n] (a,u,w)).2.2 = w.drop (min n (index a - u.length)) := by
  induction n generalizing u w with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    by_cases test : u.length < index a
    · have h : scan (a,u,w) = (a,false :: u,w.tail) := by simp [scan, test]
      have tail : w.tail = w.drop 1 := by cases w <;> rfl
      rw [h, ih, List.length_cons, tail, List.drop_drop]
      congr 1
      omega
    · have h : scan (a,u,w) = (a,false :: u,w) := by simp [scan, test]
      rw [h, ih, List.length_cons]
      congr 1
      omega

private def selectBit (t : W × W) : Bool := (t.2[index t.1]?).getD false

private theorem select_time : IsPolyTime selectBit := by
  have loop := isPolyTime_iterate scan scan_time 6 (by
    rintro ⟨a,b,c⟩
    simp only [scan, sizeTape, List.length_cons]
    split <;> simp only [List.length_tail, Nat.add_assoc] <;> omega)
  have a : IsPolyTime (Prod.fst : W × W → W) := isPolyTime_fst
  have w : IsPolyTime (Prod.snd : W × W → W) := isPolyTime_snd
  have init := isPolyTime_pair a (isPolyTime_pair (isPolyTime_const ([] : W)) w)
  have last : IsPolyTime (fun t : Tape => t.2.2) := isPolyTime_comp' isPolyTime_snd isPolyTime_snd
  have done := isPolyTime_comp' last (isPolyTime_comp' loop (isPolyTime_pair init w))
  have lookup := isPolyTime_comp' read_time done
  have eq : (fun t : W × W => readBit (scan^[t.2.length] (t.1,[],t.2)).2.2) = selectBit := by
    funext t
    rcases t with ⟨addr,x⟩
    simp only [scan_drop, List.length_nil, Nat.sub_zero, readBit, selectBit,
      List.headD_eq_head?_getD, List.head?_drop]
    rcases le_total (index addr) x.length with h | h
    · rw [min_eq_right h]
    · rw [min_eq_left h, List.getElem?_eq_none h, List.getElem?_eq_none (by omega)]
  rw [← eq]
  exact lookup

private def valid (p : Polynomial ℕ) (r : W × W → Bool) (code : W) (n : ℕ) : Bool :=
  let t := StreamingPayload.decode code
  decide (t.1.length < n) && (!decide (p.eval t.1.length < t.2.1.length)) && r (t.1,t.2.1)

private def evaluate (p : Polynomial ℕ) (r : W × W → Bool) (t : W × W) : Bool :=
  if valid p r t.1 t.2.length then
    selectBit (t.2.map Bool.not, (true :: (StreamingPayload.decode t.1).1).reverse)
  else false

private theorem eval_time (p : Polynomial ℕ) (r : W × W → Bool) (hr : IsPolyTime r) :
    IsPolyTime (evaluate p r) := by
  have c : IsPolyTime (Prod.fst : W × W → W) := isPolyTime_fst
  have a : IsPolyTime (Prod.snd : W × W → W) := isPolyTime_snd
  have triple := isPolyTime_comp' StreamingPayload.isPolyTime_decode c
  have y := isPolyTime_comp' isPolyTime_fst triple
  have u := isPolyTime_comp' isPolyTime_fst (isPolyTime_comp' isPolyTime_snd triple)
  have enough := isPolyTime_comp' isPolyTime_natLt
    (isPolyTime_pair (isPolyTime_comp' time_length y) (isPolyTime_comp' time_length a))
  have cap := isPolyTime_comp' time_length (isPolyTime_comp' (isPolyTime_unaryPoly p) y)
  have fits := isPolyTime_comp' isPolyTime_not (isPolyTime_comp' isPolyTime_natLt
    (isPolyTime_pair cap (isPolyTime_comp' time_length u)))
  have ok := isPolyTime_comp' StreamingNumbers.time_and (isPolyTime_pair enough fits)
  have accept := isPolyTime_comp' hr (isPolyTime_pair y u)
  have check := isPolyTime_comp' StreamingNumbers.time_and (isPolyTime_pair ok accept)
  have v : IsPolyTime (fun t : W × W => valid p r t.1 t.2.length) := by
    change IsPolyTime (fun t : W × W =>
      let b := StreamingPayload.decode t.1
      decide (b.1.length < t.2.length) && (!decide (p.eval b.1.length < b.2.1.length)) &&
        r (b.1,b.2.1))
    have aux : IsPolyTime (fun t : W × W =>
        let b := StreamingPayload.decode t.1
        decide (b.1.length < t.2.length) &&
          (!decide ((List.replicate (p.eval b.1.length) false).length < b.2.1.length)) &&
          r (b.1,b.2.1)) := check
    simpa only [List.length_replicate] using aux
  have mark := isPolyTime_comp' isPolyTime_cons (isPolyTime_pair (isPolyTime_const true) y)
  have word := isPolyTime_comp' isPolyTime_reverse mark
  have bit := isPolyTime_comp' select_time (isPolyTime_pair (isPolyTime_comp' flip_time a) word)
  have h := isPolyTime_ite v bit (isPolyTime_const false)
  exact h

private def pad (n : ℕ) (y : W) : W :=
  List.replicate (2 ^ n - (y.length + 1)) false ++ (true :: y)

private theorem room (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

private theorem pad_length (n : ℕ) (y : W) (h : y.length < n) :
    (pad n y).length = 2 ^ n := by
  have := room n
  simp only [pad, List.length_append, List.length_replicate, List.length_cons]
  omega

private theorem at_marker (n : ℕ) (y : W) :
    ((pad n y)[2 ^ n - (y.length + 1)]?).getD false = true := by
  unfold pad
  rw [List.getElem?_append_right (by simp)]
  simp

private theorem at_address (n : ℕ) (addr y : W) (ha : addr.length = n) (hy : y.length < n) :
    selectBit (addr.map Bool.not, (true :: y).reverse) = ((pad n y)[index addr]?).getD false := by
  have opp := opposite addr
  rw [ha] at opp
  have space := room n
  simp only [selectBit, pad]
  by_cases low : index addr < 2 ^ n - (y.length + 1)
  · rw [List.getElem?_append_left (by simpa only [List.length_replicate] using low)]
    rw [List.getElem?_eq_none (by simp only [List.length_reverse, List.length_cons]; omega)]
    simp [List.getElem?_eq_getElem (show index addr < (List.replicate (2 ^ n - (y.length + 1)) false).length
      by simpa only [List.length_replicate] using low)]
  · rw [List.getElem?_append_right (by simp only [List.length_replicate]; omega)]
    rw [List.length_replicate]
    rw [List.getElem?_eq_getElem (by simp only [List.length_reverse, List.length_cons]; omega),
        List.getElem?_eq_getElem (by simp only [List.length_cons]; omega), List.getElem_reverse]
    simp only [Option.getD_some]
    congr 1
    simp only [List.length_cons]
    omega

private theorem unmark (u v : ℕ) (z y : W)
    (h : List.replicate u false ++ (true :: z) = List.replicate v false ++ (true :: y)) :
    z = y := by
  induction u generalizing v with
  | zero =>
    cases v <;> simp [List.replicate_succ] at h
    exact h
  | succ u ih =>
    cases v with
    | zero => simp [List.replicate_succ] at h
    | succ v =>
      apply ih v
      simpa only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] using h

private theorem eval_correct (p : Polynomial ℕ) (r : W × W → Bool)
    (n : ℕ) (code addr : W) (ha : addr.length = n) (h : valid p r code n = true) :
    evaluate p r (code,addr) = ((pad n (StreamingPayload.decode code).1)[index addr]?).getD false := by
  have h' := h
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h'
  simp only [evaluate, ha, h, if_true]
  exact at_address n addr _ ha h'.1.1

private theorem recover (p : Polynomial ℕ) (r : W × W → Bool) (n : ℕ) (y code : W)
    (hy : y.length < n)
    (matchesAll : ∀ addr : W, addr.length = n →
      evaluate p r (code, addr) = ((pad n y)[index addr]?).getD false) :
    ∃ u : W, u.length ≤ p.eval y.length ∧ r (y,u) = true := by
  have space := room n
  obtain ⟨a, ⟨ha, ia⟩, _⟩ :=
    address_exists_unique n (2 ^ n - (y.length + 1)) (by omega)
  have mark := matchesAll a ha
  rw [ia, at_marker] at mark
  have ok : valid p r code n = true := by
    by_contra neg
    simp [evaluate, ha, neg] at mark
  have fields := ok
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    Nat.not_lt] at fields
  let z := (StreamingPayload.decode code).1
  have hz : z.length < n := fields.1.1
  have same : pad n z = pad n y := by
    apply List.ext_getElem
    · rw [pad_length n z hz, pad_length n y hy]
    intro i hi hj
    obtain ⟨addr, ⟨hlen, hindex⟩, _⟩ :=
      address_exists_unique n i (by rwa [pad_length n z hz] at hi)
    have bits := matchesAll addr hlen
    rw [eval_correct p r n code addr hlen ok, hindex] at bits
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at bits
    exact bits
  have eq : z = y := unmark _ _ _ _ same
  subst y
  exact ⟨_, fields.1.2, fields.2⟩

theorem solve : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2.H2 := by
  rintro L ⟨p,r,hr,spec⟩
  let q : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + Polynomial.C 3 * p + Polynomial.C 2
  have width (m : ℕ) : q.eval m = 3*m + 3*p.eval m + 2 := by simp [q]
  have big (m : ℕ) : m < q.eval m := by rw [width]; omega
  refine ⟨q, evaluate p r, eval_time p r hr, ?_, ?_⟩
  · intro m
    have := big m
    have := room (q.eval m)
    omega
  intro y
  let n := q.eval y.length
  have hy : y.length < n := big _
  rw [spec]
  simp only [List.append_assoc, List.singleton_append]
  constructor
  · rintro ⟨u,hu,hu'⟩
    let code := StreamingPayload.encode (y,u,[])
    refine ⟨code, ?_, ?_⟩
    · have bound : code.length ≤ n := by
        dsimp only [code,n]
        rw [StreamingPayload.encode_length, width, List.length_nil]
        omega
      exact bound.trans ((Nat.le_succ n).trans (Nat.le_self_pow (by decide : 4 ≠ 0) (n + 1)))
    · intro addr ha
      have ok : valid p r code n = true := by
        simp [valid, code, StreamingPayload.decode_encode, hy, Nat.not_lt.mpr hu, hu']
      have h := eval_correct p r n code addr ha ok
      have decode : StreamingPayload.decode code = (y,u,[]) :=
        StreamingPayload.decode_encode y u []
      rw [decode] at h
      exact h
  · rintro ⟨code, _, matchesAll⟩
    exact recover p r n y code hy matchesAll

end OpenMaths.Embedding

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2.H2 :=
  OpenMaths.Embedding.solve
