namespace OpenMaths.SatPrefix

open ComplexityTheory BitstringEncoding Computability Turing StateTransition
open OMA.PolyTimeLib PnpBitLists WitnessMachinePrimitives

-- MACHINE

private abbrev W := List Bool
private abbrev Tape := W × W × W

private theorem size (w : W) : (bitEncode w).length = 3 * w.length := by
  induction w with
  | nil => rfl
  | cons b t ih =>
    change (true :: b :: false :: bitEncode t).length = 3 * (b :: t).length
    simp only [List.length_cons, ih]
    omega

private theorem sizeTape (a b c : W) :
    (bitEncode (a,b,c)).length = 6*a.length + 6*b.length + 3*c.length + 2 := by
  change (delimit (bitEncode a) ++ (delimit (bitEncode b) ++ bitEncode c)).length = _
  simp only [List.length_append, length_delimit, size]
  omega

private theorem first_time : IsPolyTime (fun w : W => w.take 1) := by
  have loop := isPolyTime_iterate (List.tail : W → W) isPolyTime_tail 0 (by
    intro w
    simp only [size, List.length_tail]
    omega)
  have h := isPolyTime_comp' loop (isPolyTime_pair isPolyTime_reverse isPolyTime_tail)
  have skip (a b : W) : List.tail^[a.length] (a ++ b) = b := by
    induction a with
    | nil => rfl
    | cons x xs ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      exact ih
  have e : (fun w : W => List.tail^[w.tail.length] w.reverse) =
      (fun w : W => w.take 1) := by
    funext w
    cases w with
    | nil => rfl
    | cons x xs =>
      simpa only [List.length_reverse, List.reverse_cons, List.tail_cons, List.take_succ_cons,
        List.take_zero] using skip xs.reverse [x]
  rw [← e]
  exact h

private def chunk (a i : W) : W :=
  let l := (a.take 1 ++ i) ++ [false]
  (l ++ l) ++ l

private def move (s : Tape) : Tape :=
  (s.1.tail, s.2.1 ++ [true], s.2.2 ++ chunk s.1 s.2.1)

private theorem move_time : IsPolyTime move := by
  have a : IsPolyTime (fun s : Tape => s.1) := isPolyTime_fst
  have i : IsPolyTime (fun s : Tape => s.2.1) := isPolyTime_comp' isPolyTime_fst isPolyTime_snd
  have r : IsPolyTime (fun s : Tape => s.2.2) := isPolyTime_comp' isPolyTime_snd isPolyTime_snd
  have add {f g : Tape → W} (hf : IsPolyTime f) (hg : IsPolyTime g) :
      IsPolyTime (fun s => f s ++ g s) :=
    isPolyTime_comp' isPolyTime_append (isPolyTime_pair hf hg)
  have lit := add (add (isPolyTime_comp' first_time a) i) (isPolyTime_const [false])
  have out := add r (add (add lit lit) lit)
  exact isPolyTime_pair (isPolyTime_comp' isPolyTime_tail a)
    (isPolyTime_pair (add i (isPolyTime_const [true])) out)

-- The unary counter grows by one even on arbitrary initial tapes.
private def counterSize (s : Tape) := s.2.1.length

private theorem bounded : ∀ s : Tape, counterSize s ≤ (bitEncode s).length := by
  rintro ⟨a,i,r⟩
  rw [sizeTape]
  change i.length ≤ _
  omega

private theorem slow : ∀ s : Tape, counterSize (move s) ≤ counterSize s + 1 := by
  intro s
  simp [counterSize, move]

private theorem cost : ∀ s : Tape, (bitEncode (move s)).length ≤
    (bitEncode s).length + (9 * counterSize s + 24) := by
  rintro ⟨a,i,r⟩
  simp only [move, sizeTape, counterSize, chunk, List.length_append, List.length_take,
    List.length_cons, List.length_nil, List.length_tail]
  omega

private def coded (w : W) : W := ((move^[w.length]) (w, [], [])).2.2

private def pin (p : W × W) : W := coded p.2 ++ p.1

private theorem pin_time : IsPolyTime pin := by
  have loop := isPolyTime_linearGrowth move move_time counterSize bounded slow cost
  have start : IsPolyTime (fun w : W => (w, ([] : W), ([] : W))) :=
    isPolyTime_pair isPolyTime_id (isPolyTime_const (([] : W), ([] : W)))
  have out : IsPolyTime (fun s : Tape => s.2.2) := isPolyTime_comp' isPolyTime_snd isPolyTime_snd
  have time := isPolyTime_comp' out (isPolyTime_comp' loop (isPolyTime_pair start isPolyTime_id))
  have code : IsPolyTime coded := time
  have right : IsPolyTime (Prod.snd : W × W → W) := isPolyTime_snd
  have left : IsPolyTime (Prod.fst : W × W → W) := isPolyTime_fst
  have result := isPolyTime_comp' isPolyTime_append (isPolyTime_pair (isPolyTime_comp' code right) left)
  exact result

-- PARSER

private def one (b : Bool) (i : ℕ) : W := (b :: List.replicate i true) ++ [false]
private def block (b : Bool) (i : ℕ) := (one b i ++ one b i) ++ one b i
private def units : ℕ → W → W
  | _, [] => []
  | i, b :: bs => block b i ++ units (i+1) bs

private theorem emitted (w : W) (i : ℕ) (acc : W) :
    (move^[w.length] (w, List.replicate i true, acc)).2.2 = acc ++ units i w := by
  induction w generalizing i acc with
  | nil => simp [units]
  | cons b w ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have rep : List.replicate i true ++ [true] = List.replicate (i+1) true := by
      induction i with
      | zero => rfl
      | succ i h => rw [List.replicate_succ, List.cons_append, h, ← List.replicate_succ]
    have step : move (b :: w, List.replicate i true, acc) =
        (w, List.replicate (i+1) true, acc ++ block b i) := by
      change (w, List.replicate i true ++ [true], acc ++ block b i) = _
      rw [rep]
    rw [step, ih, units, List.append_assoc]

private theorem pin_eq (x w : W) : pin (x,w) = units 0 w ++ x := by
  have e := emitted w 0 []
  simpa [pin, coded] using congrArg (fun t => t ++ x) e

private def triples : ℕ → W → List Clause
  | _, [] => []
  | i, b :: bs => ((b,i),(b,i),(b,i)) :: triples (i+1) bs

private theorem unary_ok (i : ℕ) (t : W) :
    unary (List.replicate i true ++ false :: t) = some (i,t) := by
  induction i with
  | zero => rfl
  | succ i h =>
    rw [List.replicate_succ, List.cons_append]
    change (unary (List.replicate i true ++ false :: t)).map
      (fun p => (p.1+1,p.2)) = _
    rw [h]
    rfl

private theorem lit_ok (b : Bool) (i : ℕ) (t : W) :
    lit (one b i ++ t) = some ((b,i),t) := by
  unfold one
  rw [List.append_assoc]
  change (unary (List.replicate i true ++ false :: t)).map (fun p => ((b,p.1),p.2)) = _
  rw [unary_ok]
  rfl

private theorem block_ok (b : Bool) (i : ℕ) (t : W) :
    clause (block b i ++ t) = some (((b,i),(b,i),(b,i)),t) := by
  simp [clause, block, List.append_assoc, lit_ok, Option.bind]

private theorem fuel (x : W) (cs : List Clause) (n m : ℕ)
    (h : formula n x = some cs) (le : n ≤ m) : formula m x = some cs := by
  induction n generalizing x cs m with
  | zero =>
    cases x with
    | nil =>
      change some [] = some cs at h
      cases m <;> exact h
    | cons b xs => exact nomatch (show (none : Option (List Clause)) = some cs from h)
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      cases x with
      | nil => exact h
      | cons b xs =>
        have recEq (k : ℕ) : formula (k+1) (b::xs) =
            (clause (b::xs)).bind (fun v => (formula k v.2).bind
              (fun ys => some (v.1 :: ys))) := rfl
        rw [recEq] at h ⊢
        cases e : clause (b::xs) with
        | none => simp [e] at h
        | some p =>
          rcases p with ⟨c, rest⟩
          cases d : formula n rest with
          | none => simp [e,d] at h
          | some ys =>
            have d' := ih rest ys m d (by omega)
            simp [e,d] at h
            simpa [d'] using h

private theorem parse_units (w : W) (i : ℕ) (x : W) (cs : List Clause)
    (h : formula x.length x = some cs) (n : ℕ) (le : x.length + w.length ≤ n) :
    formula n (units i w ++ x) = some (triples i w ++ cs) := by
  induction w generalizing i n with
  | nil => exact fuel x cs _ _ h (by simpa using le)
  | cons b w ih =>
    rw [List.length_cons] at le
    cases n with
    | zero => omega
    | succ n =>
      rw [units, List.append_assoc, triples, List.cons_append]
      generalize ht : units (i+1) w ++ x = t
      change (clause (block b i ++ t)).bind (fun v => (formula n v.2).bind
        (fun ys => some (v.1 :: ys))) = _
      rw [block_ok]
      have d := ih (i+1) n (by omega)
      rw [ht] at d
      simp [d]

private theorem enough (w : W) (i : ℕ) : w.length ≤ (units i w).length := by
  induction w generalizing i with
  | nil => exact Nat.zero_le _
  | cons b w ih =>
    have := ih (i+1)
    simp only [units, List.length_append, block, one, List.length_cons, List.length_nil]
    omega

private def bound (n : ℕ) (cs : List Clause) : Prop :=
  ∀ c ∈ cs, c.1.2 < n ∧ c.2.1.2 < n ∧ c.2.2.2 < n

private def bit (v : W) (i : ℕ) := v[i]?.getD false
private def sat (cs : List Clause) (v : W) : Prop :=
  ∀ c ∈ cs, bit v c.1.2 = c.1.1 ∨ bit v c.2.1.2 = c.2.1.1 ∨ bit v c.2.2.2 = c.2.2.1

private theorem accept (x v : W) (cs : List Clause) (h : formula x.length x = some cs) :
    R (x,v) = true ↔ v.length = x.length + 1 ∧ bound (x.length+1) cs ∧ sat cs v := by
  simp [R, h, bound, sat, bit, List.all_eq_true, and_assoc, or_assoc]

private theorem sat_transport {cs : List Clause} {n : ℕ} {a b : W}
    (ok : bound n cs) (ha : sat cs a) (eq : ∀ j < n, bit b j = bit a j) : sat cs b := by
  intro c hc
  obtain ⟨hu,hv,hw⟩ := ok c hc
  rw [eq _ hu, eq _ hv, eq _ hw]
  exact ha c hc

private theorem resize (v : W) (n : ℕ) :
    ∃ z : W, z.length = n ∧ ∀ j < n, bit z j = bit v j := by
  refine ⟨List.ofFn (fun i : Fin n => bit v i.val), List.length_ofFn, ?_⟩
  intro j hj
  unfold bit
  rw [List.getElem?_eq_getElem (by simpa using hj)]
  simp

private theorem decide_sat (x : W) (cs : List Clause) (h : formula x.length x = some cs) :
    L x = true ↔ bound (x.length+1) cs ∧ ∃ v, sat cs v := by
  classical
  unfold L
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨v,_,hv⟩
    obtain ⟨_,b,s⟩ := (accept x v cs h).mp hv
    exact ⟨b,v,s⟩
  · rintro ⟨b,v,hv⟩
    obtain ⟨z,hz,e⟩ := resize v (x.length+1)
    exact ⟨z,hz,(accept x z cs h).mpr ⟨hz,b,sat_transport b hv e⟩⟩

private theorem forced (w : W) (i : ℕ) (v : W) :
    sat (triples i w) v ↔ ∀ j : ℕ, ∀ hj : j < w.length, bit v (i+j) = w[j] := by
  induction w generalizing i with
  | nil => simp [sat, triples]
  | cons b w ih =>
    have front : sat (triples i (b::w)) v ↔ bit v i = b ∧ sat (triples (i+1) w) v := by
      simp [sat, triples]
    rw [front, ih]
    constructor
    · rintro ⟨h,ht⟩ j hj
      cases j with
      | zero => exact h
      | succ j =>
        rw [List.getElem_cons_succ, show i+j.succ = i+1+j by omega]
        exact ht j (by simpa using hj)
    · intro h
      refine ⟨h 0 (by simp), ?_⟩
      intro j hj
      rw [show i+1+j = i+j.succ by omega]
      exact h (j+1) (by simpa using hj)

private theorem bounded_units (w : W) (i n : ℕ) (h : i + w.length ≤ n) :
    bound n (triples i w) := by
  induction w generalizing i with
  | nil => simp [triples, bound]
  | cons b w ih =>
    rw [List.length_cons] at h
    have rest := ih (i+1) (by omega)
    have small : i < n := by omega
    simpa [bound, triples, List.forall_mem_cons, small] using rest

private theorem pin_spec (x w : W) (yes : L x = true) (lim : w.length ≤ x.length+1) :
    L (pin (x,w)) = true ↔ ∃ t : W, (w ++ t).length = x.length + 1 ∧ R (x,w ++ t) = true := by
  classical
  obtain ⟨cs,hcs⟩ : ∃ cs, formula x.length x = some cs := by
    cases e : formula x.length x with
    | some cs => exact ⟨cs,rfl⟩
    | none =>
      unfold L at yes
      rw [decide_eq_true_eq] at yes
      obtain ⟨v,_,hv⟩ := yes
      simp [R,e] at hv
  have old := ((decide_sat x cs hcs).mp yes).1
  have larger : x.length+1 ≤ (pin (x,w)).length+1 := by
    rw [pin_eq, List.length_append]
    omega
  have hp : formula (pin (x,w)).length (pin (x,w)) = some (triples 0 w ++ cs) := by
    rw [pin_eq]
    apply parse_units w 0 x cs hcs
    rw [List.length_append]
    have := enough w 0
    omega
  rw [decide_sat _ _ hp]
  have join (v : W) : sat (triples 0 w ++ cs) v ↔ sat (triples 0 w) v ∧ sat cs v := by
    simp only [sat, List.forall_mem_append]
  constructor
  · rintro ⟨_,v,hv⟩
    obtain ⟨fixes,oks⟩ := (join v).mp hv
    obtain ⟨z,hz,eq⟩ := resize v (x.length+1)
    have prefix_eq : z.take w.length = w := by
      apply List.ext_getElem
      · rw [List.length_take, hz, Nat.min_eq_left lim]
      · intro j _ hj
        have f := (forced w 0 v).mp fixes j hj
        rw [Nat.zero_add, ← eq j (by omega)] at f
        unfold bit at f
        rw [List.getElem?_eq_getElem (by omega)] at f
        rw [List.getElem_take]
        exact f
    have split : w ++ z.drop w.length = z := by
      simpa only [prefix_eq] using List.take_append_drop w.length z
    refine ⟨z.drop w.length, ?_⟩
    rw [split]
    exact ⟨hz, (accept _ _ _ hcs).mpr ⟨hz,old,sat_transport old oks eq⟩⟩
  · rintro ⟨t,_,h⟩
    refine ⟨?_, w ++ t, (join _).mpr ⟨?_, ((accept _ _ _ hcs).mp h).2.2⟩⟩
    · rw [bound, List.forall_mem_append]
      refine ⟨bounded_units w 0 _ (by omega), ?_⟩
      intro c hc
      obtain ⟨a,b,d⟩ := old c hc
      exact ⟨Nat.lt_of_lt_of_le a larger, Nat.lt_of_lt_of_le b larger, Nat.lt_of_lt_of_le d larger⟩
    · apply (forced w 0 _).mpr
      intro j hj
      simp [bit, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]

theorem driver : ∃ f : W × W → W, IsPolyTime f ∧
    ∀ x w : W, L x = true → w.length ≤ x.length + 1 →
      (L (f (x,w)) = true ↔ ∃ t : W,
        (w ++ t).length = x.length + 1 ∧ R (x,w ++ t) = true) :=
  ⟨pin,pin_time,pin_spec⟩

end OpenMaths.SatPrefix

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2.H2 := by
  -- The two pattern matches on the parsed formula have different generated
  -- recursors. They agree on both alternatives, including parse failure.
  unfold OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2.H2
  intro litT clT un li cl fo re la
  have e3 : fo = OpenMaths.SatPrefix.formula := rfl
  have e4 : re = OpenMaths.SatPrefix.R := by
    funext p
    simp only [re, e3, OpenMaths.SatPrefix.R]
    cases h : OpenMaths.SatPrefix.formula p.1.length p.1 <;> rfl
  have e5 : la = OpenMaths.SatPrefix.L := by
    unfold la
    rw [e4]
    rfl
  rw [e5, e4]
  exact OpenMaths.SatPrefix.driver
