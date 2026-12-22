namespace OpenMaths.PrefixIteration

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib

private abbrev Word := List Bool
private abbrev State := Word × Word

private def extend (D : Word → Bool) (pin : State → Word) (x w : Word) : Word :=
  w ++ [!(D (pin (x, w ++ [false])))]

private def advance (D : Word → Bool) (pin : State → Word) (s : State) : State :=
  (s.1, extend D pin s.1 s.2)

private theorem time_advance (D : Word → Bool) (pin : State → Word)
    (hD : IsPolyTime D) (hp : IsPolyTime pin) : IsPolyTime (advance D pin) := by
  have x : IsPolyTime (fun s : State => s.1) := isPolyTime_fst
  have w : IsPolyTime (fun s : State => s.2) := isPolyTime_snd
  have trial := isPolyTime_comp' PnpBitLists.isPolyTime_append
    (isPolyTime_pair w (isPolyTime_const [false]))
  have answer := isPolyTime_comp' hD (isPolyTime_comp' hp (isPolyTime_pair x trial))
  have choose : IsPolyTime (fun s : State => [!(D (pin (s.1, s.2 ++ [false])))]) := by
    have h := isPolyTime_ite answer (isPolyTime_const [false]) (isPolyTime_const [true])
    have eq : (fun b : Bool => if b then [false] else [true]) = (fun b => [!b]) := by
      funext b
      cases b <;> rfl
    change IsPolyTime (fun s : State =>
      (fun b : Bool => [!b]) (D (pin (s.1, s.2 ++ [false]))))
    rw [← eq]
    exact h
  exact isPolyTime_pair x
    (isPolyTime_comp' PnpBitLists.isPolyTime_append (isPolyTime_pair w choose))

private theorem growth (D : Word → Bool) (pin : State → Word) (s : State) :
    (bitEncode (advance D pin s)).length ≤ (bitEncode s).length + 3 := by
  have size (ys : Word) : (bitEncode ys).length = 3 * ys.length := by
    induction ys with
    | nil => rfl
    | cons b ys ih =>
      change (true :: b :: false :: bitEncode ys).length = 3 * (b :: ys).length
      simp only [List.length_cons, ih]
      omega
  rcases s with ⟨x, w⟩
  change (delimit (bitEncode x) ++ bitEncode (extend D pin x w)).length ≤
    (delimit (bitEncode x) ++ bitEncode w).length + 3
  rw [List.length_append, List.length_append, size (extend D pin x w), size w]
  simp only [extend, List.length_append, List.length_cons, List.length_nil]
  omega

private theorem run (D : Word → Bool) (pin : State → Word) (x : Word) (n : ℕ) :
    (advance D pin)^[n] (x, []) = (x, (extend D pin x)^[n] []) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (extend D pin x), ih]
    rfl

theorem driver (D : Word → Bool) (pin : State → Word)
    (hD : IsPolyTime D) (hp : IsPolyTime pin) :
    IsPolyTime (fun x : Word => (extend D pin x)^[x.length + 1] []) := by
  have start : IsPolyTime (fun x : Word => (x, ([] : Word))) :=
    isPolyTime_pair isPolyTime_id (isPolyTime_const [])
  have clock : IsPolyTime (fun x : Word => x ++ [false]) :=
    isPolyTime_comp' PnpBitLists.isPolyTime_append
      (isPolyTime_pair isPolyTime_id (isPolyTime_const [false]))
  have loop := isPolyTime_iterate (advance D pin) (time_advance D pin hD hp) 3 (growth D pin)
  have output : IsPolyTime (fun x : Word =>
      ((advance D pin)^[(x ++ [false]).length] (x, [])).2) :=
    isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' loop (isPolyTime_pair start clock))
  simpa only [run, List.length_append, List.length_cons, List.length_nil] using output

end OpenMaths.PrefixIteration

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2.H3 :=
  OpenMaths.PrefixIteration.driver
