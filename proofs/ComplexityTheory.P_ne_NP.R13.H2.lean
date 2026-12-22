import OMAReductions.R_ComplexityTheory_P_ne_NP_R13

-- The empty-input verifier reads the first framing bit and drains the stack.
-- Stack representation and drain induction adapted from @TunaTuskW's
-- ComplexityTheory.P_ne_NP.R17.H4 at lefttosolve2/open-math-agents
-- 0ef96307bebb118f2886696a0620199afdf0c5dc (Apache-2.0).
-- Changes: two control states, new entry transition, raw-word correctness
-- lemma and length bound, no inspection of the witness.

open Computability Turing ComplexityTheory BitstringEncoding Function Polynomial

namespace OpenMaths.EmptyInput

private def program : Bool → TM2.Stmt (fun _ : Bool => Bool) Bool (Option Bool)
  | false =>
    .pop false (fun _ o => o) <|
      .push true (fun v => v == some false) <|
        .goto fun _ => true
  | true =>
    .pop false (fun _ o => o) <|
      .branch (fun v => v.isSome) (.goto fun _ => true) .halt

private def M : FinTM2 :=
  { K := Bool
    k₀ := false
    k₁ := true
    Γ := fun _ => Bool
    Λ := Bool
    main := false
    σ := Option Bool
    initialState := none
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := program }

private def mkStk (input output : List Bool) : ∀ _ : Bool, List Bool
  | false => input
  | true => output

private theorem drain (xs ys : List Bool) (v : Option Bool) :
    (flip bind M.step)^[xs.length + 1]
      (some { l := some true, var := v, stk := mkStk xs ys }) =
      some { l := none, var := none, stk := mkStk [] ys } := by
  induction xs generalizing v with
  | nil =>
    simp [flip, Bind.bind, Option.bind, M, FinTM2.step, TM2.step, program, TM2.stepAux, mkStk]
    congr 1
    congr 1
    funext k
    cases k <;> simp [mkStk, Function.update]
  | cons b bs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h : flip bind M.step
        (some { l := some true, var := v, stk := mkStk (b :: bs) ys }) =
        some { l := some true, var := some b, stk := mkStk bs ys } := by
      simp [flip, Bind.bind, Option.bind, M, FinTM2.step, TM2.step, program, TM2.stepAux, mkStk]
      congr 1
      congr 1
      funext k
      cases k <;> simp [mkStk, Function.update]
    rw [h]
    exact ih (some b)

private noncomputable def run (b : Bool) (xs : List Bool) :
    TM2OutputsInTime M (b :: xs) (some [!b]) ((X + 1).eval (b :: xs).length) := by
  have start : initList M (b :: xs) =
      { l := some false, var := none, stk := mkStk (b :: xs) [] } := by
    simp only [initList, M]
    congr 1
    funext k
    cases k <;> rfl
  have finish : haltList M [!b] =
      { l := none, var := none, stk := mkStk [] [!b] } := by
    simp only [haltList, M]
    congr 1
    funext k
    cases k <;> rfl
  have tick : flip bind M.step
      (some { l := some false, var := none, stk := mkStk (b :: xs) [] }) =
      some { l := some true, var := some b, stk := mkStk xs [!b] } := by
    simp [flip, Bind.bind, Option.bind, M, FinTM2.step, TM2.step, program, TM2.stepAux, mkStk]
    congr 1
    congr 1
    funext k
    cases k <;> cases b <;> simp [mkStk, Function.update]
  have h : (flip bind M.step)^[xs.length + 1 + 1] (some (initList M (b :: xs))) =
      some (haltList M [!b]) := by
    rw [start, finish, Function.iterate_succ_apply, tick]
    exact drain xs [!b] (some b)
  refine ⟨⟨xs.length + 1 + 1,h⟩,?_⟩
  change xs.length + 1 + 1 ≤ _
  simp

theorem fast : IsPolyTime (fun t : List Bool × List Bool => t.1.isEmpty) := by
  refine ⟨{ tm := M, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool,
            time := X + 1, outputsFun := fun t => ?_ }⟩
  rcases t with ⟨x,w⟩
  change TM2OutputsInTime M (List.map id (delimit (bitEncode x) ++ bitEncode w))
    (some (List.map id [x.isEmpty])) ((X + 1).eval (delimit (bitEncode x) ++ bitEncode w).length)
  erw [List.map_id, List.map_id]
  cases x with
  | nil => exact run false (bitEncode w)
  | cons c cs =>
    have h : bitEncode (c :: cs) = true :: c :: false :: bitEncode cs := rfl
    rw [h]
    exact run true (true :: (delimit (c :: false :: bitEncode cs) ++ bitEncode w))

end OpenMaths.EmptyInput

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R13.H2 :=
  OpenMaths.EmptyInput.fast
