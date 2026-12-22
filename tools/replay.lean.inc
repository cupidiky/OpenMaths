namespace OpenMaths.Replay

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib
open WitnessMachinePrimitives CounterMachine BoundedWitness

-- COMMON

private def readBit (w : W) := w.headD false

private theorem read_time : IsPolyTime readBit := by
  have val := isPolyTime_comp' AddressMachine.isPolyTime_index first_time
  have positive := isPolyTime_comp' isPolyTime_natLt
    (isPolyTime_pair (isPolyTime_const (0 : ℕ)) val)
  have e : readBit = (fun w : W => decide (0 < StreamingAddresses.index (w.take 1))) := by
    funext w
    cases w with
    | nil => rfl
    | cons b bs => cases b <;> rfl
  rw [e]
  exact positive

-- A tape stores the fixed unary limit, unread bits, and current state.
private def tick (step : W × Bool → W) (a : Tape) : Tape :=
  let next := step (a.2.2, readBit a.2.1)
  (a.1, a.2.1.tail, if decide (a.1.length < next.length) then [] else next)

private theorem tick_time (step : W × Bool → W) (hs : IsPolyTime step) :
    IsPolyTime (tick step) := by
  have limit : IsPolyTime (fun a : Tape => a.1) := isPolyTime_fst
  have bits : IsPolyTime (fun a : Tape => a.2.1) := isPolyTime_comp' isPolyTime_fst isPolyTime_snd
  have st : IsPolyTime (fun a : Tape => a.2.2) := isPolyTime_comp' isPolyTime_snd isPolyTime_snd
  have next := isPolyTime_comp' hs (isPolyTime_pair st (isPolyTime_comp' read_time bits))
  have long := isPolyTime_comp' isPolyTime_natLt
    (isPolyTime_pair (isPolyTime_comp' time_length limit) (isPolyTime_comp' time_length next))
  have safe := isPolyTime_ite long (isPolyTime_const ([] : W)) next
  have result := isPolyTime_pair limit (isPolyTime_pair (isPolyTime_comp' isPolyTime_tail bits) safe)
  exact result

private def capacity (a : Tape) := a.1.length

private theorem cap_bound (a : Tape) : capacity a ≤ (bitEncode a).length := by
  rcases a with ⟨limit,bits,st⟩
  rw [sizeTape]
  change limit.length ≤ _
  omega

private theorem cost (step : W × Bool → W) (a : Tape) :
    (bitEncode (tick step a)).length ≤ (bitEncode a).length + (9 * capacity a + 24) := by
  rcases a with ⟨limit,bits,st⟩
  have bound (next : W) :
      (if decide (limit.length < next.length) then ([] : W) else next).length ≤ limit.length := by
    split
    · exact Nat.zero_le _
    · rename_i h
      simp at h
      exact h
  simp only [tick, sizeTape, capacity, List.length_tail]
  have := bound (step (st, readBit bits))
  omega

private def run (step : W × Bool → W) (b : Polynomial ℕ) (p : W × W) : W :=
  let limit := List.replicate (b.eval p.2.length) false
  ((tick step)^[p.2.length] (limit, p.2, p.1)).2.2

private theorem time_run (step : W × Bool → W) (b : Polynomial ℕ) (hs : IsPolyTime step) :
    IsPolyTime (run step b) := by
  have loop := isPolyTime_linearGrowth (tick step) (tick_time step hs) capacity cap_bound
    (fun a => Nat.le_succ _) (cost step)
  have bits : IsPolyTime (Prod.snd : W × W → W) := isPolyTime_snd
  have st : IsPolyTime (Prod.fst : W × W → W) := isPolyTime_fst
  have limit := isPolyTime_comp' (isPolyTime_unaryPoly b) bits
  have setup := isPolyTime_pair limit (isPolyTime_pair bits st)
  have final := isPolyTime_comp' loop (isPolyTime_pair setup bits)
  have project : IsPolyTime (fun a : Tape => a.2.2) := isPolyTime_comp' isPolyTime_snd isPolyTime_snd
  have h := isPolyTime_comp' project final
  exact h

private theorem agrees (step : W × Bool → W) (limit bits st : W)
    (ok : ∀ pre rest : W, pre ++ rest = bits →
      (pre.foldl (fun v c => step (v,c)) st).length ≤ limit.length) :
    ((tick step)^[bits.length] (limit,bits,st)).2.2 =
      bits.foldl (fun v c => step (v,c)) st := by
  induction bits generalizing st with
  | nil => rfl
  | cons c cs ih =>
    have small : (step (st,c)).length ≤ limit.length := ok [c] cs rfl
    have first : tick step (limit,c :: cs,st) = (limit,cs,step (st,c)) := by
      simp [tick, readBit, Nat.not_lt.mpr small]
    rw [List.length_cons, Function.iterate_succ_apply, first, List.foldl_cons]
    apply ih
    intro pre rest split
    exact ok (c :: pre) rest (by rw [List.cons_append, split])

theorem solve : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2.H3 := by
  intro step out b hs ho
  refine ⟨_, isPolyTime_comp' ho (time_run step b hs), ?_⟩
  intro st bits ok
  apply congrArg out
  apply agrees step (List.replicate (b.eval bits.length) false) bits st
  simpa only [List.length_replicate] using ok

end OpenMaths.Replay

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2.H3 :=
  OpenMaths.Replay.solve
