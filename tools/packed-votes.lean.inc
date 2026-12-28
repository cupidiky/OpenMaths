namespace OMA.PackedVotes

open ComplexityTheory BitstringEncoding PnpFrames WitnessMachinePrimitives OMA.PolyTimeLib

abbrev W := List Bool
abbrev Test := W × W → Bool
abbrev Tape := W × W × W × W

def pack : List W → W
  | [] => []
  | a::s => bitEncode a ++ false :: pack s

def step (t : Test) (v : Tape) : Tape :=
  let field := splitField v.1
  let y := v.2.1
  let u := v.2.2.1
  let d := v.2.2.2
  if decide (v.1.length < 1) then v
  else if t (field.1,y) then (field.2,y,false :: u,d) else (field.2,y,u,false :: d)

def poll (t : Test) (p : W × W) : Bool :=
  let v := (step t)^[p.1.length] (p.1,p.2,[],[])
  decide (v.2.2.2.length < v.2.2.1.length)

lemma bits (a : W) : (bitEncode a).length = 3*a.length := by
  induction a with
  | nil => rfl
  | cons b s ih =>
    change (true :: b :: false :: bitEncode s).length = 3 * (b :: s).length
    simp only [List.length_cons,ih]
    omega

lemma tape_bits (r y u d : W) :
    (bitEncode (r,y,u,d)).length = 6*r.length+6*y.length+6*u.length+3*d.length+3 := by
  change (delimit (bitEncode r) ++ (delimit (bitEncode y) ++
    (delimit (bitEncode u) ++ bitEncode d))).length = _
  simp only [List.length_append,length_delimit,bits]
  omega

lemma growth (t : Test) (v : Tape) :
    (bitEncode (step t v)).length ≤ (bitEncode v).length + 6 := by
  obtain ⟨r,y,u,d⟩ := v
  have suf : (splitField r).2.length ≤ r.length := by
    fun_induction splitField r <;> simp_all <;> omega
  simp only [step]
  split
  · omega
  · split <;> simp only [tape_bits,List.length_cons] <;> omega

lemma time_step (t : Test) (ht : IsPolyTime t) : IsPolyTime (step t) := by
  have r : IsPolyTime (fun v : Tape => v.1) := isPolyTime_fst
  have y : IsPolyTime (fun v : Tape => v.2.1) := isPolyTime_comp' isPolyTime_fst isPolyTime_snd
  have tally : IsPolyTime (fun v : Tape => v.2.2) := isPolyTime_comp' isPolyTime_snd isPolyTime_snd
  have u := isPolyTime_comp' isPolyTime_fst tally
  have d := isPolyTime_comp' isPolyTime_snd tally
  have field := isPolyTime_comp' isPolyTime_splitField r
  have rest := isPolyTime_comp' isPolyTime_snd field
  have test := isPolyTime_comp' ht (isPolyTime_pair (isPolyTime_comp' isPolyTime_fst field) y)
  have doneTest := isPolyTime_comp' isPolyTime_natLt (isPolyTime_pair
    (isPolyTime_comp' BoundedWitness.time_length r) (isPolyTime_const (1 : ℕ)))
  have up := isPolyTime_comp' isPolyTime_cons (isPolyTime_pair (isPolyTime_const false) u)
  have down := isPolyTime_comp' isPolyTime_cons (isPolyTime_pair (isPolyTime_const false) d)
  exact isPolyTime_ite doneTest isPolyTime_id (isPolyTime_ite test
    (isPolyTime_pair rest (isPolyTime_pair y (isPolyTime_pair up d)))
    (isPolyTime_pair rest (isPolyTime_pair y (isPolyTime_pair u down))))

lemma time_poll (t : Test) (ht : IsPolyTime t) : IsPolyTime (poll t) := by
  have start : IsPolyTime (fun p : W × W => ((p.1,p.2,([] : W),([] : W)),p.1)) :=
    isPolyTime_pair (isPolyTime_pair isPolyTime_fst (isPolyTime_pair isPolyTime_snd
      (isPolyTime_const (([] : W),([] : W))))) isPolyTime_fst
  have run := isPolyTime_comp' (isPolyTime_iterate _ (time_step t ht) 6 (growth t)) start
  have tally := isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd run)
  have cmp := isPolyTime_comp' isPolyTime_natLt (isPolyTime_pair
    (isPolyTime_comp' BoundedWitness.time_length (isPolyTime_comp' isPolyTime_snd tally))
    (isPolyTime_comp' BoundedWitness.time_length (isPolyTime_comp' isPolyTime_fst tally)))
  exact cmp

lemma run_counts (t : Test) (s : List W) (y u d : W) (k : ℕ) (enough : s.length ≤ k) :
    let v := (step t)^[k] (pack s,y,u,d)
    v.2.2.1.length = u.length + (s.filter (fun a => t (a,y))).length ∧
    v.2.2.2.length = d.length + (s.filter (fun a => !t (a,y))).length := by
  induction s generalizing u d k with
  | nil =>
    have eq : step t ([],y,u,d) = ([],y,u,d) := rfl
    simp only [pack,Function.iterate_fixed eq,List.filter_nil,List.length_nil,Nat.add_zero,and_self]
  | cons a s ih =>
    cases k with
    | zero => simp at enough
    | succ k =>
      have more : s.length ≤ k := Nat.le_of_succ_le_succ enough
      have nonempty : ¬ (pack (a::s)).length < 1 := by simp [pack]
      have one : step t (pack (a::s),y,u,d) =
          if t (a,y) then (pack s,y,false::u,d) else (pack s,y,u,false::d) := by
        simp [step,nonempty,show splitField (pack (a::s)) = (a,pack s) from split_encoded _ _]
      dsimp only
      rw [Function.iterate_succ_apply,one]
      cases ha : t (a,y) with
      | false =>
        have h := ih u (false::d) k more
        simp only [List.length_cons] at h
        simp [ha,h.1,h.2] <;> omega
      | true =>
        have h := ih (false::u) d k more
        simp only [List.length_cons] at h
        simp [ha,h.1,h.2] <;> omega

lemma pack_length (s : List W) (z : ℕ) (size : ∀ a ∈ s, List.length a ≤ z) :
    s.length ≤ (pack s).length ∧ (pack s).length ≤ s.length*(3*z+1) := by
  induction s with
  | nil => simp [pack]
  | cons a s ih =>
    have h := ih (fun v hv => size v (List.mem_cons_of_mem _ hv))
    have ha := size a List.mem_cons_self
    simp only [pack,List.length_append,List.length_cons,bits]
    rw [Nat.succ_mul s.length]
    omega

lemma correct (t : Test) (s : List W) (y : W) (b : Bool) (room : s.length ≤ (pack s).length)
    (few : 2*(s.filter (fun a => t (a,y) != b)).length < s.length) :
    poll t (pack s,y) = b := by
  have counts := run_counts t s y [] [] _ room
  have total : (s.filter (fun a => t (a,y))).length +
      (s.filter (fun a => !t (a,y))).length = s.length := by
    clear counts few room
    induction s with
    | nil => rfl
    | cons a s ih =>
      cases ha : t (a,y) <;> simp [ha] <;> omega
  unfold poll
  dsimp only
  rw [counts.1,counts.2]
  cases b <;> simp at few ⊢ <;> omega

end OMA.PackedVotes

namespace OMA.PackedVotes

open ComplexityTheory Polynomial

abbrev Hard := OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2.H1
abbrev NoVote := OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R2.H1
abbrev Weighted := OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1.H1

/-- One polynomial-size advice word can represent an entire list of votes. -/
lemma hard_to_vote : Hard → NoVote := by
  classical
  rintro ⟨L,mem,hard⟩
  refine ⟨L,mem,?_⟩
  intro t ht p
  by_contra none
  have each (n : ℕ) : ∃ s : List W, s.length = 2*((3*(n+1))^2*(n+1)) ∧
      (∀ a ∈ s, List.length a ≤ (p.eval n+2)^2) ∧
      ∀ y : W, y.length = n → 2*(s.filter (fun a => t (a,y) != L y)).length < s.length := by
    by_contra no
    apply none
    refine ⟨n,?_⟩
    intro s len small
    by_contra ok
    exact no ⟨s,len,small,fun y hy => Nat.lt_of_not_ge (fun h => ok ⟨y,hy,h⟩)⟩
  choose s len small votes using each
  let q : Polynomial ℕ := 2*((3*(X+1))^2*(X+1))*(3*(p+2)^2+1)
  apply hard
  refine ⟨poll t,fun n => pack (s n),q,time_poll t ht,?_,?_⟩
  · intro n
    have h := (pack_length (s n) _ (small n)).2
    rw [len] at h
    simpa only [q,eval_mul,eval_ofNat,eval_X,eval_add,eval_one,eval_pow] using h
  · intro y
    rw [correct t (s y.length) y (L y) (pack_length _ _ (small y.length)).1 (votes _ y rfl)]

lemma weighted_to_hard : Weighted → Hard := by
  rintro ⟨L,mem,hard⟩
  refine ⟨L,mem,?_⟩
  rintro ⟨t,a,p,time,small,exactly⟩
  obtain ⟨n,B,rows,w,_,gap⟩ := hard t time p
  have len : (a n).length ≤ (p.eval n+2)^2 := (small n).trans (by nlinarith)
  have zero : (∑ y ∈ B, if t (a n,y) = L y then 0 else w y) = 0 := by
    apply Finset.sum_eq_zero
    intro y hy
    have eq := exactly y
    rw [rows y hy] at eq
    have yes : t (a n,y) = L y := by
      cases ht : t (a n,y) <;> cases hl : L y <;> simp_all
    exact if_pos yes
  have bad := gap (a n) len
  rw [zero,Nat.mul_zero] at bad
  exact Nat.not_lt_zero _ bad

lemma equivalent :
    (Hard ↔ NoVote) ∧ (Hard ↔ Weighted) := by
  have h := OMA.VoteAlternative.finite_alternative
  have pass := fun hv => OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R2.main hv h
  exact ⟨⟨hard_to_vote,fun hv => weighted_to_hard (pass hv)⟩,
    ⟨fun hh => pass (hard_to_vote hh),weighted_to_hard⟩⟩

end OMA.PackedVotes
