namespace OMA.PackedVotes

open ComplexityTheory Polynomial BitstringEncoding PnpFrames OMA.PolyTimeLib OMA.Selector

noncomputable def markers (E : Finset W) : List W :=
  E.toList.map (fun y => true::y) ++ List.replicate (E.card-1) []

lemma markers_length (E : Finset W) :
    (markers E).length = E.card + (E.card-1) := by simp [markers]

lemma marker_size (E : Finset W) (n : ℕ) (rows : ∀ y ∈ E, List.length y = n) :
    (markers E).length ≤ (pack (markers E)).length ∧
    (pack (markers E)).length ≤ (2*E.card)*(3*(n+1)+1) := by
  have valid (a : W) (ha : a ∈ markers E) : a.length ≤ n+1 := by
    rcases List.mem_append.mp ha with front|back
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp front
      simp [rows y (Finset.mem_toList.mp hy)]
    · have eq := (List.mem_replicate.mp back).2
      subst a
      simp
  have h := pack_length (markers E) _ valid
  exact ⟨h.1,h.2.trans (Nat.mul_le_mul_right _ (by rw [markers_length]; omega))⟩

lemma poll_iff (t : Test) (s : List W) (y : W) (room : s.length ≤ (pack s).length) :
    poll t (pack s,y) = true ↔ s.length < 2*(s.filter (fun a => t (a,y))).length := by
  have counts := run_counts t s y [] [] _ room
  have total : (s.filter (fun a => t (a,y))).length +
      (s.filter (fun a => !t (a,y))).length = s.length := by
    clear counts room
    induction s with
    | nil => rfl
    | cons a s ih => cases ha : t (a,y) <;> simp [ha] <;> omega
  unfold poll
  dsimp only
  rw [counts.1,counts.2,decide_eq_true_eq]
  simp only [List.length_nil]
  omega

/-- Strict majority on the tagged fields plus one fewer empty fields
tests membership in the exception set. The empty list has no majority. -/
lemma marked (E : Finset W) (y : W) (rows : ∀ x ∈ E, List.length x = y.length) :
    poll spot (pack (markers E),y) = true ↔ y ∈ E := by
  rw [poll_iff _ _ _ (marker_size _ _ rows).1,markers_length]
  let hits := (E.toList.map (fun x => true::x)).filter (fun a => spot (a,y))
  have dummy (k : ℕ) : (List.replicate k ([] : W)).filter (fun a => spot (a,y)) =
      List.replicate k [] := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ,List.filter_cons_of_pos (by rfl),ih]
  unfold markers
  rw [List.filter_append,dummy,List.length_append,List.length_replicate]
  have someHit : hits ≠ [] ↔ y ∈ E := by
    constructor
    · intro pos
      obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil hits pos
      obtain ⟨front,yes⟩ := List.mem_filter.mp ha
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp front
      have ex := Finset.mem_toList.mp hx
      rw [(OMA.Selector.singleton x y (rows x ex)).mp yes]
      exact ex
    · intro ey nil
      have hit : true::y ∈ hits := List.mem_filter.mpr
        ⟨List.mem_map.mpr ⟨y,Finset.mem_toList.mpr ey,rfl⟩,(OMA.Selector.singleton y y rfl).mpr rfl⟩
      rw [nil] at hit
      exact List.not_mem_nil hit
  change E.card+(E.card-1) < 2*(hits.length+(E.card-1)) ↔ _
  rw [← someHit,← List.length_pos_iff]
  omega

def patched (t : Test) (p : W × W) : Bool :=
  let s := splitField p.1
  let ans := poll t (s.1,p.2)
  if poll spot (s.2,p.2) then !ans else ans

lemma patched_time (t : Test) (ht : IsPolyTime t) : IsPolyTime (patched t) := by
  have read : IsPolyTime (fun p : W × W => splitField p.1) :=
    isPolyTime_comp' isPolyTime_splitField isPolyTime_fst
  have y : IsPolyTime (fun p : W × W => p.2) := isPolyTime_snd
  have val := isPolyTime_comp' (time_poll t ht) (isPolyTime_pair (isPolyTime_comp' isPolyTime_fst read) y)
  have flag := isPolyTime_comp' (time_poll spot spot_time)
    (isPolyTime_pair (isPolyTime_comp' isPolyTime_snd read) y)
  exact isPolyTime_ite flag (isPolyTime_comp' BoundedWitness.isPolyTime_not val) val

abbrev Hard := OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2.H1
abbrev Robust := OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R3.H1
abbrev Weighted := OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1.H1

lemma robust : Hard → Robust := by
  classical
  rintro ⟨L,mem,hard⟩
  refine ⟨L,mem,?_⟩
  intro t ht p q
  by_contra none
  let M : Polynomial ℕ := 6*(X+1)
  let Z := (p+2)^2
  let H := 4*M+q
  let K := M*M*(Z+1)
  let T := 2*(H^2*(X+1))
  let B := 3*(T*(3*Z+1)) + (2*K*(3*(X+1)+1)+1)
  have existsAdvice (n : ℕ) : ∃ a : W, a.length ≤ B.eval n ∧
      ∀ y : W, y.length = n → patched t (a,y) = L y := by
    let m := 6*(n+1)
    let z := (p.eval n+2)^2
    let h := 4*m+q.eval n
    have obtainVotes : ∃ E : Finset W, E.card < m*m*(z+1) ∧
        ∃ s : List W, s.length = 2*(h^2*(n+1)) ∧
          (∀ a ∈ s, List.length a ≤ z) ∧
          ∀ y : W, y.length = n → y ∉ E →
            2*(s.filter (fun a => t (a,y) != L y)).length < s.length := by
      by_contra no
      apply none
      refine ⟨n,?_⟩
      intro _ _ _ E few s len small
      by_contra fail
      exact no ⟨E,few,s,len,small,fun y hy out => Nat.lt_of_not_ge
        (fun bad => fail ⟨y,hy,out,bad⟩)⟩
    obtain ⟨E,few,s,len,small,yes⟩ := obtainVotes
    let D := E.filter (fun y => y.length = n ∧ poll t (pack s,y) ≠ L y)
    have size : D.card ≤ m*m*(z+1) := (Finset.card_filter_le _ _).trans few.le
    have rows (y : W) (hy : y ∈ D) := (Finset.mem_filter.mp hy).2.1
    let a := bitEncode (pack s) ++ false :: pack (markers D)
    refine ⟨a,?_,?_⟩
    · have left := (pack_length s z small).2
      rw [len] at left
      have right := (marker_size D n rows).2.trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 size))
      change List.length (bitEncode (pack s) ++ false :: pack (markers D)) ≤ _
      rw [List.length_append,List.length_cons,bits]
      have form : B.eval n = 3*(2*(h^2*(n+1))*(3*z+1))+(2*(m*m*(z+1))*(3*(n+1)+1)+1) := by
        simp only [B,T,H,K,Z,M,eval_add,eval_mul,eval_X,eval_ofNat,eval_pow,eval_one,h,m,z]
      rw [form]
      omega
    · intro y hy
      have hit := marked D y (fun x hx => (rows x hx).trans hy.symm)
      have flag : poll spot (pack (markers D),y) = true ↔ poll t (pack s,y) ≠ L y := by
        rw [hit]
        constructor
        · intro hD
          exact (Finset.mem_filter.mp hD).2.2
        · intro bad
          refine Finset.mem_filter.mpr ⟨?_,hy,bad⟩
          by_contra outside
          exact bad (correct t s y (L y) (pack_length s _ small).1 (yes y hy outside))
      have split : splitField a = (pack s,pack (markers D)) := split_encoded _ _
      simp only [patched,split,flag]
      cases val : poll t (pack s,y) <;> cases bit : L y <;> decide
  choose a bound exactAt using existsAdvice
  exact hard ⟨patched t,a,B,patched_time t ht,bound,fun y => by rw [exactAt _ y rfl]⟩

end OMA.PackedVotes
