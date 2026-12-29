namespace OMA.Distinct

open ComplexityTheory Finset

abbrev W := List Bool
abbrev Test := W × W → Bool

/-- A distribution on columns giving low error at every row excludes
the first outcome of the finite vote alternative on those rows. -/
lemma incompatible (t : Test) (L : DecisionProblem) (Y U : Finset W) (h z : ℕ)
    (nonempty : U.Nonempty) (lengths : ∀ a ∈ U, List.length a ≤ z)
    (pay : W → ℕ) (pos : ∀ a ∈ U, 0 < pay a)
    (row : ∀ y ∈ Y, 2*h*(∑ a ∈ U, if t (a,y) = L y then 0 else pay a) ≤
      (h-1)*(∑ a ∈ U, pay a))
    (w : W → ℕ) (hard : ∀ a : W, a.length ≤ z →
      (h-1)*(∑ y ∈ Y, w y) < 2*h*(∑ y ∈ Y, if t (a,y) = L y then 0 else w y)) :
    False := by
  let D := fun a y => if t (a,y) = L y then 0 else pay a*w y
  have high : (∑ a ∈ U, (h-1)*(∑ y ∈ Y, w y)*pay a) <
      ∑ a ∈ U, 2*h*(∑ y ∈ Y, D a y) := by
    apply sum_lt_sum_of_nonempty nonempty
    intro a ha
    refine lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right (hard a (lengths a ha)) (pos a ha)) ?_
    rw [Nat.mul_assoc, sum_mul]
    apply congrArg (fun v => 2*h*v)
    apply sum_congr rfl
    intro y _
    by_cases eq : t (a,y) = L y <;> simp [D,eq,Nat.mul_comm]
  rw [← mul_sum,← mul_sum,sum_comm] at high
  have low : 2*h*(∑ y ∈ Y, ∑ a ∈ U, D a y) ≤
      (h-1)*(∑ y ∈ Y, w y)*(∑ a ∈ U, pay a) := by
    rw [Nat.mul_right_comm (h-1),mul_sum,mul_sum]
    apply sum_le_sum
    intro y hy
    refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right (w y) (row y hy))
    rw [Nat.mul_assoc (2*h) _ (w y), sum_mul]
    apply congrArg (fun v => 2*h*v)
    apply sum_congr rfl
    intro a _
    by_cases eq : t (a,y) = L y <;> simp [D,eq]
  exact (Nat.not_lt_of_le low) high

/-- An expensive next row leaves small weighted error on that row. -/
lemma costly (t : Test) (L : DecisionProblem) (U : Finset W) (y : W)
    (m h : ℕ) (hm : 1 ≤ m) (hh : 2 ≤ h) (v : W → ℕ)
    (bad : (h*m+1)*(∑ a ∈ U, v a) <
      h*(∑ a ∈ U, (if t (a,y) = L y then m+1 else m-1) * v a)) :
    2*h*(∑ a ∈ U, if t (a,y) = L y then 0 else v a) ≤
      (h-1)*(∑ a ∈ U, v a) := by
  have splitCost : (∑ a ∈ U, (if t (a,y) = L y then m+1 else m-1) * v a) +
      2*(∑ a ∈ U, if t (a,y) = L y then 0 else v a) = (m+1)*(∑ a ∈ U, v a) := by
    rw [mul_sum,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro a _
    by_cases eq : t (a,y) = L y
    · simp [eq]
    · simp only [if_neg eq,← Nat.add_mul,show m-1+2=m+1 by omega]
  have scale := congrArg (fun n => h*n) splitCost
  have one : h-1+1 = h := by omega
  nlinarith only [scale,bad,congrArg (fun n => n*(∑ a ∈ U, v a)) one]

lemma alternative (t : Test) (L : DecisionProblem) (n z h : ℕ) (hh : 2 ≤ h) :
    let m := 6*(n+1)
    (∃ U B : Finset W,
      (∀ a, a ∈ U ↔ a.length ≤ z) ∧ U.card < 2^(z+1) ∧
      (∀ y ∈ B, y.length = n) ∧ B.card = m*m*(z+1) ∧
      h^B.card * (∑ a ∈ U, ∏ y ∈ B, if t (a,y) = L y then m+1 else m-1) ≤
        U.card * (h*m+1)^B.card) ∨
    (∃ E : Finset W, E.card < m*m*(z+1) ∧
      ∃ s : List W, s.length = 2*(h^2*(n+1)) ∧
        (∀ a ∈ s, List.length a ≤ z) ∧
        ∀ y : W, y.length = n → y ∉ E →
          2*(s.filter (fun a => t (a,y) != L y)).length < s.length) := by
  intro m
  apply or_iff_not_imp_right.mpr
  intro noVotes
  obtain ⟨U,mem,small⟩ := pool z
  obtain ⟨Y,rows,count⟩ := words n
  let K := m*m*(z+1)
  let f := fun a y => if t (a,y) = L y then m+1 else m-1
  let score := fun B : Finset W => ∑ a ∈ U, ∏ y ∈ B, f a y
  have pick (B : Finset W) (short : B.card < K) :
      ∃ y ∈ Y \ B, h * score (insert y B) ≤ (h*m+1)*score B := by
    by_contra stall
    let v := fun a => ∏ y ∈ B, f a y
    have pos (a : W) (_ha : a ∈ U) : 0 < v a := by
      apply Finset.prod_pos
      intro y _
      unfold f m
      split <;> omega
    have row (y : W) (hy : y ∈ Y \ B) :
        2*h*(∑ a ∈ U, if t (a,y) = L y then 0 else v a) ≤
          (h-1)*(∑ a ∈ U, v a) := by
      apply costly t L U y m h (by unfold m; omega) hh v
      have expensive := Nat.lt_of_not_ge (fun low => stall ⟨y,hy,low⟩)
      simpa only [score,prod_insert (mem_sdiff.mp hy).2] using expensive
    obtain hard | ⟨s,len,valid,correct⟩ :=
      OMA.VoteAlternative.finite_alternative t L (Y \ B) n h z hh
        ((card_le_card sdiff_subset).trans count.le)
    · obtain ⟨w,_,hard⟩ := hard
      exact incompatible t L _ U h z ⟨[],(mem []).mpr (Nat.zero_le z)⟩
        (fun a ha => (mem a).mp ha) v pos row w hard
    · exact noVotes ⟨B,short,s,len,valid,fun y lenY out =>
        correct y (mem_sdiff.mpr ⟨(rows y).mpr lenY,out⟩)⟩
  have build (i : ℕ) (bound : i ≤ K) :
      ∃ B ⊆ Y, B.card = i ∧ h^i*score B ≤ U.card*(h*m+1)^i := by
    induction i with
    | zero => exact ⟨∅,empty_subset _,rfl,by simp [score]⟩
    | succ i ih =>
      obtain ⟨B,sub,num,low⟩ := ih (by omega)
      obtain ⟨y,hy,next⟩ := pick B (by omega)
      obtain ⟨inside,fresh⟩ := mem_sdiff.mp hy
      refine ⟨insert y B,insert_subset_iff.mpr ⟨inside,sub⟩,by rw [card_insert_of_notMem fresh,num],?_⟩
      rw [pow_succ,pow_succ,Nat.mul_assoc]
      refine le_trans (Nat.mul_le_mul_left _ next) ?_
      rw [Nat.mul_left_comm,← Nat.mul_assoc U.card,Nat.mul_comm _ (h*m+1)]
      exact Nat.mul_le_mul_left _ low
  obtain ⟨B,sub,num,low⟩ := build K le_rfl
  refine ⟨U,B,mem,small,fun y hy => (rows y).mp (sub hy),num,?_⟩
  rw [num]
  exact low

end OMA.Distinct
