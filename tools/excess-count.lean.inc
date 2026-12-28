namespace OMA.Excess

open Finset OMA.Slice

/-- An integer form of the first two terms in the binomial expansion. -/
lemma growth (x s : ℕ) : x^s * (x+(s+1)) ≤ (x+1)^(s+1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ x, pow_succ (x+1) (s+1)]
    refine le_trans ?_ (Nat.mul_le_mul_right (x+1) ih)
    rw [Nat.mul_assoc,Nat.mul_assoc (x^s)]
    exact Nat.mul_le_mul_left _ (by nlinarith)

/-- A block of 2(m+1) pairs pays for one extra agreement. -/
lemma block (m : ℕ) (hm : 1 ≤ m) :
    (m+1)^(2*(m+1)+1) * (m-1)^(2*(m+1)-1) ≤ m^(2*(2*(m+1))) := by
  let x := (m+1)*(m-1)
  let s := 2*m+1
  have one := Nat.sub_add_cancel hm
  have scale : x+1 = m^2 := by
    unfold x
    nlinarith [congrArg (fun i => m*i) one]
  have top : x+(s+1) = (m+1)^2 := by
    unfold s
    nlinarith [scale]
  have h := growth x s
  rw [top,scale,← pow_mul] at h
  rw [show 2*(m+1)-1 = s by unfold s; omega,
    show 2*(m+1)+1 = s+2 by unfold s; omega,
    show 2*(m+1) = s+1 by unfold s; omega, pow_add]
  unfold x at h
  rw [mul_pow] at h
  rwa [Nat.mul_right_comm]

lemma weight (m r c d : ℕ) (hm : 1 ≤ m) (size : c+d = 2*r)
    (cap : 2*(m+1)*(c-r) ≤ r) :
    (m+1)^c * (m-1)^d ≤ m^(2*r) := by
  have base : (m+1)*(m-1) ≤ m^2 := by
    have one := Nat.sub_add_cancel hm
    nlinarith [congrArg (fun i => m*i) one]
  by_cases low : c ≤ r
  · calc
      _ = (m+1)^c * ((m-1)^(r-c) * (m-1)^r) := by rw [← pow_add,show r-c+r=d by omega]
      _ ≤ (m+1)^c * ((m+1)^(r-c) * (m-1)^r) := by
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
      _ = ((m+1)*(m-1))^r := by rw [← Nat.mul_assoc,← pow_add,Nat.add_sub_of_le low,mul_pow]
      _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left base _
  let b := 2*(m+1)
  let e := c-r
  let k := r-b*e
  have cover : b*e + k = r := Nat.add_sub_of_le cap
  have left : (b+1)*e+k = c := by rw [Nat.add_mul,one_mul]; unfold e at *; omega
  have right : (b-1)*e+k = d := by
    have h : (b-1)*e+e = b*e := by
      rw [← Nat.succ_mul,show (b-1).succ = b by unfold b; omega]
    omega
  have big : (m+1)^(b+1) * (m-1)^(b-1) ≤ m^(2*b) := block m hm
  calc
    _ = ((m+1)^(b+1) * (m-1)^(b-1))^e * ((m+1)*(m-1))^k := by
      rw [← left,← right,pow_add,pow_add,mul_pow,mul_pow,pow_mul,pow_mul]
      ring
    _ ≤ (m^(2*b))^e * (m^2)^k :=
      Nat.mul_le_mul (Nat.pow_le_pow_left big _) (Nat.pow_le_pow_left base _)
    _ = _ := by rw [← pow_mul,← pow_mul,← pow_add, Nat.mul_assoc,← Nat.mul_add,cover]

abbrev Test := List Bool × List Bool → Bool

lemma accuracy (m r : ℕ) (hm : 1 ≤ m) (B : Finset (List Bool)) (size : B.card = 2*r)
    (L : DecisionProblem) (t : Test) (a : List Bool)
    (cap : 2*(m+1)*((B.filter (fun y => t (a,y) = L y)).card-r) ≤ r) :
    (∏ y ∈ B, if t (a,y) = L y then m+1 else m-1) ≤ m^B.card := by
  let good := fun y => t (a,y) = L y
  let w := fun y => if good y then m+1 else m-1
  let C := B.filter good
  let D := B.filter (fun y => ¬good y)
  have first : (∏ y ∈ C, w y) = (m+1)^C.card := by
    rw [← prod_const]
    exact prod_congr rfl (fun y hy => if_pos (mem_filter.mp hy).2)
  have second : (∏ y ∈ D, w y) = (m-1)^D.card := by
    rw [← prod_const]
    exact prod_congr rfl (fun y hy => if_neg (mem_filter.mp hy).2)
  change (∏ y ∈ B, w y) ≤ m^B.card
  rw [← prod_filter_mul_prod_filter_not B good w,first,second,size]
  exact weight m r C.card D.card hm ((card_filter_add_card_filter_not good).trans size) cap

lemma failed_table (L : DecisionProblem) (t : Test) (p : Polynomial ℕ)
    (n : ℕ) (failed : ¬ Fits t p n L) (B : Finset (List Bool))
    (rows : ∀ y ∈ B, List.length y = n) :
    let m := 6*(n+1)
    let z := (p.eval n+2)^2
    let r := m*m*(z+1)/2
    B.card = m*m*(z+1) →
    ∃ a : List Bool, a.length ≤ z ∧ r < 2*(m+1)*((B.filter (fun y => t (a,y) = L y)).card-r) := by
  intro m z r size
  have even : B.card = 2*r := by
    have factor : m*m*(z+1) = 2*(3*(n+1)*m*(z+1)) := by unfold m; ring
    unfold r
    omega
  have pos : 1 ≤ m := by unfold m; omega
  by_contra no
  obtain ⟨U,mem,small⟩ := pool z
  have bound : score t m U B L ≤ U.card*m^B.card := by
    have each (a : List Bool) (ha : a ∈ U) := accuracy m r pos B even L t a
      (Nat.le_of_not_lt (fun h => no ⟨a,(mem a).mp ha,h⟩))
    exact (sum_le_sum each).trans_eq (by rw [sum_const,smul_eq_mul])
  apply failed
  refine ⟨U,B,mem,small,rows,size,le_trans (Nat.mul_le_mul_left _ bound) ?_⟩
  unfold score
  rw [sum_comm]
  apply le_of_eq
  symm
  calc
    _ = ∑ _a ∈ U, (2*m)^B.card := by
      apply sum_congr rfl
      exact fun a _ => column_mean m pos B (fun y => t (a,y))
    _ = _ := by rw [sum_const,smul_eq_mul,card_powerset,mul_pow,Nat.mul_left_comm U.card]

/-- If the residual premise is false, then each NP language has one test
which forces a quantitative advantage on every table, at every length. -/
lemma uniform_barrier (no : ¬ OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1)
    (L : DecisionProblem) (mem : L ∈ NP) :
    ∃ t : Test, IsPolyTime t ∧ ∃ p : Polynomial ℕ, ∀ n : ℕ,
      let m := 6*(n+1)
      let z := (p.eval n+2)^2
      let r := m*m*(z+1)/2
      ∀ B : Finset (List Bool), (∀ y ∈ B, List.length y = n) → B.card = m*m*(z+1) →
      ∃ a : List Bool, a.length ≤ z ∧ r < 2*(m+1)*((B.filter (fun y => t (a,y) = L y)).card-r) := by
  classical
  by_contra fail
  apply no
  refine ⟨L,mem,?_⟩
  intro request fast _
  by_contra never
  apply fail
  refine ⟨request.1,fast,request.2,?_⟩
  intro n m z r B rows
  exact failed_table L request.1 request.2 n (fun h => never ⟨n,h⟩) B rows

end OMA.Excess
