import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-
# A lower bound for the column score at the error threshold
-/

set_option maxHeartbeats 1800000 in
theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro b u c e hb
  let m := 2 * b
  let r := b - 1
  let x := m * m
  let v := (m+1) * (m-1)
  have hm : 0 < m := by unfold m; omega
  have rb : r + 1 = b := by unfold r; omega
  have two : 2 * r + 2 = m := by unfold m; omega
  have vx : v + 1 = x := by
    unfold v x
    have sub : m-1+1 = m := by omega
    nlinarith only [congrArg (fun t : ℕ => m*t) sub,sub]
  have below : v ≤ x := by omega
  -- Integral Bernoulli inequality for the factor (1 - 1/x).
  have lower (i : ℕ) : x ^ (i+1) ≤ x * v^i + i * x^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := Nat.mul_le_mul_left v ih
      have h' := Nat.mul_le_mul_right (i*x^i) below
      rw [pow_succ x (i+1)]
      rw [pow_succ x i,pow_succ v i]
      rw [pow_succ] at h
      nlinarith only [h,h',congrArg (fun t : ℕ => t * (x^i*x)) vx]
  have small : (m+1)*r ≤ x := by
    unfold x
    nlinarith only [two]
  have first : m * x ^ r ≤ (m+1) * v ^ r := by
    have xpos : 0 < x := Nat.mul_pos hm hm
    apply Nat.le_of_mul_le_mul_left _ xpos
    have h := Nat.mul_le_mul_left (m+1) (lower r)
    rw [pow_succ] at h
    nlinarith only [h,Nat.mul_le_mul_right (x^r) small]
  let block := (m+1)^(b+1) * (m-1)^r
  have one : (m+1) * m^m ≤ m * block := by
    have left : m^m = m * m * x^r := by
      calc
        _ = m ^ (2*r+2) := congrArg (fun j => m ^ j) two.symm
        _ = _ := by rw [pow_add,pow_mul,pow_two]; unfold x; ring
    have right : block = (m+1) * (m+1) * v^r := by
      unfold block v
      rw [← rb,pow_succ,pow_succ,mul_pow]
      ring
    rw [left,right]
    nlinarith only [Nat.mul_le_mul_left (m*(m+1)) first]
  have upper (j : ℕ) : (m+j)*m^j ≤ m*(m+1)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ m j,pow_succ (m+1) j]
      have h := Nat.mul_le_mul_right (m+1) ih
      nlinarith only [h,Nat.zero_le (j*m^j)]
  have twice : 2 * m^m ≤ (m+1)^m := by
    apply Nat.le_of_mul_le_mul_left _ hm
    nlinarith only [upper m]
  have gain : 2 * m^(m*m) ≤ block^m := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hm : 0 < m^m)
    calc
      _ = (2*m^m) * (m^m)^m := by rw [pow_mul m m m]; ring
      _ ≤ (m+1)^m * (m^m)^m := Nat.mul_le_mul_right _ twice
      _ = ((m+1) * m^m)^m := (mul_pow _ _ _).symm
      _ ≤ (m * block)^m := Nat.pow_le_pow_left one _
      _ = _ := mul_pow _ _ _
  change c + e = m*m*u → m*e ≤ r*(m*m*u) →
    2^u * m^(m*m*u) ≤ (m+1)^c * (m-1)^e
  intro length few
  have limited : e ≤ r*(m*u) := by
    apply Nat.le_of_mul_le_mul_left _ hm
    calc
      _ ≤ _ := few
      _ = _ := by ring
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le limited
  have partition : m*m*u = (b+1)*(m*u) + r*(m*u) := by
    rw [← Nat.add_mul, show b + 1 + r = m by omega, Nat.mul_assoc]
  have correct : c = (b+1)*(m*u)+t := by omega
  calc
    _ = (2*m^(m*m))^u := by rw [mul_pow 2 (m^(m*m)) u,← pow_mul m (m*m) u]
    _ ≤ (block^m)^u := Nat.pow_le_pow_left gain _
    _ = (m+1)^((b+1)*(m*u)) * (m-1)^(r*(m*u)) := by
      unfold block
      rw [← pow_mul,mul_pow,← pow_mul,← pow_mul]
    _ ≤ _ := by
      rw [correct,ht,pow_add,pow_add]
      have h := Nat.pow_le_pow_left (show m - 1 ≤ m + 1 by omega) t
      nlinarith only [Nat.mul_le_mul_left ((m+1)^((b+1)*(m*u)) * (m-1)^e) h]
