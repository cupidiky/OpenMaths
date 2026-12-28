import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R3

-- Strengthening of the fe50577 exact-mean threshold proof.
-- The two integral Bernoulli bounds pay for the new score allowance.
set_option maxHeartbeats 1800000 in
theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R3.H3 := by
  intro b u c e h hb m large length few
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
  let block := (m+1)^(b+1) * (m-1)^r
  have strong : (2*m+3)*m^m ≤ 2*m*block := by
    have left : m^m = m * m * x^r := by
      calc
        _ = m ^ (2*r+2) := congrArg (fun j => m ^ j) two.symm
        _ = _ := by rw [pow_add,pow_mul,pow_two]; unfold x; ring
    have right : block = (m+1) * (m+1) * v^r := by
      unfold block v
      rw [← rb,pow_succ,pow_succ,mul_pow]
      ring
    have small : (2*m+3)*m*x + 2*(m+1)^2*r ≤ 2*(m+1)^2*x := by
      unfold x
      rw [← two]
      ring_nf
      omega
    rw [left,right]
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hm hm : 0 < m*m)
    have f := Nat.mul_le_mul_right (m*x^r) small
    have g := Nat.mul_le_mul_left (2*m*(m+1)^2) (lower r)
    rw [pow_succ x r] at g
    unfold x at *
    nlinarith only [f,g]
  let d := h*m
  let P := d+1
  have posP : 0 < P := Nat.succ_pos d
  have shift (i : ℕ) : P^(i+1) ≤ P*d^i + i*P^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have f := Nat.mul_le_mul_left d ih
      have g := Nat.mul_le_mul_right (i*P^i) (show d ≤ P by unfold P; omega)
      rw [pow_succ P (i+1),pow_succ P i,pow_succ d i]
      rw [pow_succ] at f
      have eq : d+1 = P := rfl
      nlinarith only [f,g,congrArg (fun t : ℕ => t * (P^i*P)) eq]
  have one : (m+1) * P^m ≤ m * (h^m*block) := by
    have gap : 2*(m+1)*P + (2*m+3)*m ≤ (2*m+3)*P := by
      unfold P d
      have ge : 2 ≤ m := by omega
      nlinarith [Nat.mul_le_mul_right m large]
    have move : 2*(m+1)*P^m ≤ (2*m+3)*d^m := by
      apply Nat.le_of_mul_le_mul_left _ posP
      have f := Nat.mul_le_mul_left (2*m+3) (shift m)
      rw [pow_succ] at f
      nlinarith only [f,Nat.mul_le_mul_right (P^m) gap]
    unfold d at move
    rw [mul_pow] at move
    nlinarith only [move,Nat.mul_le_mul_left (h^m) strong]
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
  have gain : 2 * P^(m*m) ≤ (h^m*block)^m := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hm : 0 < m^m)
    calc
      _ = (2*m^m) * (P^m)^m := by rw [pow_mul P m m]; ring
      _ ≤ (m+1)^m * (P^m)^m := Nat.mul_le_mul_right _ twice
      _ = ((m+1) * P^m)^m := (mul_pow _ _ _).symm
      _ ≤ (m * (h^m*block))^m := Nat.pow_le_pow_left one _
      _ = _ := mul_pow _ _ _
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
    _ = (2*P^(m*m))^u := by rw [mul_pow 2 (P^(m*m)) u,← pow_mul P (m*m) u]
    _ ≤ ((h^m*block)^m)^u := Nat.pow_le_pow_left gain _
    _ = h^(m*m*u) * ((m+1)^((b+1)*(m*u)) * (m-1)^(r*(m*u))) := by
      unfold block
      rw [← pow_mul,mul_pow (h^m),← pow_mul h,← Nat.mul_assoc m m u,mul_pow,← pow_mul,← pow_mul]
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      rw [correct,ht,pow_add,pow_add]
      have hh := Nat.pow_le_pow_left (show m - 1 ≤ m + 1 by omega) t
      nlinarith only [Nat.mul_le_mul_left ((m+1)^((b+1)*(m*u)) * (m-1)^e) hh]
