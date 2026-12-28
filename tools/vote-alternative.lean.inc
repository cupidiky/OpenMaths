/-
# A weighted-error alternative with integer potentials

A row with at least half errors costs at least ((b-1)(b+1))^(T/2).
The total after T votes falls strictly below this if no weighting works.
-/

namespace OMA.VoteAlternative

open Finset ComplexityTheory

abbrev Input := List Bool
abbrev Test := Input × Input → Bool

def errors (t : Test) (L : DecisionProblem) (s : List Input) (y : Input) : ℕ :=
  (s.filter (fun a => t (a,y) != L y)).length

def charge (t : Test) (L : DecisionProblem) (b : ℕ) (s : List Input) (y : Input) : ℕ :=
  (b+1)^(errors t L s y) * (b-1)^(s.length - errors t L s y)

lemma cons_charge (t : Test) (L : DecisionProblem) (b : ℕ) (hb : 2 ≤ b)
    (s : List Input) (a y : Input) :
    charge t L b (a :: s) y =
      (b-1)*charge t L b s y + 2*(if t (a,y) = L y then 0 else charge t L b s y) := by
  have le : errors t L s y ≤ s.length := List.length_filter_le _ _
  by_cases h : t (a,y) = L y
  · have same : errors t L (a :: s) y = errors t L s y := by simp [errors,h]
    unfold charge
    rw [same,List.length_cons,show s.length + 1 - errors t L s y =
      s.length - errors t L s y + 1 by omega,pow_succ,if_pos h]
    ring
  · have plus : errors t L (a :: s) y = errors t L s y + 1 := by
      simp [errors,bne_iff_ne,h]
    unfold charge
    rw [plus,List.length_cons,Nat.add_sub_add_right,pow_succ,if_neg h]
    have top : b+1 = b-1+2 := by omega
    let v := (b+1)^(errors t L s y) * (b-1)^(s.length - errors t L s y)
    calc
      _ = (b+1)*v := by unfold v; ring
      _ = (b-1)*v + 2*v := by rw [← Nat.add_mul,top]

lemma sequence_bound (t : Test) (L : DecisionProblem) (Y : Finset Input) (b z : ℕ)
    (hb : 2 ≤ b)
    (weak : ∀ w : Input → ℕ, ∃ a : Input, a.length ≤ z ∧
      2*b * (∑ y ∈ Y, if t (a,y) = L y then 0 else w y) ≤ (b-1)*(∑ y ∈ Y, w y))
    (j : ℕ) :
    ∃ s : List Input, s.length = j ∧ (∀ a ∈ s, List.length a ≤ z) ∧
      b^j * (∑ y ∈ Y, charge t L b s y) ≤ Y.card * ((b-1)*(b+1))^j := by
  induction j with
  | zero => exact ⟨[],rfl,by simp,by simp [charge,errors]⟩
  | succ j ih =>
    obtain ⟨s,len,legal,bound⟩ := ih
    let w := charge t L b s
    obtain ⟨a,ha,small⟩ := weak w
    refine ⟨a :: s,by simp [len],?_,?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl|old
      · exact ha
      · exact legal _ old
    have step : b * (∑ y ∈ Y, charge t L b (a :: s) y) ≤
        ((b-1)*(b+1)) * (∑ y ∈ Y, w y) := by
      simp only [cons_charge t L b hb,sum_add_distrib,← mul_sum]
      change b * ((b-1)*(∑ y ∈ Y, w y) +
        2*(∑ y ∈ Y, if t (a,y) = L y then 0 else w y)) ≤ _
      rw [Nat.mul_add,← Nat.mul_assoc b 2,Nat.mul_comm b 2]
      refine le_trans (Nat.add_le_add_left small _) ?_
      exact le_of_eq (by ring)
    rw [pow_succ,pow_succ,Nat.mul_assoc]
    refine le_trans (Nat.mul_le_mul_left (b^j) step) ?_
    rw [Nat.mul_left_comm,← Nat.mul_assoc Y.card,Nat.mul_comm _ ((b-1)*(b+1))]
    exact Nat.mul_le_mul_left _ bound

-- First two binomial terms, as in the paired-row margin calculation.
lemma growth (x s : ℕ) : x^s * (x+(s+1)) ≤ (x+1)^(s+1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ x, pow_succ (x+1) (s+1)]
    refine le_trans ?_ (Nat.mul_le_mul_right (x+1) ih)
    rw [Nat.mul_assoc,Nat.mul_assoc (x^s)]
    exact Nat.mul_le_mul_left _ (by nlinarith)

lemma amplify (b n : ℕ) (hb : 2 ≤ b) :
    let r := b^2*(n+1)
    2^n * ((b-1)*(b+1))^r < b^(2*r) := by
  intro r
  let x := (b-1)*(b+1)
  have one := Nat.sub_add_cancel (show 1 ≤ b by omega)
  have scale : x+1 = b^2 := by
    unfold x
    nlinarith [congrArg (fun i => b*i) one]
  have pos : 0 < x := Nat.mul_pos (by omega) (by omega)
  have twice : 2*x^(b^2) ≤ (b^2)^(b^2) := by
    rw [← scale]
    refine le_trans ?_ (growth x x)
    rw [pow_succ]
    nlinarith [Nat.zero_le (x^x)]
  calc
    _ < 2^(n+1)*x^r :=
      Nat.mul_lt_mul_of_pos_right (by rw [pow_succ]; have := Nat.pow_pos (n:=n) (by decide : 0 < 2); omega)
        (Nat.pow_pos pos)
    _ = (2*x^(b^2))^(n+1) := by unfold r; rw [pow_mul x,mul_pow 2 (x^(b^2))]
    _ ≤ ((b^2)^(b^2))^(n+1) := Nat.pow_le_pow_left twice _
    _ = _ := by rw [← pow_mul, pow_mul b 2 r]

lemma expensive (t : Test) (L : DecisionProblem) (b r : ℕ) (s : List Input)
    (len : s.length = 2*r) (y : Input) (many : s.length ≤ 2*errors t L s y) :
    ((b-1)*(b+1))^r ≤ charge t L b s y := by
  have le : errors t L s y ≤ s.length := List.length_filter_le _ _
  let e := errors t L s y
  let d := s.length-e
  have split : e = r + (e-r) := by unfold e; omega
  have other : r = d + (e-r) := by unfold d e; omega
  change _ ≤ (b+1)^e * (b-1)^d
  calc
    _ = ((b-1)^d * (b-1)^(e-r)) * (b+1)^r := by
      rw [mul_pow,← pow_add,← other]
    _ ≤ ((b-1)^d * (b+1)^(e-r)) * (b+1)^r :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    _ = _ := by
      have h : (b+1)^e = (b+1)^r * (b+1)^(e-r) := by rw [← pow_add,← split]
      rw [h]
      ring

end OMA.VoteAlternative

open OMA.VoteAlternative Finset

lemma OMA.VoteAlternative.finite_alternative : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R2.H2 := by
  intro t L Y n b z hb card
  by_cases yes : ∃ w : Input → ℕ, 0 < ∑ y ∈ Y, w y ∧
      ∀ a : Input, a.length ≤ z →
        (b-1)*(∑ y ∈ Y, w y) < 2*b*(∑ y ∈ Y, if t (a,y) = L y then 0 else w y)
  · exact Or.inl yes
  right
  have weak (w : Input → ℕ) : ∃ a : Input, a.length ≤ z ∧
      2*b * (∑ y ∈ Y, if t (a,y) = L y then 0 else w y) ≤ (b-1)*(∑ y ∈ Y, w y) := by
    by_cases pos : 0 < ∑ y ∈ Y, w y
    · by_contra none
      exact yes ⟨w,pos,fun a ha => Nat.lt_of_not_ge (fun h => none ⟨a,ha,h⟩)⟩
    refine ⟨[],Nat.zero_le _,?_⟩
    have sub : (∑ y ∈ Y, if t ([],y) = L y then 0 else w y) ≤ ∑ y ∈ Y, w y := by
      apply sum_le_sum
      intro y _
      split <;> omega
    rw [show (∑ y ∈ Y, if t ([],y) = L y then 0 else w y) = 0 by omega,Nat.mul_zero]
    exact Nat.zero_le _
  let r := b^2 * (n+1)
  let x := (b-1)*(b+1)
  obtain ⟨s,len,small,bound⟩ := sequence_bound t L Y b z hb weak (2*r)
  refine ⟨s,len,small,?_⟩
  intro y hy
  by_contra bad
  have high := expensive t L b r s len y (Nat.le_of_not_lt bad)
  have one : x^r ≤ ∑ v ∈ Y, charge t L b s v :=
    high.trans (single_le_sum (f := charge t L b s) (fun _ _ => Nat.zero_le _) hy)
  have pos : 0 < x := Nat.mul_pos (by omega) (by omega)
  have contradiction : b^(2*r) * x^r < b^(2*r) * x^r := by
    calc
      _ ≤ _ := Nat.mul_le_mul_left _ one
      _ ≤ _ := bound
      _ ≤ 2^n*x^(2*r) := Nat.mul_le_mul_right _ card
      _ = (2^n*x^r)*x^r := by rw [two_mul,pow_add,Nat.mul_assoc]
      _ < _ := Nat.mul_lt_mul_of_pos_right (amplify b n hb) (Nat.pow_pos pos)
  exact Nat.lt_irrefl _ contradiction