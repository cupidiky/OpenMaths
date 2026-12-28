import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1

/-
# Distinct input tables with a tunable allowance in the product score

The input table is a set, so no row can be counted twice. Failure of
selection yields a vote list correct outside fewer than K rows.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R3

open ComplexityTheory

/-- One fixed language defeats polynomial votes even allowing a short
list of exceptional rows. The polynomial q controls the desired slack. -/
def H1 : Prop :=
  ∃ L : DecisionProblem, L ∈ NP ∧
    ∀ t : List Bool × List Bool → Bool, IsPolyTime t →
    ∀ p q : Polynomial ℕ, ∃ n : ℕ,
      let m := 6*(n+1)
      let z := (p.eval n+2)^2
      let h := 4*m + q.eval n
      ∀ E : Finset (List Bool), E.card < m*m*(z+1) →
      ∀ s : List (List Bool), s.length = 2*(h^2*(n+1)) →
        (∀ a ∈ s, List.length a ≤ z) →
        ∃ y : List Bool, y.length = n ∧ y ∉ E ∧
          s.length ≤ 2*(s.filter (fun a => t (a,y) != L y)).length

/-- A finite alternative with exact integer normalization. -/
def H2 : Prop :=
  ∀ (t : List Bool × List Bool → Bool) (L : DecisionProblem)
      (n z h : ℕ), 2 ≤ h →
    let m := 6*(n+1)
    (∃ U B : Finset (List Bool),
      (∀ a, a ∈ U ↔ a.length ≤ z) ∧ U.card < 2^(z+1) ∧
      (∀ y ∈ B, y.length = n) ∧ B.card = m*m*(z+1) ∧
      h^B.card * (∑ a ∈ U, ∏ y ∈ B, if t (a,y) = L y then m+1 else m-1) ≤
        U.card * (h*m+1)^B.card) ∨
    (∃ E : Finset (List Bool), E.card < m*m*(z+1) ∧
      ∃ s : List (List Bool), s.length = 2*(h^2*(n+1)) ∧
        (∀ a ∈ s, List.length a ≤ z) ∧
        ∀ y : List Bool, y.length = n → y ∉ E →
          2*(s.filter (fun a => t (a,y) != L y)).length < s.length)

/-- Even the increased budget excludes a column with too few errors. -/
def H3 : Prop :=
  ∀ b u c e h : ℕ, 1 ≤ b →
    let m := 2*b
    4*m ≤ h → c+e = m*m*u → m*e ≤ (b-1)*(m*m*u) →
    2^u * (h*m+1)^(m*m*u) ≤ h^(m*m*u) * ((m+1)^c * (m-1)^e)

/-- The allowance can depend on any polynomial chosen before the length. -/
lemma table : H1 → H2 →
  ∃ L : DecisionProblem, L ∈ NP ∧
    ∀ t : List Bool × List Bool → Bool, IsPolyTime t →
    ∀ p q : Polynomial ℕ, ∃ n : ℕ,
      let m := 6*(n+1)
      let z := (p.eval n+2)^2
      let h := 4*m + q.eval n
      ∃ U B : Finset (List Bool),
        (∀ a, a ∈ U ↔ a.length ≤ z) ∧ U.card < 2^(z+1) ∧
        (∀ y ∈ B, y.length = n) ∧ B.card = m*m*(z+1) ∧
        h^B.card * (∑ a ∈ U, ∏ y ∈ B, if t (a,y) = L y then m+1 else m-1) ≤
          U.card * (h*m+1)^B.card := by
  rintro ⟨L,mem,hard⟩ alt
  refine ⟨L,mem,?_⟩
  intro t ht p q
  obtain ⟨n,bad⟩ := hard t ht p q
  let m := 6*(n+1)
  let h := 4*m + q.eval n
  let z := (p.eval n+2)^2
  refine ⟨n,?_⟩
  obtain found | ⟨E,few,s,len,valid,correct⟩ := alt t L n z h (by unfold h m; omega)
  · exact found
  · obtain ⟨y,hy,outside,err⟩ := bad E few s len valid
    exact False.elim (Nat.not_le_of_lt (correct y hy outside) err)

-- Adapted from the checked exact-score main theorem at fe50577.
lemma weighted : (
  ∃ L : DecisionProblem, L ∈ NP ∧
    ∀ t : List Bool × List Bool → Bool, IsPolyTime t →
    ∀ p q : Polynomial ℕ, ∃ n : ℕ,
      let m := 6*(n+1)
      let z := (p.eval n+2)^2
      let h := 4*m + q.eval n
      ∃ U B : Finset (List Bool),
        (∀ a, a ∈ U ↔ a.length ≤ z) ∧ U.card < 2^(z+1) ∧
        (∀ y ∈ B, y.length = n) ∧ B.card = m*m*(z+1) ∧
        h^B.card * (∑ a ∈ U, ∏ y ∈ B, if t (a,y) = L y then m+1 else m-1) ≤
          U.card * (h*m+1)^B.card) → H3 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨L,mem,typical⟩ tail
  refine ⟨L,mem,?_⟩
  intro test ht p
  let q : Polynomial ℕ := 0
  obtain ⟨n,U,B,words,size,rows,number,total⟩ := typical test ht p q
  let m := 6 * (n + 1)
  let z := (p.eval n + 2) ^ 2
  let h := 4*m + q.eval n
  let score := fun (f : DecisionProblem) =>
    ∑ a ∈ U, ∏ y ∈ B, if test (a,y) = f y then m + 1 else m - 1
  have pos : 0 < m := by unfold m; omega
  have many : 0 < B.card := by
    rw [number]
    exact Nat.mul_pos (Nat.mul_pos pos pos) (Nat.succ_pos _)
  refine ⟨n,B,rows,fun _ => 1,by simpa using many,?_⟩
  intro a ha
  let good := fun y => test (a,y) = L y
  let C := B.filter good
  let E := B.filter (fun y => ¬ good y)
  have sum : (∑ y ∈ B, if test (a,y) = L y then 0 else (1 : ℕ)) = E.card := by
    calc
      _ = ∑ _y ∈ E, (1 : ℕ) := by
        dsimp only [E,good]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl ?_
        intro y _
        by_cases h : test (a,y) = L y <;> simp [h]
      _ = E.card := by simp
  rw [sum, Finset.sum_const,smul_eq_mul,Nat.mul_one]
  by_contra notEnough
  have cnt : C.card + E.card = B.card := Finset.card_filter_add_card_filter_not good
  have high : 2 ^ (z + 1) * (h*m+1)^B.card ≤ h^B.card * ((m+1) ^ C.card * (m-1) ^ E.card) := by
    let b := 3 * (n + 1)
    have eq : 2 * b = m := by unfold b m; omega
    have est := tail b (z + 1) C.card E.card h (by unfold b; omega)
    dsimp only at est
    rw [eq, ← show B.card = m * m * (z+1) from number] at est
    exact est (by unfold h; omega) cnt (Nat.le_of_not_lt notEnough)
  have value : (m+1) ^ C.card * (m-1) ^ E.card =
      ∏ y ∈ B, if test (a,y) = L y then m + 1 else m - 1 := by
    let reward := fun y => if test (a,y) = L y then m + 1 else m - 1
    have first : (∏ y ∈ C, reward y) = (m+1) ^ C.card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl ?_
      intro y hy
      exact if_pos (Finset.mem_filter.mp hy).2
    have second : (∏ y ∈ E, reward y) = (m-1) ^ E.card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl ?_
      intro y hy
      exact if_neg (Finset.mem_filter.mp hy).2
    rw [← first,← second]
    exact Finset.prod_filter_mul_prod_filter_not B good reward
  rw [value] at high

  have one : 2 ^ (z+1) * (h*m+1)^B.card ≤ h^B.card * score L :=
    le_trans high (Nat.mul_le_mul_left _ (Finset.single_le_sum
      (f := fun d => ∏ y ∈ B, if test (d,y) = L y then m + 1 else m - 1)
      (fun _ _ => Nat.zero_le _) ((words a).mpr ha)))
  exact Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right size
    (Nat.pow_pos (Nat.succ_pos (h*m)))) (le_trans one total)

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1.H1 :=
  fun hard alt => weighted (table hard alt)

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R3
