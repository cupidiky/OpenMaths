import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1

/-
# A finite vote alternative for the weighted-error premise

Repeated advice words are allowed. A strict majority on the whole slice
is the second outcome. It has no exceptional rows.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R2

open ComplexityTheory

/-- A fixed language on which lists of the indicated cubic length fail. -/
def H1 : Prop :=
  ∃ L : DecisionProblem, L ∈ NP ∧
    ∀ test : List Bool × List Bool → Bool, IsPolyTime test →
    ∀ p : Polynomial ℕ, ∃ n : ℕ,
      ∀ s : List (List Bool), s.length = 2 * ((3*(n+1))^2 * (n+1)) →
        (∀ a ∈ s, List.length a ≤ (p.eval n + 2)^2) →
        ∃ y : List Bool, y.length = n ∧
          s.length ≤ 2 * (s.filter (fun a => test (a,y) != L y)).length

/-- The finite alternative. The two outcomes may overlap. -/
def H2 : Prop :=
  ∀ (test : List Bool × List Bool → Bool) (L : DecisionProblem)
    (Y : Finset (List Bool)) (n b z : ℕ), 2 ≤ b → Y.card ≤ 2^n →
    (∃ w : List Bool → ℕ, 0 < ∑ y ∈ Y, w y ∧
      ∀ a : List Bool, a.length ≤ z →
        (b-1) * (∑ y ∈ Y, w y) <
          2*b * (∑ y ∈ Y, if test (a,y) = L y then 0 else w y)) ∨
    (∃ s : List (List Bool), s.length = 2 * (b^2 * (n+1)) ∧
      (∀ a ∈ s, List.length a ≤ z) ∧
      ∀ y ∈ Y, 2 * (s.filter (fun a => test (a,y) != L y)).length < s.length)

-- Length slice from the checked finite-verifier proof in fe50577.
lemma words (n : ℕ) : ∃ Y : Finset (List Bool),
    (∀ y, y ∈ Y ↔ y.length = n) ∧ Y.card = 2^n := by
  induction n with
  | zero =>
    refine ⟨{[]}, ?_,by simp⟩
    intro y
    simp
  | succ n ih =>
    obtain ⟨B,mem,size⟩ := ih
    let bit : List Bool × Bool → List Bool := fun t => t.2 :: t.1
    have inject : Function.Injective bit := by
      rintro ⟨u,a⟩ ⟨v,b⟩ h
      have eq : a = b ∧ u = v := List.cons.inj h
      exact Prod.ext eq.2 eq.1
    refine ⟨(B ×ˢ (Finset.univ : Finset Bool)).image bit,?_,?_⟩
    · intro y
      rw [Finset.mem_image]
      constructor
      · rintro ⟨⟨w,b⟩,hw,rfl⟩
        have len := (mem w).mp (Finset.mem_product.mp hw).1
        simp [bit,len]
      · intro len
        cases y with
        | nil => simp at len
        | cons b w =>
          refine ⟨(w,b), Finset.mem_product.mpr ⟨(mem w).mpr ?_,Finset.mem_univ _⟩, rfl⟩
          exact Nat.succ.inj len
    · rw [Finset.card_image_of_injective _ inject,Finset.card_product,
        Finset.card_univ,Fintype.card_bool,size,pow_succ]


theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨L,mem,hard⟩ alternative
  refine ⟨L,mem,?_⟩
  intro test time p
  obtain ⟨n,no⟩ := hard test time p
  obtain ⟨Y,rows,count⟩ := words n
  obtain weights | ⟨s,len,small,correct⟩ :=
    alternative test L Y n (3*(n+1)) ((p.eval n+2)^2) (by omega) count.le
  · obtain ⟨w,pos,err⟩ := weights
    refine ⟨n,Y,fun y hy => (rows y).mp hy,w,pos,?_⟩
    rw [show 6*(n+1) = 2*(3*(n+1)) by ring]
    exact err
  · obtain ⟨y,hy,bad⟩ := no s len small
    exact False.elim ((Nat.not_le_of_lt (correct y ((rows y).mpr hy))) bad)

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R2
