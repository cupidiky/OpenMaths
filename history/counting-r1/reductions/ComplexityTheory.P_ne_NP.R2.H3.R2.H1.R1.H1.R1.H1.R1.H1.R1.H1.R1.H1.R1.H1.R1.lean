import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-
# Trading description size for allowed failures in finite batches

Number the NP languages injectively. For budget d the candidate with
code i can pay for fewer than floor(d/(i+1)) exceptions. If no candidate
works everywhere, charge it that many copies of one failed request.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open ComplexityTheory

/-- A verifier may be chosen after a batch is revealed. Its code and
the number of exceptions are charged multiplicatively. -/
def H1 : Prop :=
  let wins := fun (L : DecisionProblem)
      (t : (List Bool × List Bool → Bool) × Polynomial ℕ) =>
    ∃ n : ℕ,
      let m := 6 * (n+1)
      let z := (t.2.eval n + 2)^2
      ∃ U B : Finset (List Bool),
        (∀ a, a ∈ U ↔ a.length ≤ z) ∧ U.card < 2^(z+1) ∧
        (∀ y ∈ B, y.length = n) ∧ B.card = m*m*(z+1) ∧
        let score := fun (f : DecisionProblem) =>
          ∑ a ∈ U, ∏ y ∈ B, if t.1 (a,y) = f y then m+1 else m-1
        B.powerset.card * score L ≤
          ∑ D ∈ B.powerset, score (fun y => decide (y ∈ D))
  ∀ code : {L : DecisionProblem // L ∈ NP} → ℕ, Function.Injective code →
    ∃ d : ℕ, 2 ≤ d ∧
      let K := ∑ i ∈ Finset.range d, d / (i+1)
      ∀ S : ℕ → (List Bool × List Bool → Bool) × Polynomial ℕ,
        (∀ j < K, IsPolyTime (S j).1) →
        ∃ G : {L : DecisionProblem // L ∈ NP}, ∃ E : Finset ℕ,
          (code G + 1) * (E.card + 1) ≤ d ∧
          ∀ j < K, j ∉ E → wins G.val (S j)

/-- An injective natural-number description of the NP languages exists. -/
def H2 : Prop :=
  Countable {L : DecisionProblem // L ∈ NP}

/-- Allocate enough positions to each possible small code to exceed
its exception allowance. -/
def H3 : Prop :=
  ∀ d : ℕ,
    let K := ∑ i ∈ Finset.range d, d / (i+1)
    ∃ owner : ℕ → ℕ, ∀ i < d,
      ∃ J : Finset ℕ, (∀ j ∈ J, j < K ∧ owner j = i) ∧
        d < (i+1) * (J.card+1)

/-- The argument does not assume that the fitting predicates are
decidable. Repeated occurrences of a request count separately. -/
lemma extract {α β : Type} [Nonempty α] (code : α → ℕ) (inj : Function.Injective code)
    (eligible : β → Prop) (wins : α → β → Prop) (d : ℕ)
    (fit : ∀ S : ℕ → β, (∀ j < (∑ i ∈ Finset.range d, d / (i+1)), eligible (S j)) →
      ∃ G : α, ∃ E : Finset ℕ, (code G + 1) * (E.card + 1) ≤ d ∧
        ∀ j < (∑ i ∈ Finset.range d, d / (i+1)), j ∉ E → wins G (S j))
    (allocate : H3) :
    ∃ G : α, ∀ t, eligible t → wins G t := by
  by_contra none
  have lose (G : α) : ∃ t, eligible t ∧ ¬ wins G t := by
    by_contra noLoss
    apply none
    refine ⟨G,fun t ht => ?_⟩
    exact Classical.byContradiction (fun hn => noLoss ⟨t,ht,hn⟩)
  choose bad ok fails using lose
  obtain ⟨owner,blocks⟩ := allocate d
  let S := fun j : ℕ => bad (Function.invFun code (owner j))
  obtain ⟨G,E,price,good⟩ := fit S (fun _ _ => ok _)
  have small : code G < d :=
    lt_of_lt_of_le (Nat.lt_succ_self _)
      (le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos E.card)) price)
  obtain ⟨J,located,large⟩ := blocks (code G) small
  have sub : J ⊆ E := by
    intro j hj
    obtain ⟨bound,eq⟩ := located j hj
    by_contra free
    have yes := good j bound free
    unfold S at yes
    rw [eq,Function.leftInverse_invFun inj G] at yes
    exact fails G yes
  exact Nat.not_lt_of_le price (lt_of_lt_of_le large
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Finset.card_le_card sub))))

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro fit count allocate
  by_cases existsNP : Nonempty {L : DecisionProblem // L ∈ NP}
  · let _ := existsNP
    obtain ⟨code,inj⟩ := count.exists_injective_nat
    obtain ⟨d,_,bound⟩ := fit code inj
    let wins := fun (L : DecisionProblem)
        (t : (List Bool × List Bool → Bool) × Polynomial ℕ) =>
      ∃ n : ℕ,
        let m := 6 * (n+1)
        let z := (t.2.eval n + 2)^2
        ∃ U B : Finset (List Bool),
          (∀ a, a ∈ U ↔ a.length ≤ z) ∧ U.card < 2^(z+1) ∧
          (∀ y ∈ B, y.length = n) ∧ B.card = m*m*(z+1) ∧
          let score := fun (f : DecisionProblem) =>
            ∑ a ∈ U, ∏ y ∈ B, if t.1 (a,y) = f y then m+1 else m-1
          B.powerset.card * score L ≤
            ∑ D ∈ B.powerset, score (fun y => decide (y ∈ D))
    obtain ⟨G,all⟩ := extract code inj
      (fun t : (List Bool × List Bool → Bool) × Polynomial ℕ => IsPolyTime t.1)
      (fun G t => wins G.val t) d bound allocate
    obtain ⟨q,R,hR,cert⟩ := G.property
    refine ⟨[(q,R)],?_,?_⟩
    · intro v hv
      rw [List.mem_singleton] at hv
      subst v
      exact hR
    intro S _ ok _
    exact ⟨(q,R),List.mem_singleton_self _,G.val,cert,fun t ht => all t (ok t ht)⟩
  · refine ⟨[],by simp,?_⟩
    rintro S _ _ ⟨F,hF,_⟩
    exact False.elim (existsNP ⟨⟨F,hF⟩⟩)

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
