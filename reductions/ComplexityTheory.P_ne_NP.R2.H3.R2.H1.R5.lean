import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R2

/-
# Distinct tables after arbitrary polynomially many deletions

The length precedes the excluded set. At that length the table may
depend on the exclusions but must work for all short advice columns.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R5

open ComplexityTheory

/-- One NP language witnesses low product scores outside any polynomial
number of forbidden inputs. The polynomial q also sets the precision. -/
def H1 : Prop :=
  ∃ L : DecisionProblem, L ∈ NP ∧
    ∀ t : List Bool × List Bool → Bool, IsPolyTime t →
    ∀ p q : Polynomial ℕ, ∃ n : ℕ,
      let m := 6*(n+1)
      let z := (p.eval n+2)^2
      let h := 4*m + q.eval n
      ∀ X : Finset (List Bool), X.card ≤ q.eval n →
      ∃ U B : Finset (List Bool),
        (∀ a, a ∈ U ↔ a.length ≤ z) ∧ U.card < 2^(z+1) ∧
        (∀ y ∈ B, y.length = n ∧ y ∉ X) ∧ B.card = m*m*(z+1) ∧
        h^B.card * (∑ a ∈ U, ∏ y ∈ B, if t (a,y) = L y then m+1 else m-1) ≤
          U.card * (h*m+1)^B.card

/-- Low score defeats every list of m votes, allowing repeated columns. -/
def H2 : Prop :=
  ∀ (t : List Bool × List Bool → Bool) (L : DecisionProblem)
    (b z h : ℕ) (U B : Finset (List Bool)), 1 ≤ b →
    let m := 2*b
    4*m ≤ h → U.card < 2^(z+1) → B.card = m*m*(z+1) →
    h^B.card * (∑ a ∈ U, ∏ y ∈ B, if t (a,y) = L y then m+1 else m-1) ≤
      U.card * (h*m+1)^B.card →
    ∀ s : List (List Bool), s.length = m → (∀ a ∈ s, a ∈ U) →
      ∃ y ∈ B, s.length ≤ 2*(s.filter (fun a => t (a,y) != L y)).length

lemma resistant : H1 → H2 →
    ∃ L : DecisionProblem, L ∈ NP ∧
      ∀ t : List Bool × List Bool → Bool, IsPolyTime t →
      ∀ p q : Polynomial ℕ, ∃ n : ℕ,
        ∀ X : Finset (List Bool), X.card ≤ q.eval n →
        ∀ s : List (List Bool), s.length = 6*(n+1) →
          (∀ a ∈ s, List.length a ≤ (p.eval n+2)^2) →
          ∃ y : List Bool, y.length = n ∧ y ∉ X ∧
            s.length ≤ 2*(s.filter (fun a => t (a,y) != L y)).length := by
  rintro ⟨L,mem,hard⟩ votes
  refine ⟨L,mem,?_⟩
  intro t ht p q
  obtain ⟨n,tables⟩ := hard t ht p q
  refine ⟨n,?_⟩
  intro X small s len size
  obtain ⟨U,B,pool,num,rows,count,low⟩ := tables X small
  have use := votes t L (3*(n+1)) ((p.eval n+2)^2) (4*(6*(n+1))+q.eval n) U B (by omega)
  dsimp only at use
  rw [show 2*(3*(n+1)) = 6*(n+1) by omega] at use
  obtain ⟨y,hy,err⟩ := use (by omega) num count low s len
    (fun a ha => (pool a).mpr (size a ha))
  exact ⟨y,(rows y hy).1,(rows y hy).2,err⟩

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2.H1 := by
  intro hard votes
  obtain ⟨L,mem,resist⟩ := resistant hard votes
  refine ⟨L,mem,?_⟩
  rintro ⟨t,a,p,fast,bound,exactly⟩
  obtain ⟨n,bad⟩ := resist t fast p 0
  let s := List.replicate (6*(n+1)) (a n)
  have small (u : List Bool) (hu : u ∈ s) : u.length ≤ (p.eval n+2)^2 := by
    rw [(List.mem_replicate.mp hu).2]
    exact (bound n).trans (by nlinarith)
  obtain ⟨y,hy,_,err⟩ := bad ∅ (Nat.zero_le _) s (by simp [s]) small
  have same := exactly y
  rw [hy] at same
  have eq : t (a n,y) = L y := by
    cases h : t (a n,y) <;> cases k : L y <;> simp [h,k] at same ⊢
  have nil : s.filter (fun u => t (u,y) != L y) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro u hu
    simp [(List.mem_replicate.mp hu).2,eq]
  rw [nil] at err
  simp [s] at err

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R5
