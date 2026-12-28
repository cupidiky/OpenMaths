import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R2

/-!
# Counting successful advice strings

A successful advice word can be copied into many distinct successful words
for a new test by adding an ignored suffix. The first hypothesis allows
exponentially many correct words at the selected input length. The second
gives the needed closure of polynomial time under decoding.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4

open ComplexityTheory

/-- For each test and polynomial, some slice admits at most 2^(k*(k-1))
correct advice strings of length at most k^2, where k is the polynomial
value plus two. The language is fixed before the test and polynomial. -/
def H1 : Prop :=
  ∃ L : DecisionProblem, L ∈ NP ∧
    ∀ test : List Bool × List Bool → Bool, IsPolyTime test →
    ∀ p : Polynomial ℕ, ∃ n : ℕ,
      let k := p.eval n + 2
      ∃ S : Finset (List Bool), S.card ≤ 2 ^ (k * (k - 1)) ∧
        ∀ a : List Bool, a.length ≤ k * (k - 1) + k →
          (∀ y : List Bool, y.length = n → (test (a,y) = true ↔ L y = true)) → a ∈ S

/-- Decode a framed advice string and ignore a freely chosen suffix. -/
def H2 : Prop :=
  ∀ test : List Bool × List Bool → Bool, IsPolyTime test →
    ∃ (pack : List Bool × List Bool → List Bool) (run : List Bool × List Bool → Bool),
      IsPolyTime run ∧ ∀ a s : List Bool,
        (pack (a,s)).length = 3 * a.length + 1 + s.length ∧
        (∀ t : List Bool, pack (a,s) = pack (a,t) → s = t) ∧
        ∀ y : List Bool, run (pack (a,s),y) = test (a,y)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2.H1 := by
  rintro ⟨L,hL,thin⟩ decode
  refine ⟨L,hL,?_⟩
  rintro ⟨test,advice,b,ht,size,correct⟩
  obtain ⟨pack,run,hr,frame⟩ := decode test ht
  let p : Polynomial ℕ := Polynomial.C 3 * b
  obtain ⟨n,S,bound,cover⟩ := thin run hr p
  let k := p.eval n + 2
  let d := k * (k - 1)
  have hk : k = 3 * b.eval n + 2 := by simp [k, p]
  have small : 3 * (advice n).length + 1 + (d+1) ≤ d + k := by
    have := size n
    omega
  have mem (s : List Bool) (hs : s.length = d + 1) : pack (advice n,s) ∈ S := by
    apply cover
    · rw [(frame (advice n) s).1, hs]
      exact small
    · intro y hy
      rw [(frame (advice n) s).2.2 y]
      have h := correct y
      rw [hy] at h
      exact h
  let f : (Fin (d + 1) → Bool) → ↥S :=
    fun bits => ⟨pack (advice n, List.ofFn bits), mem _ (List.length_ofFn)⟩
  have inj : Function.Injective f := by
    intro u v h
    apply List.ofFn_injective
    apply (frame (advice n) (List.ofFn u)).2.1 (List.ofFn v)
    exact congrArg Subtype.val h
  have many : 2 ^ (d + 1) ≤ S.card := by
    simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe]
      using Fintype.card_le_of_injective f inj
  have limit : 2 ^ (d + 1) ≤ 2 ^ d := many.trans bound
  rw [pow_succ] at limit
  have pos : 0 < 2 ^ d := Nat.pow_pos (by decide)
  omega

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4
