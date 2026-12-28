/- A single polynomial-time test makes a perfectly balanced provisional
table impossible, irrespective of the verifier or the proposed cover. -/
namespace OMA.Selector

open ComplexityTheory BitstringEncoding StreamingAddresses OMA.PolyTimeLib

abbrev Input := List Bool
abbrev Pair := Input × Input

def spot (p : Pair) : Bool :=
  if decide (p.1.length < 1) then true
  else if decide (index p.1 < index (true :: p.2)) then false
  else if decide (index (true :: p.2) < index p.1) then false
  else true

lemma spot_time : IsPolyTime spot := by
  have emptyTest : IsPolyTime (fun p : Pair => decide (p.1.length < 1)) :=
    isPolyTime_comp' isPolyTime_natLt
      (isPolyTime_pair (isPolyTime_comp' BoundedWitness.time_length isPolyTime_fst)
        (isPolyTime_const (1 : ℕ)))
  have a : IsPolyTime (fun p : Pair => index p.1) :=
    isPolyTime_comp' AddressMachine.isPolyTime_index isPolyTime_fst
  have tag : IsPolyTime (fun p : Pair => true :: p.2) := by
    have args : IsPolyTime (fun p : Pair => (true,p.2)) :=
      isPolyTime_pair (isPolyTime_const true) isPolyTime_snd
    have h := isPolyTime_comp' WitnessMachinePrimitives.isPolyTime_cons args
    exact h
  have y : IsPolyTime (fun p : Pair => index (true :: p.2)) :=
    isPolyTime_comp' AddressMachine.isPolyTime_index tag
  exact isPolyTime_ite emptyTest (isPolyTime_const true)
    (isPolyTime_ite (isPolyTime_comp' isPolyTime_natLt (isPolyTime_pair a y))
      (isPolyTime_const false)
      (isPolyTime_ite (isPolyTime_comp' isPolyTime_natLt (isPolyTime_pair y a))
        (isPolyTime_const false) (isPolyTime_const true)))

lemma spot_false (y : Input) : spot ([false],y) = false := by
  have h : index [false] < index (true :: y) := by
    have p : 0 < 2^y.length := Nat.pow_pos (by decide)
    rw [index_cons,index_cons]
    have : index [] = 0 := rfl
    simp only [Bool.cond_false, Bool.cond_true,this]
    omega
  simp [spot,h]

lemma singleton (x y : Input) (same : x.length = y.length) :
    spot (true :: x,y) = true ↔ y = x := by
  constructor
  · intro test
    have eq : index (true :: x) = index (true :: y) := by
      rcases lt_trichotomy (index (true :: x)) (index (true :: y)) with h|h|h
      · simp [spot,h] at test
      · exact h
      · simp [spot,h] at test
    have unique := address_exists_unique _ _ (address_bound (true :: x))
    have sameWord : true :: y = true :: x :=
      unique.unique ⟨by simp [same],eq.symm⟩ ⟨rfl,rfl⟩
    exact (List.cons.inj sameWord).2
  · rintro rfl
    simp [spot]

/-- A constant or singleton column beats chance on every nonempty even slice. -/
lemma imbalance (n b : ℕ) (hb : 0 < b) (B A : Finset Input)
    (sub : A ⊆ B) (rows : ∀ y ∈ B, List.length y = n) (card : B.card = 2*b) :
    ∃ a : Input, a.length ≤ (n+2)^2 ∧
      (B.filter (fun y => spot (a,y) ≠ decide (y ∈ A))).card < b := by
  have room : n+1 ≤ (n+2)^2 := by nlinarith
  rcases lt_trichotomy A.card b with small|half|large
  · refine ⟨[false],by simp; omega,?_⟩
    apply lt_of_le_of_lt _ small
    apply Finset.card_le_card
    intro y hy
    have h := (Finset.mem_filter.mp hy).2
    by_contra no
    simp [spot_false,no] at h
  · obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    refine ⟨true :: x, by simpa only [List.length_cons,rows x (sub hx)] using room, ?_⟩
    apply lt_of_le_of_lt _ (show (A.erase x).card < b by
      rw [Finset.card_erase_of_mem hx]; omega)
    apply Finset.card_le_card
    intro y hy
    obtain ⟨yb,bad⟩ := Finset.mem_filter.mp hy
    have test := singleton x y ((rows x (sub hx)).trans (rows y yb).symm)
    have ne : y ≠ x := by
      intro he
      subst y
      exact bad (by simpa only [hx,decide_true] using test.mpr rfl)
    refine Finset.mem_erase.mpr ⟨ne,?_⟩
    by_contra no
    have hn := mt test.mp ne
    cases h : spot (true :: x,y) <;> simp_all
  · refine ⟨[],by simp,?_⟩
    apply lt_of_le_of_lt _ (show (B \ A).card < b by
      rw [Finset.card_sdiff_of_subset sub]; omega)
    apply Finset.card_le_card
    intro y hy
    obtain ⟨yb,bad⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_sdiff.mpr ⟨yb,fun ha => by simp [spot,ha] at bad⟩

end OMA.Selector
