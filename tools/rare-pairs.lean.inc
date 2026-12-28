namespace OMA.MatchedRows

open Finset OMA.Slice

lemma signed_average {α : Type} (W : Finset α) (m : ℕ) (pos : 1 ≤ m)
    (p q : α → Bool) :
    (∑ w ∈ W, (if p w = false then m+1 else m-1) *
      (if q w = true then m+1 else m-1)) ≤ W.card * m^2 ↔
      2*(m+1) * (W.filter (fun w => p w = false ∧ q w = true)).card ≤
        W.card + 2*(m-1) * (W.filter (fun w => p w = true ∧ q w = false)).card := by
  let pay := fun w => (if p w = false then m+1 else m-1) *
    (if q w = true then m+1 else m-1)
  have identity (w : α) :
      pay w + 1 + (if p w = true ∧ q w = false then 2*(m-1) else 0) =
        m^2 + (if p w = false ∧ q w = true then 2*(m+1) else 0) := by
    have one : m-1+1 = m := Nat.sub_add_cancel pos
    cases hp : p w <;> cases hq : q w <;>
      simp [pay,hp,hq] <;> nlinarith only [one,congrArg (fun x => m*x) one,
        congrArg (fun x => x*x) one]
  have total := sum_congr (s₁ := W) rfl (fun w _ => identity w)
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one] at total
  rw [Nat.mul_comm (2*(m+1)),Nat.mul_comm (2*(m-1))]
  unfold pay at total
  omega

lemma match_fits (L : DecisionProblem) (t : List Bool × List Bool → Bool)
    (p : Polynomial ℕ) (n : ℕ) (W : Finset (List Bool)) (f : List Bool × Bool → List Bool)
    (big : (6*(n+1))*(6*(n+1))*((p.eval n+2)^2+1) ≤ 2*W.card)
    (inj : Set.InjOn f ↑(W ×ˢ (Finset.univ : Finset Bool)))
    (pair : ∀ w ∈ W, ∀ b, (f (w,b)).length = n ∧ L (f (w,b)) = b)
    (mean : ∀ a : List Bool, a.length ≤ (p.eval n+2)^2 →
      (∑ w ∈ W, (if t (a,f (w,false)) = false then 6*(n+1)+1 else 6*(n+1)-1) *
        (if t (a,f (w,true)) = true then 6*(n+1)+1 else 6*(n+1)-1)) ≤ W.card*(6*(n+1))^2) :
    Fits t p n L := by
  let m := 6*(n+1)
  let z := (p.eval n+2)^2
  let r := 3*(n+1)*m*(z+1)
  have pos : 1 ≤ m := by unfold m; omega
  have twice : 2*r = m*m*(z+1) := by unfold r m; ring
  obtain ⟨U,mem,size⟩ := pool z
  let pay := fun a w =>
    (if t (a,f (w,false)) = false then m+1 else m-1) *
    (if t (a,f (w,true)) = true then m+1 else m-1)
  have avg : ∀ a ∈ U, (∑ w ∈ W, pay a w) ≤ W.card*m^2 :=
    fun a ha => mean a ((mem a).mp ha)
  have enough : m*m*(z+1) ≤ 2*W.card := big
  rw [← twice] at enough
  obtain ⟨S,sub,count,low⟩ :=
    OMA.WithoutReplacement.select_rows U W pay (m^2) avg r (by omega)
  let B := (S ×ˢ (Finset.univ : Finset Bool)).image f
  have injS : Set.InjOn f ↑(S ×ˢ (Finset.univ : Finset Bool)) := by
    apply inj.mono
    intro x hx
    exact mem_product.mpr ⟨sub (mem_product.mp hx).1,mem_univ _⟩
  have num : B.card = 2*r := by
    unfold B
    rw [card_image_of_injOn injS,card_product,count,card_univ,Fintype.card_bool,Nat.mul_comm]
  refine ⟨U,B,mem,size,?_,num.trans twice,?_⟩
  · intro y hy
    obtain ⟨⟨w,b⟩,hw,rfl⟩ := mem_image.mp hy
    exact (pair w (sub (mem_product.mp hw).1) b).1
  have scoreBound : score t m U B L ≤ U.card*m^B.card := by
    rw [num,pow_mul]
    refine le_trans (le_of_eq ?_) low
    apply sum_congr rfl
    intro a _
    unfold B
    rw [prod_image injS,prod_product]
    apply prod_congr rfl
    intro w hw
    rw [show (univ : Finset Bool) = {false,true} by decide,
      prod_insert (by decide : false ∉ ({true} : Finset Bool)),prod_singleton,
      (pair w (sub hw) false).2,(pair w (sub hw) true).2]
  refine le_trans (Nat.mul_le_mul_left _ scoreBound) ?_
  unfold score
  rw [sum_comm]
  apply le_of_eq
  symm
  calc
    _ = ∑ _a ∈ U, (2*m)^B.card := by
      apply sum_congr rfl
      exact fun a _ => column_mean m pos B (fun y => t (a,y))
    _ = _ := by rw [sum_const,smul_eq_mul,card_powerset,mul_pow,Nat.mul_left_comm U.card]

end OMA.MatchedRows
