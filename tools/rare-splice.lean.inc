namespace OMA.FiniteVerifier

open OMA.Slice OMA.MatchedRows

/-- Different advice strings can have different exceptional suffixes.
Only the number of upward transitions per column is bounded. -/
def PolynomialRises (t : List Bool × List Bool → Bool) (p : Polynomial ℕ) : Prop :=
  ∃ q : Polynomial ℕ, ∀ k : ℕ, ∀ a : List Bool, a.length ≤ (p.eval (k+1)+2)^2 →
    ∀ W : Finset (List Bool), (∀ w ∈ W, List.length w = k) →
      (W.filter (fun w => t (a,false :: w) = false ∧ t (a,true :: w) = true)).card ≤ q.eval (k+1)

/-- A column with a constant answer apart from at most one point
at each length can only rise once. Either orientation is allowed. -/
lemma singleton_patterns (t : List Bool × List Bool → Bool) (p : Polynomial ℕ)
    (pat : ∀ (a : List Bool) (n : ℕ), ∃ b : Bool,
      ∀ x y : List Bool, x.length = n → y.length = n →
        t (a,x) = b → t (a,y) = b → x = y) : PolynomialRises t p := by
  refine ⟨1,?_⟩
  intro k a _ W rows
  rw [eval_one, Finset.card_le_one]
  intro x hx y hy
  obtain ⟨hx,xf,xt⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy,yf,yt⟩ := Finset.mem_filter.mp hy
  obtain ⟨b,unique⟩ := pat a (k+1)
  have sx (i : Bool) : (i :: x).length = k+1 := by simp [rows x hx]
  have sy (i : Bool) : (i :: y).length = k+1 := by simp [rows y hy]
  cases b
  · exact (List.cons.inj (unique _ _ (sx false) (sy false) xf yf)).2
  · exact (List.cons.inj (unique _ _ (sx true) (sy true) xt yt)).2

lemma many_windows (L : DecisionProblem) (N : ℕ)
    (t : List Bool × List Bool → Bool) (p : Polynomial ℕ)
    (rare : PolynomialRises t p) (K : ℕ) :
    ∃ n : ℕ, K < n ∧ Fits t p n (splice L N) := by
  obtain ⟨q,hq⟩ := rare
  let M : Polynomial ℕ := 6*(X+1)
  obtain ⟨n,hn,hroom⟩ := room (2*(M*M*((p+2)^2+1)+2*(M+1)*q)) (K+N+1)
  cases n with
  | zero => omega
  | succ k =>
    let n := k+1
    let m := 6*(n+1)
    let z := (p.eval n+2)^2
    have cap : 2*(m*m*(z+1)+2*(m+1)*q.eval n) ≤ 2^k *2 := by
      rw [← pow_succ]
      simpa only [M,m,n,z,eval_mul,eval_add,eval_X,eval_one,eval_pow,eval_ofNat] using hroom
    obtain ⟨W,mem,size⟩ := words k
    let f : List Bool × Bool → List Bool := fun x => x.2 :: x.1
    have inj : Injective f := by
      rintro ⟨w,i⟩ ⟨v,j⟩ h
      have e : i = j ∧ w = v := List.cons.inj h
      exact Prod.ext e.2 e.1
    refine ⟨n,by unfold n; omega,match_fits (splice L N) t p n W f ?_ inj.injOn ?_ ?_⟩
    · change m*m*(z+1) ≤ 2*W.card
      omega
    · intro w hw b
      have len : (f (w,b)).length = n := by simp [f,n,(mem w).mp hw]
      have past : ¬(f (w,b)).length ≤ N := by unfold n at len; omega
      exact ⟨len,by rw [splice,if_neg past]; rfl⟩
    · intro a ha
      have few := hq k a ha W (fun w hw => (mem w).mp hw)
      apply (signed_average W m (by unfold m; omega)
        (fun w => t (a,false :: w)) (fun w => t (a,true :: w))).mpr
      refine le_trans (Nat.mul_le_mul_left _ few) (le_trans ?_ (Nat.le_add_right _ _))
      change 2*(m+1)*q.eval n ≤ W.card
      omega

/-- One NP verifier for any fixed list and every polynomial-rise request.
The polynomial bounding the rises can depend on the entire request. -/
lemma finite_plus_rare (S : List ((List Bool × List Bool → Bool) × Polynomial ℕ)) :
    ∃ G : DecisionProblem, G ∈ NP ∧
      (∀ t ∈ S, ∃ n, Fits t.1 t.2 n G) ∧
      (∀ t : List Bool × List Bool → Bool, ∀ p : Polynomial ℕ,
        PolynomialRises t p → ∀ K : ℕ, ∃ n : ℕ, K < n ∧ Fits t p n G) := by
  let task := fun i : ℕ => S[i]?.getD ((fun _ => false),0)
  obtain ⟨L,len,inc,hits⟩ := simultaneous (fun i => (task i).1) (fun i => (task i).2)
  let N := len S.length
  refine ⟨splice L N,splice_mem_NP L N,?_,many_windows L N⟩
  intro t ht
  obtain ⟨i,hi,same⟩ := List.getElem_of_mem ht
  have eq : task i = t := by simp [task,List.getElem?_eq_getElem hi,same]
  have win := fits_splice _ _ _ N L (inc.monotone hi.le) (hits i)
  change Fits (task i).1 (task i).2 (len i) _ at win
  rw [eq] at win
  exact ⟨len i,win⟩

end OMA.FiniteVerifier

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro L t matched
  obtain ⟨n,W,f,big,inj,pairs,rare⟩ := matched
  exact ⟨n,OMA.MatchedRows.match_fits L t.1 t.2 n W f big inj pairs rare⟩
