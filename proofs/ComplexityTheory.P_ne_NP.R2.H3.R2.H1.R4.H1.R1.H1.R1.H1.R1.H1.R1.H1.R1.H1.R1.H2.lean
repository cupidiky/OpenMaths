import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Reused from the historical §56 H2 proof, already checked there.
-- Only the countability portion is needed to number the NP languages.

open Computability Turing ComplexityTheory BitstringEncoding Function Polynomial

/-
Only a finite set of stack symbols can occur in any one program. Count
machines by the behavior of their finite tables, even when the types of
the unused internal symbols are not assumed finite.
-/

namespace OMA.ProgramCount

open Turing ComplexityTheory BitstringEncoding Function

noncomputable section

private def number {α : Type} (s : Finset α) (a : α) : ℕ := by
  classical
  exact if h : a ∈ s then (Fintype.equivFin s ⟨a,h⟩).val else 0

private lemma number_inj {α : Type} (s : Finset α) :
    Set.InjOn (number s) (↑s : Set α) := by
  classical
  intro a ha b hb h
  change a ∈ s at ha
  change b ∈ s at hb
  simp only [number,dif_pos ha,dif_pos hb] at h
  exact congrArg Subtype.val ((Fintype.equivFin s).injective (Fin.ext h))

private def table {α β γ : Type} (s : Finset α) (key : α → β) (out : α → γ) :
    Finset (β × γ) := by
  classical
  exact s.image (fun a => (key a, out a))

private def get {β γ : Type} [Inhabited γ] (f : Finset (β × γ)) (x : β) : γ := by
  classical
  exact if h : ∃ y, (x,y) ∈ f then h.choose else default

private lemma table_get {α β γ : Type} [Inhabited γ] {s : Finset α}
    {key : α → β} (out : α → γ) {a : α} (ha : a ∈ s)
    (inj : Set.InjOn key (↑s : Set α)) : get (table s key out) (key a) = out a := by
  classical
  have mem : ∃ y, (key a,y) ∈ table s key out :=
    ⟨out a,Finset.mem_image.mpr ⟨a,ha,rfl⟩⟩
  simp only [get,dif_pos mem]
  obtain ⟨b,hb,eq⟩ := Finset.mem_image.mp mem.choose_spec
  have same := inj hb ha (congrArg Prod.fst eq)
  exact (congrArg Prod.snd eq).symm.trans (congrArg out same)

private inductive Op where
  | halt
  | jump (f : Finset (ℕ × ℕ))
  | setVar (f : Finset (ℕ × ℕ)) (q : Op)
  | fork (f : Finset (ℕ × Bool)) (p q : Op)
  | push (k : ℕ) (f : Finset (ℕ × ℕ)) (q : Op)
  | read (k : ℕ) (pop : Bool) (f : Finset ((ℕ × Option ℕ) × ℕ)) (q : Op)
  deriving Countable, Inhabited

private abbrev Mem := ℕ → List ℕ
private abbrev State := Option ℕ × ℕ × Mem

private def runOp : Op → ℕ → Mem → State
  | .halt, s, z => (none,s,z)
  | .jump f, s, z => (some (get f s),s,z)
  | .setVar f q, s, z => runOp q (get f s) z
  | .fork f p q, s, z => cond (get f s) (runOp p s z) (runOp q s z)
  | .push k f q, s, z => runOp q s (update z k (get f s :: z k))
  | .read k pop f q, s, z =>
    runOp q (get f (s,(z k).head?)) (if pop then update z k (z k).tail else z)

private def pushed {K Λ σ : Type} [Fintype σ] {Γ : K → Type} (k : K) :
    TM2.Stmt Γ Λ σ → Finset (Γ k)
  | .halt | .goto _ => ∅
  | .push i f q => by
    classical
    exact (if h : i = k then Finset.univ.image (fun s => h ▸ f s) else ∅) ∪ pushed k q
  | .load _ q | .peek _ _ q | .pop _ _ q => pushed k q
  | .branch _ p q => by classical exact pushed k p ∪ pushed k q

private abbrev Aux := TM2ComputableAux Bool Bool

private def symbols (a : Aux) (k : a.tm.K) : Finset (a.tm.Γ k) := by
  classical
  letI := a.tm.ΛFin
  letI := a.tm.σFin
  exact (Finset.univ.biUnion (fun l => pushed k (a.tm.m l))) ∪
    (if h : a.tm.k₀ = k then Finset.univ.image (fun b => h ▸ a.inputAlphabet.symm b) else ∅) ∪
    (if h : a.tm.k₁ = k then Finset.univ.image (fun b => h ▸ a.outputAlphabet.symm b) else ∅)

private def key (a : Aux) : a.tm.K → ℕ := number (@Finset.univ _ a.tm.kFin)
private def tag (a : Aux) : a.tm.Λ → ℕ := number (@Finset.univ _ a.tm.ΛFin)
private def varNo (a : Aux) : a.tm.σ → ℕ := number (@Finset.univ _ a.tm.σFin)
private def sym (a : Aux) (k : a.tm.K) := number (symbols a k)

private lemma key_inj (a : Aux) : Injective (key a) := by
  let _ := a.tm.kFin
  intro x y h
  exact number_inj Finset.univ (Finset.mem_univ x) (Finset.mem_univ y) h

private def readKeys (a : Aux) (k : a.tm.K) :
    Finset (a.tm.σ × Option (a.tm.Γ k)) :=
  (@Finset.univ _ a.tm.σFin) ×ˢ (symbols a k).insertNone

private def readKey (a : Aux) (k : a.tm.K) (p : a.tm.σ × Option (a.tm.Γ k)) :=
  (varNo a p.1,p.2.map (sym a k))

private lemma read_inj (a : Aux) (k : a.tm.K) :
    Set.InjOn (readKey a k) (↑(readKeys a k) : Set _) := by
  let _ := a.tm.σFin
  rintro ⟨s,o⟩ h ⟨t,p⟩ h' eq
  have h1 : varNo a s = varNo a t := congrArg Prod.fst eq
  have h2 : o.map (sym a k) = p.map (sym a k) := congrArg Prod.snd eq
  refine Prod.ext (number_inj Finset.univ (Finset.mem_univ s) (Finset.mem_univ t) h1) ?_
  change o = p
  have ho : o ∈ (symbols a k).insertNone := (Finset.mem_product.mp h).2
  have hp : p ∈ (symbols a k).insertNone := (Finset.mem_product.mp h').2
  cases o <;> cases p <;> simp at ho hp h2 ⊢
  exact number_inj _ ho hp h2

private def encode (a : Aux) : TM2.Stmt a.tm.Γ a.tm.Λ a.tm.σ → Op
  | .halt => .halt
  | .goto f => .jump (table (@Finset.univ _ a.tm.σFin) (varNo a) (tag a ∘ f))
  | .load f q => .setVar (table (@Finset.univ _ a.tm.σFin) (varNo a) (varNo a ∘ f)) (encode a q)
  | .branch f p q => .fork (table (@Finset.univ _ a.tm.σFin) (varNo a) f) (encode a p) (encode a q)
  | .push k f q => .push (key a k) (table (@Finset.univ _ a.tm.σFin) (varNo a)
      (sym a k ∘ f)) (encode a q)
  | .peek k f q => .read (key a k) false (table (readKeys a k) (readKey a k)
      (fun p => varNo a (f p.1 p.2))) (encode a q)
  | .pop k f q => .read (key a k) true (table (readKeys a k) (readKey a k)
      (fun p => varNo a (f p.1 p.2))) (encode a q)

private abbrev Stacks (a : Aux) := ∀ k, List (a.tm.Γ k)

private def MatchStack (a : Aux) (S : Stacks a) (z : Mem) : Prop :=
  ∀ k, (∀ x ∈ S k, x ∈ symbols a k) ∧ z (key a k) = (S k).map (sym a k)

private def Matches (a : Aux) (c : a.tm.Cfg) (r : State) : Prop :=
  r.1 = c.l.map (tag a) ∧ r.2.1 = varNo a c.var ∧ MatchStack a c.stk r.2.2

private lemma write_stack {a : Aux} {S : Stacks a} {z : Mem} (corr : MatchStack a S z)
    (k : a.tm.K) (ys : List (a.tm.Γ k)) (valid : ∀ y ∈ ys, y ∈ symbols a k) :
    MatchStack a (update S k ys) (update z (key a k) (ys.map (sym a k))) := by
  intro j
  by_cases h : j = k
  · subst j
    rw [update_self,update_self]
    exact ⟨valid,rfl⟩
  · have h' : key a j ≠ key a k := fun heq => h (key_inj a heq)
    rw [update_of_ne h,update_of_ne h']
    exact corr j

private lemma read_ok {a : Aux} {S : Stacks a} {z : Mem} (corr : MatchStack a S z)
    (k : a.tm.K) (s : a.tm.σ) (f : a.tm.σ → Option (a.tm.Γ k) → a.tm.σ) :
    get (table (readKeys a k) (readKey a k) (fun p => varNo a (f p.1 p.2)))
      (varNo a s,(z (key a k)).head?) = varNo a (f s (S k).head?) := by
  let _ := a.tm.σFin
  have valid : (s,(S k).head?) ∈ readKeys a k := by
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _,?_⟩
    have h := (corr k).1
    cases eq : S k with
    | nil => simp
    | cons b bs =>
      have hb : b ∈ symbols a k := h b (by rw [eq]; simp)
      simpa using hb
  rw [(corr k).2,List.head?_map]
  exact table_get _ valid (read_inj a k)

private lemma fetch (a : Aux) {β : Type} [Inhabited β] (f : a.tm.σ → β) (s : a.tm.σ) :
    get (table (@Finset.univ _ a.tm.σFin) (varNo a) f) (varNo a s) = f s := by
  let _ := a.tm.σFin
  exact table_get f (Finset.mem_univ s) (number_inj Finset.univ)

private lemma simulate (a : Aux) (q : TM2.Stmt a.tm.Γ a.tm.Λ a.tm.σ)
    (s : a.tm.σ) (S : Stacks a) (z : Mem)
    (safe : ∀ k, @pushed _ _ _ a.tm.σFin _ k q ⊆ symbols a k)
    (corr : MatchStack a S z) :
    Matches a (TM2.stepAux q s S) (runOp (encode a q) (varNo a s) z) := by
  classical
  let _ := a.tm.σFin
  induction q generalizing s S z with
  | halt => exact ⟨rfl,rfl,corr⟩
  | goto f =>
    rw [encode,runOp,fetch]
    exact ⟨rfl,rfl,corr⟩
  | load f q ih =>
    rw [encode,runOp,fetch,TM2.stepAux]
    exact ih _ _ _ safe corr
  | branch f p q ip iq =>
    rw [encode,runOp,fetch,TM2.stepAux]
    cases h : f s with
    | false => exact iq s S z (fun k => (Finset.subset_union_right.trans (safe k))) corr
    | true => exact ip s S z (fun k => (Finset.subset_union_left.trans (safe k))) corr
  | push k f q ih =>
    rw [encode,runOp,fetch,TM2.stepAux,(corr k).2]
    have mem : f s ∈ symbols a k := by
      apply safe k
      simp only [pushed]
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩))
    have sub (j) : pushed j q ⊆ symbols a j := by
      have h := safe j
      rw [pushed] at h
      exact Finset.subset_union_right.trans h
    exact ih _ _ _ sub (write_stack corr k (f s :: S k)
      (List.forall_mem_cons.mpr ⟨mem,(corr k).1⟩))
  | peek k f q ih =>
    rw [encode,runOp,read_ok corr,TM2.stepAux]
    exact ih _ _ _ safe corr
  | pop k f q ih =>
    have tm : ((S k).map (sym a k)).tail = (S k).tail.map (sym a k) := by
      cases S k <;> rfl
    rw [encode,runOp,read_ok corr,TM2.stepAux,if_pos rfl,(corr k).2,tm]
    exact ih _ _ _ safe (write_stack corr k _ (fun y hy => (corr k).1 y (List.mem_of_mem_tail hy)))

private structure Program where
  main : ℕ
  start : ℕ
  input : ℕ
  output : ℕ
  noBit : ℕ
  yesBit : ℕ
  yesOut : ℕ
  body : Finset (ℕ × Op)
  deriving Countable

private def compile (a : Aux) : Program where
  main := tag a a.tm.main
  start := varNo a a.tm.initialState
  input := key a a.tm.k₀
  output := key a a.tm.k₁
  noBit := sym a a.tm.k₀ (a.inputAlphabet.symm false)
  yesBit := sym a a.tm.k₀ (a.inputAlphabet.symm true)
  yesOut := sym a a.tm.k₁ (a.outputAlphabet.symm true)
  body := table (@Finset.univ _ a.tm.ΛFin) (tag a) (fun l => encode a (a.tm.m l))

private def next (p : Program) (r : State) : State :=
  match r.1 with
  | none => r
  | some l => runOp (get p.body l) r.2.1 r.2.2

private lemma tick (a : Aux) {c d : a.tm.Cfg} {r : State}
    (hr : Matches a c r) (h : a.tm.step c = some d) :
    Matches a d (next (compile a) r) := by
  classical
  let _ := a.tm.σFin
  let _ := a.tm.ΛFin
  rcases c with ⟨_ | l,s,S⟩
  · cases h
  have hd : TM2.stepAux (a.tm.m l) s S = d := Option.some.inj h
  subst d
  obtain ⟨label,state,corr⟩ := hr
  change r.1 = some (tag a l) at label
  have fetchBody : get (compile a).body (tag a l) = encode a (a.tm.m l) :=
    table_get _ (Finset.mem_univ l) (number_inj Finset.univ)
  unfold next
  rw [label]
  simp only [fetchBody,state]
  refine simulate a _ _ _ _ ?_ corr
  intro k x hx
  apply Finset.mem_union.mpr
  apply Or.inl
  apply Finset.mem_union.mpr
  exact Or.inl (Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,hx⟩)

private lemma follow (a : Aux) (k : ℕ) {c d : a.tm.Cfg} {r : State}
    (hr : Matches a c r)
    (h : (flip bind a.tm.step)^[k] (some c) = some d) :
    Matches a d ((next (compile a))^[k] r) := by
  induction k generalizing c r with
  | zero =>
    have eq : c = d := Option.some.inj h
    exact eq ▸ hr
  | succ k ih =>
    rw [iterate_succ_apply] at h ⊢
    change (flip bind a.tm.step)^[k] (a.tm.step c) = some d at h
    cases e : a.tm.step c with
    | none =>
      rw [e,iterate_fixed (show flip bind a.tm.step none = none from rfl)] at h
      contradiction
    | some c' =>
      rw [e] at h
      exact ih (tick a hr e) h

private def startCode (p : Program) (w : List Bool) : State :=
  (some p.main,p.start,
    fun k => if k = p.input then w.map (fun b => if b then p.yesBit else p.noBit) else [])

private lemma start_match (a : Aux) (w : List Bool) :
    Matches a (initList a.tm (w.map a.inputAlphabet.symm)) (startCode (compile a) w) := by
  classical
  refine ⟨rfl,rfl,?_⟩
  intro k
  by_cases same : k = a.tm.k₀
  · subst k
    have inp (b : Bool) : a.inputAlphabet.symm b ∈ symbols a a.tm.k₀ := by
      simp only [symbols]
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inr (Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩))))
    have eq : (initList a.tm (w.map a.inputAlphabet.symm)).stk a.tm.k₀ =
        w.map a.inputAlphabet.symm := by simp [initList]
    rw [eq]
    constructor
    · intro x hx
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
      exact inp b
    · simp only [startCode,compile,List.map_map]
      apply List.map_congr_left
      intro b _
      cases b <;> rfl
  · have ne : key a k ≠ key a a.tm.k₀ := fun h => same (key_inj a h)
    simp [initList,same,startCode,compile,ne]

private def saysYes (p : Program) (w : List Bool) : Prop :=
  ∃ k : ℕ, let r := (next p)^[k] (startCode p w)
           r.1 = none ∧ r.2.2 p.output = [p.yesOut]

private lemma stops_equal (p : Program) (r : State) (i j : ℕ)
    (hi : ((next p)^[i] r).1 = none) (hj : ((next p)^[j] r).1 = none) :
    (next p)^[i] r = (next p)^[j] r := by
  have still (z : State) (h : z.1 = none) : next p z = z := by simp [next,h]
  calc
    _ = (next p)^[j+i] r := by rw [iterate_add_apply,iterate_fixed (still _ hi)]
    _ = _ := by rw [Nat.add_comm,iterate_add_apply,iterate_fixed (still _ hj)]

private lemma correct (a : Aux) (w : List Bool) (b : Bool)
    (h : TM2Outputs a.tm (w.map a.inputAlphabet.symm)
      (some [a.outputAlphabet.symm b])) : saysYes (compile a) w ↔ b = true := by
  classical
  have final := follow a h.steps (d := haltList a.tm [a.outputAlphabet.symm b])
    (start_match a w) h.evals_in_steps
  let r := startCode (compile a) w
  let z := (next (compile a))^[h.steps] r
  have stop : z.1 = none := final.1
  have out : z.2.2 (compile a).output =
      [sym a a.tm.k₁ (a.outputAlphabet.symm b)] := by
    have eq := (final.2.2 a.tm.k₁).2
    simp only [haltList] at eq
    exact eq
  constructor
  · rintro ⟨k,done,yes⟩
    have same := stops_equal (compile a) r k h.steps done stop
    have right : z.2.2 (compile a).output = [(compile a).yesOut] :=
      (congrArg (fun u : State => u.2.2 (compile a).output) same).symm.trans yes
    have member (v : Bool) : a.outputAlphabet.symm v ∈ symbols a a.tm.k₁ := by
      simp only [symbols]
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩))
    have eq := (List.cons.inj (out.symm.trans right)).1
    exact a.outputAlphabet.symm.injective (number_inj _ (member b) (member true) eq)
  · rintro rfl
    exact ⟨h.steps,stop,out⟩

abbrev Test := List Bool × List Bool → Bool

lemma countTests : Countable {f : Test // IsPolyTime f} := by
  classical
  have cover (t : {f : Test // IsPolyTime f}) :
      ∃ p : Program, ∀ x, saysYes p (bitEncode x) ↔ t.val x = true := by
    obtain ⟨f,⟨h⟩⟩ := t
    let g := h.toTM2ComputableInTime.toTM2Computable
    refine ⟨compile g.toTM2ComputableAux,?_⟩
    intro x
    exact correct g.toTM2ComputableAux (bitEncode x) (f x) (g.outputsFun x)
  choose code spec using cover
  have inj : Injective code := by
    intro s t eq
    apply Subtype.ext
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [← spec s x,← spec t x,eq]
  exact inj.countable

lemma countPolys : Countable (Polynomial ℕ) := by
  classical
  let fields := fun (p : Polynomial ℕ) => p.support.image (fun i => (i,p.coeff i))
  have reflect (p q : Polynomial ℕ) (eq : fields p = fields q) (i : ℕ) (h : p.coeff i ≠ 0) :
      p.coeff i = q.coeff i := by
    have mem : (i,p.coeff i) ∈ fields p :=
      Finset.mem_image.mpr ⟨i,Polynomial.mem_support_iff.mpr h,rfl⟩
    rw [eq] at mem
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp mem
    have e : j = i := congrArg Prod.fst hj
    subst j
    exact (congrArg Prod.snd hj).symm
  have inj : Injective fields := by
    intro p q h
    apply Polynomial.ext
    intro i
    by_cases hp : p.coeff i = 0
    · by_cases hq : q.coeff i = 0
      · exact hp.trans hq.symm
      exact (reflect q p h.symm i hq).symm
    exact reflect p q h i hp
  exact inj.countable

lemma countNP : Countable {L : DecisionProblem // L ∈ NP} := by
  let _ := countTests
  let _ := countPolys
  let Desc := {f : Test // IsPolyTime f} × Polynomial ℕ
  have pick (L : {L : DecisionProblem // L ∈ NP}) :
      ∃ d : Desc, ∀ x, L.val x ↔ ∃ w : List Bool, w.length ≤ d.2.eval x.length ∧ d.1.val (x,w) := by
    obtain ⟨q,R,h,ok⟩ := L.property
    exact ⟨(⟨R,h⟩,q),ok⟩
  choose desc correct using pick
  have inj : Injective desc := by
    intro L G eq
    apply Subtype.ext
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [correct L,correct G,eq]
  exact inj.countable

end

end OMA.ProgramCount

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  OMA.ProgramCount.countNP
