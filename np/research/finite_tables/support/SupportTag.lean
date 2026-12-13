import SupportMinimum
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace TableSupport
open NPFormal FiniteDomainTables FiniteRegions

open TableLabels
open ClauseTables (measure Size oneCost)

variable (p : Instance)

def lift (t : Table p.n) : Table (p.n+1) := ⟨t.scope.map Fin.castSucc,t.tuples⟩
def extra : Instance where
  n := p.n+1
  domain := Fin.lastCases [0,1] p.domain
  domain_unique i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simpa using p.domain_unique j
  tables := p.tables.map (lift p)

theorem liftNorm (norm : HiddenTableLayout.Normalized p) : HiddenTableLayout.Normalized (extra p) := by
  intro t ht
  obtain ⟨a,seen,rfl⟩ := List.mem_map.mp ht
  obtain ⟨nd,rows,shape⟩ := norm a seen
  exact ⟨nd.map _ (fun x y ne h => ne (Fin.ext (congrArg (@Fin.val (p.n+1)) h))),rows,
    fun x hx => (shape x hx).trans (List.length_map _).symm⟩

theorem liftBinary (cap : TableEndpoints.Binary p) : TableEndpoints.Binary (extra p) := by
  intro t ht
  obtain ⟨a,seen,rfl⟩ := List.mem_map.mp ht
  exact Nat.le_trans (Nat.le_of_eq (List.length_map _)) (cap a seen)

theorem liftTyped (well : WellTyped p) : WellTyped (extra p) := by
  intro t ht x hx
  obtain ⟨a,seen,rfl⟩ := List.mem_map.mp ht
  have ok := well a seen x hx
  have len : x.length=(lift p a).scope.length := ok.shape.trans (List.length_map _).symm
  refine ⟨len,fun j => ?_⟩
  let k : Fin a.scope.length := ⟨j.val,by
    have lt : j.val<(a.scope.map Fin.castSucc).length := j.isLt
    rwa [List.length_map] at lt⟩
  have eq : (lift p a).scope.get j=(a.scope.get k).castSucc := by
    exact List.getElem_map (i:=j.val) (l:=a.scope) (h:=j.isLt) Fin.castSucc
  change x[j.val]'(len.symm ▸ j.isLt) ∈ (extra p).domain ((lift p a).scope.get j)
  rw [eq]
  simpa only [extra,Fin.lastCases_castSucc] using ok.member k

def untag (w : Fin (p.n+1) → Nat) (i : Fin p.n) := w i.castSucc
theorem tagValid (w : Fin (p.n+1) → Nat) :
    problem.valid (extra p) w ↔ problem.valid p (untag p w) ∧ w (Fin.last p.n)<2 := by
  have proj (a : Table p.n) : (lift p a).scope.map w=a.scope.map (untag p w) := by
    simp [lift,List.map_map,Function.comp_def,untag]
  constructor
  · rintro ⟨domains,tables⟩
    refine ⟨⟨fun i => ?_,fun t ht => ?_⟩,?_⟩
    · have h : w i.castSucc∈(extra p).domain i.castSucc := domains _
      simpa [extra,untag] using h
    · rw [← proj]
      exact tables _ (List.mem_map.mpr ⟨t,ht,rfl⟩)
    · have h : w (Fin.last p.n)∈(extra p).domain (Fin.last p.n) := domains _
      simp [extra] at h
      omega
  · rintro ⟨⟨domains,tables⟩,lt⟩
    constructor
    · change ∀ i : Fin (p.n+1), w i∈(extra p).domain i
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [extra]; omega
      · simpa [extra,untag] using domains j
    · intro t ht
      obtain ⟨a,seen,rfl⟩ := List.mem_map.mp ht
      exact (proj a).symm ▸ tables a seen

def tagMap : WitnessEquiv (Solutions problem (extra p)) (Solutions problem p × Fin 2) where
  encode w :=
    let ok := (tagValid p w.val).mp w.property
    (⟨untag p w.val,ok.1⟩,⟨w.val (Fin.last p.n),ok.2⟩)
  decode x := ⟨Fin.lastCases x.2.val x.1.val,by
    apply (tagValid p _).mpr
    have eq : untag p (Fin.lastCases x.2.val x.1.val)=x.1.val := by
      funext i
      exact Fin.lastCases_castSucc (motive:=fun _ => Nat) (last:=x.2.val) (cast:=x.1.val) i
    rw [eq]
    exact ⟨x.1.property,Nat.lt_of_le_of_lt (Nat.le_of_eq (Fin.lastCases_last (motive:=fun _ => Nat)
      (last:=x.2.val) (cast:=x.1.val))) x.2.isLt⟩⟩
  decode_encode w := by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [untag]
  encode_decode x := by
    apply Prod.ext
    · apply Subtype.ext; funext i
      exact Fin.lastCases_castSucc (motive:=fun _ => Nat) (last:=x.2.val) (cast:=x.1.val) i
    · apply Fin.ext
      exact Fin.lastCases_last (motive:=fun _ => Nat) (last:=x.2.val) (cast:=x.1.val)

def together (v w : Size) : Size :=
  ⟨v.vars+w.vars,v.domain+w.domain,v.constraints+w.constraints,
    v.incidence+w.incidence,v.tuples+w.tuples,v.cells+w.cells⟩

theorem paid : measure (extra p)=together (measure p) ⟨1,2,0,0,0,0⟩ := by
  simp [ClauseTables.measure,extra,together,lift,List.finRange_succ_last,List.map_map,
    Function.comp_def,List.sum_append_nat]

/-- Every auxiliary space with even two distinct valid assignments
    requires a variable with at least two domain values. -/
theorem twoChoices (x y : Solutions problem p) (ne : x≠y) :
    1≤(measure p).vars ∧ 2≤(measure p).domain := by
  have diff : ∃ i,x.val i≠y.val i := by
    apply Classical.byContradiction
    intro no
    exact ne (Subtype.ext (funext fun i => Classical.byContradiction fun d => no ⟨i,d⟩))
  obtain ⟨i,h⟩ := diff
  have nd : [x.val i,y.val i].Nodup := by simp [h]
  have low := nd.length_le_of_subset (l₂:=p.domain i) (by
    intro z hz
    simp at hz
    rcases hz with rfl|rfl
    · exact x.property.1 _
    · exact y.property.1 _)
  exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt,
    Nat.le_trans low (oneCost (List.finRange p.n) (fun v => (p.domain v).length) i (List.mem_finRange _))⟩

theorem strictMinimum (norm : HiddenTableLayout.Normalized p) (d : Fin p.n → List Nat)
    (kept : ∀ i,dom p (live p) i ⊆ d i)
    (ts : Tests p) (ok : ∀ i,Faithful p i (ts i)) (ad : ∀ i,Admissible p i (ts i))
    (tag : Instance) (x y : Solutions problem tag) (ne : x≠y) :
    (measure (extra (output p))).le (together (bill p d ts) (measure tag)) := by
  have main := minimum p norm d kept ts ok ad
  have aux := twoChoices tag x y ne
  rw [paid]
  simp only [Size.le,together] at *
  omega

end TableSupport
