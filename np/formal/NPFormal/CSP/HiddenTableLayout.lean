import NPFormal.CSP.HiddenTableCodec
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.HiddenTableLayout
open FiniteDomainTables HiddenTableCodec

def Normalized (p : Instance) : Prop :=
  ∀ t∈p.tables,t.scope.Nodup ∧ t.tuples.Nodup ∧ ∀ row∈t.tuples,row.length=t.scope.length

def small (p : Instance) : List (Table p.n) := p.tables.filter (fun t => t.scope.length≤2)

def wide (p : Instance) : List (Table p.n) := p.tables.filter (fun t => 2<t.scope.length)

abbrev Hidden (p : Instance) := Fin (wide p).length

def wideTable (p : Instance) (i : Hidden p) : Table p.n := (wide p).get i

theorem original (p : Instance) (i : Hidden p) : wideTable p i∈p.tables :=
  (List.mem_filter.mp (List.get_mem (wide p) i)).1

def retainedId (p : Instance) (i : Fin p.n) : Fin (p.n+(wide p).length) :=
  i.castAdd (wide p).length

def hiddenId (p : Instance) (i : Hidden p) : Fin (p.n+(wide p).length) := i.natAdd p.n

def rowCodes {n : Nat} (t : Table n) : List Nat := List.range t.tuples.length

def domain (p : Instance) : Fin (p.n+(wide p).length) → List Nat :=
  Fin.addCases p.domain (fun i => rowCodes (wideTable p i))

theorem retained_domain (p : Instance) (i : Fin p.n) : domain p (retainedId p i)=p.domain i := by
  simp [domain,retainedId]

theorem hidden_domain (p : Instance) (i : Hidden p) : domain p (hiddenId p i)=rowCodes (wideTable p i) := by
  simp [domain,hiddenId,Fin.addCases_right]

theorem domain_nodup (p : Instance) (i : Fin (p.n+(wide p).length)) : (domain p i).Nodup := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · change (domain p (retainedId p a)).Nodup
    rw [retained_domain]
    exact p.domain_unique a
  · change (domain p (hiddenId p b)).Nodup
    rw [hidden_domain]
    exact List.nodup_range

def liftTable (p : Instance) (t : Table p.n) : Table (p.n+(wide p).length) :=
  ⟨t.scope.map (retainedId p),t.tuples⟩

def columnTable (p : Instance) (i : Hidden p) (j : Fin (wideTable p i).scope.length) :
    Table (p.n+(wide p).length) :=
  ⟨[retainedId p ((wideTable p i).scope.get j),hiddenId p i],
    (tuplesAt (wideTable p i) j).map (fun pair => [pair.1,pair.2])⟩

def columns (p : Instance) (i : Hidden p) : List (Table (p.n+(wide p).length)) :=
  (List.finRange (wideTable p i).scope.length).map (columnTable p i)

/-- Short tables precede emitted wide tables. The two groups retain their
    original order. The witness semantics are invariant under this grouping. -/
def output (p : Instance) : Instance :=
  ⟨p.n+(wide p).length,domain p,domain_nodup p,
    (small p).map (liftTable p) ++ (List.finRange (wide p).length).flatMap (columns p)⟩

def project (p : Instance) (w : Fin (output p).n → Nat) : Fin p.n → Nat :=
  fun i => w (retainedId p i)

theorem kept_values (p : Instance) (w : Fin (output p).n → Nat) (t : Table p.n) :
    (liftTable p t).scope.map w=t.scope.map (project p w) := by
  change (t.scope.map (retainedId p)).map w=t.scope.map (w ∘ retainedId p)
  exact List.map_map

theorem column_truth (p : Instance) (w : Fin (output p).n → Nat) (i : Hidden p)
    (j : Fin (wideTable p i).scope.length) :
    (columnTable p i j).scope.map w∈(columnTable p i j).tuples ↔
    (project p w ((wideTable p i).scope.get j),w (hiddenId p i))∈tuplesAt (wideTable p i) j := by
  constructor
  · intro included
    obtain ⟨⟨a,b⟩,seen,identical⟩ := List.mem_map.mp included
    change [a,b]=[project p w ((wideTable p i).scope.get j),w (hiddenId p i)] at identical
    have values := List.cons.inj identical
    have tagEqual := (List.cons.inj values.2).1
    rwa [← values.1,← tagEqual]
  · intro good
    exact List.mem_map.mpr ⟨_,good,rfl⟩

theorem small_member (p : Instance) (t : Table p.n) (included : t∈small p) :
    liftTable p t∈(output p).tables :=
  List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨t,included,rfl⟩))

theorem column_member (p : Instance) (i : Hidden p) (j : Fin (wideTable p i).scope.length) :
    columnTable p i j∈(output p).tables := List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
      ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩⟩))

def tag (p : Instance) (w : Solutions problem (output p)) (i : Hidden p) : Fin (wideTable p i).tuples.length :=
  ⟨w.val (hiddenId p i),by
    have inDomain := w.property.1 (hiddenId p i)
    change w.val (hiddenId p i)∈domain p (hiddenId p i) at inDomain
    rw [hidden_domain] at inDomain
    exact List.mem_range.mp inDomain⟩

theorem tag_row (p : Instance) (normalized : Normalized p) (w : Solutions problem (output p))
    (i : Hidden p) : (wideTable p i).tuples.get (tag p w i)=(wideTable p i).scope.map (project p w.val) := by
  apply (constraint_iff (wideTable p i) (normalized _ (original p i)).2.2 _ _).mp
  intro j
  exact (column_truth p w.val i j).mp (w.property.2 _ (column_member p i j))

def decode (p : Instance) (normalized : Normalized p) (w : Solutions problem (output p)) :
    Solutions problem p := ⟨project p w.val,by
  constructor
  · intro i
    have inDomain := w.property.1 (retainedId p i)
    change w.val (retainedId p i)∈domain p (retainedId p i) at inDomain
    rw [retained_domain] at inDomain
    exact inDomain
  · intro t seen
    by_cases short : t.scope.length≤2
    · have found := w.property.2 _ (small_member p t (List.mem_filter.mpr ⟨seen,by simpa using short⟩))
      change (liftTable p t).scope.map w.val∈t.tuples at found
      exact (kept_values p w.val t) ▸ found
    · have present : t∈wide p := List.mem_filter.mpr ⟨seen,by simpa using (Nat.lt_of_not_ge short)⟩
      obtain ⟨i,eq⟩ := List.get_of_mem present
      change wideTable p i=t at eq
      have member : (wideTable p i).scope.map (project p w.val)∈(wideTable p i).tuples :=
        tag_row p normalized w i ▸ List.get_mem _ _
      rwa [eq] at member⟩

def rowIndex (p : Instance) (w : Solutions problem p) (i : Hidden p) : Fin (wideTable p i).tuples.length :=
  let present := w.property.2 _ (original p i)
  ⟨(wideTable p i).tuples.idxOf ((wideTable p i).scope.map w.val),List.idxOf_lt_length_of_mem present⟩

def liftWord (p : Instance) (w : Solutions problem p) : Fin (output p).n → Nat :=
  Fin.addCases w.val (fun i => (rowIndex p w i).val)

theorem lift_keep (p : Instance) (w : Solutions problem p) (i : Fin p.n) :
    liftWord p w (retainedId p i)=w.val i :=
  Fin.addCases_left (motive:=fun _ => Nat) i

theorem lift_hidden (p : Instance) (w : Solutions problem p) (i : Hidden p) :
    liftWord p w (hiddenId p i)=(rowIndex p w i).val :=
  Fin.addCases_right (motive:=fun _ => Nat) i

theorem project_lift (p : Instance) (w : Solutions problem p) : project p (liftWord p w)=w.val :=
  funext (lift_keep p w)

def encode (p : Instance) (normalized : Normalized p) (w : Solutions problem p) :
    Solutions problem (output p) := ⟨liftWord p w,by
  constructor
  · intro i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · change liftWord p w (retainedId p a)∈domain p (retainedId p a)
      rw [lift_keep,retained_domain]
      exact w.property.1 a
    · change liftWord p w (hiddenId p b)∈domain p (hiddenId p b)
      rw [lift_hidden,hidden_domain]
      exact List.mem_range.mpr (rowIndex p w b).isLt
  · intro t seen
    rcases List.mem_append.mp seen with direct|columnsSeen
    · obtain ⟨entry,member,rfl⟩ := List.mem_map.mp direct
      have includes := (List.mem_filter.mp member).1
      change (liftTable p entry).scope.map (liftWord p w)∈entry.tuples
      rw [kept_values,project_lift]
      exact w.property.2 _ includes
    · obtain ⟨i,_,entry⟩ := List.mem_flatMap.mp columnsSeen
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp entry
      apply (column_truth p (liftWord p w) i j).mpr
      rw [project_lift,lift_hidden]
      have word : (wideTable p i).tuples.get (rowIndex p w i)=(wideTable p i).scope.map w.val :=
        List.getElem_idxOf (rowIndex p w i).isLt
      exact ((constraint_iff (wideTable p i) (normalized _ (original p i)).2.2 _ _).mpr word) j⟩

def witnesses (p : Instance) (normalized : Normalized p) :
    WitnessEquiv (Solutions problem p) (Solutions problem (output p)) where
  encode := encode p normalized
  decode := decode p normalized
  decode_encode w := Subtype.ext (project_lift p w)
  encode_decode w := by
    apply Subtype.ext
    funext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · exact lift_keep p (decode p normalized w) a
    · change liftWord p (decode p normalized w) (hiddenId p b)=w.val (hiddenId p b)
      rw [lift_hidden]
      change (wideTable p b).tuples.idxOf ((wideTable p b).scope.map (project p w.val))=(tag p w b).val
      rw [← tag_row p normalized w b]
      exact (normalized _ (original p b)).2.1.idxOf_getElem (tag p w b).val (tag p w b).isLt

def sourceProblem : Problem where
  Instance := {p : Instance // Normalized p}
  Witness p := problem.Witness p.val
  valid p w := problem.valid p.val w

def reduction : ParsimoniousReduction sourceProblem problem where
  map p := output p.val
  witnesses p := witnesses p.val p.property

theorem binary_width (p : Instance) : ∀ t∈(output p).tables,t.scope.length≤2 := by
  intro t present
  rcases List.mem_append.mp present with kept|changed
  · obtain ⟨entry,found,rfl⟩ := List.mem_map.mp kept
    have short := (List.mem_filter.mp found).2
    change (entry.scope.map (retainedId p)).length≤2
    rw [List.length_map]
    exact of_decide_eq_true short
  · obtain ⟨i,_,found⟩ := List.mem_flatMap.mp changed
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp found
    exact Nat.le_refl 2

theorem column_tuple_count (p : Instance) (normalized : Normalized p) (i : Hidden p)
    (j : Fin (wideTable p i).scope.length) :
    (columnTable p i j).tuples.length=(wideTable p i).tuples.length := by
  change ((tuplesAt (wideTable p i) j).map (fun pair => [pair.1,pair.2])).length=_
  rw [List.length_map]
  exact tuplesAt_length _ (normalized _ (original p i)).2.2 j

theorem emitted_normalized (p : Instance) (normalized : Normalized p) : Normalized (output p) := by
  intro t present
  rcases List.mem_append.mp present with kept|changed
  · obtain ⟨entry,found,rfl⟩ := List.mem_map.mp kept
    obtain ⟨scopeDistinct,tupleDistinct,shape⟩ := normalized entry (List.mem_filter.mp found).1
    refine ⟨scopeDistinct.map _ (fun a b ne same => ne (Fin.ext
      (congrArg (fun f : Fin (p.n+(wide p).length) => f.val) same))),
      tupleDistinct,?_⟩
    intro row member
    change row.length=(entry.scope.map (retainedId p)).length
    rw [List.length_map]
    exact shape row member
  · obtain ⟨i,_,found⟩ := List.mem_flatMap.mp changed
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp found
    have distinctIds : retainedId p ((wideTable p i).scope.get j)≠hiddenId p i := by
      intro eq
      have value := congrArg Fin.val eq
      change ((wideTable p i).scope.get j).val=p.n+i.val at value
      have bounded := ((wideTable p i).scope.get j).isLt
      omega
    refine ⟨?_,?_,?_⟩
    · change [retainedId p ((wideTable p i).scope.get j),hiddenId p i].Nodup
      simpa only [List.nodup_cons,List.mem_singleton,List.not_mem_nil,List.nodup_nil,
        not_false_eq_true,and_true] using distinctIds
    · change ((tuplesAt (wideTable p i) j).map (fun pair => [pair.1,pair.2])).Nodup
      rw [tuplesAt_layout _ (normalized _ (original p i)).2.2]
      let pairs := fun (a : Fin (wideTable p i).tuples.length) =>
        (valueAt (wideTable p i) (normalized _ (original p i)).2.2 j a,a.val)
      have distinctPairs : ((List.finRange (wideTable p i).tuples.length).map pairs).Nodup :=
        (List.nodup_finRange _).map pairs
          (fun a b different equal => different (Fin.ext (congrArg (fun t : Nat × Nat => t.2) equal)))
      exact distinctPairs.map _ (by
        intro a b different equal
        have parts := List.cons.inj equal
        exact different (Prod.ext parts.1 (List.cons.inj parts.2).1))
    · intro row seen
      obtain ⟨pair,_,rfl⟩ := List.mem_map.mp seen
      rfl

theorem parameters (p : Instance) :
    (output p).n=p.n+(wide p).length ∧
    (output p).tables.length=(small p).length+((wide p).map (fun t => t.scope.length)).sum := by
  refine ⟨rfl,?_⟩
  unfold output
  rw [List.length_append,List.length_map,List.length_flatMap]
  have values : (List.finRange (wide p).length).map (fun i => (columns p i).length)=
      (wide p).map (fun t => t.scope.length) := by
    have source : List.ofFn (wide p).get=wide p := List.ofFn_getElem
    calc
      _ = (List.ofFn (wide p).get).map (fun t => t.scope.length) := by
        simp only [List.finRange,List.map_ofFn,Function.comp_def]
        apply congrArg List.ofFn
        funext i
        change ((List.finRange (wideTable p i).scope.length).map (columnTable p i)).length =
          (wideTable p i).scope.length
        rw [List.length_map,List.length_finRange]
      _ = _ := by rw [source]
  rw [values]

end NPFormal.HiddenTableLayout
