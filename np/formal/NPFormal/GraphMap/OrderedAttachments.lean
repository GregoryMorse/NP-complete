import NPFormal.GraphMap.AnchorCapacity
import NPFormal.GraphMap.OrderedSpine
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.OrderedAttachments
open NPFormal.AnchorCapacity
open OrderedSpine

theorem allowed_iff (d : Nat) (p : Nat × Nat) :
    p∈pairs d ↔ p.1+3≤p.2 ∧ p.2<d+3 := by
  induction d generalizing p with
  | zero =>
    simp only [pairs,List.not_mem_nil,false_iff]
    omega
  | succ d ih =>
    obtain ⟨a,b⟩ := p
    simp only [pairs,List.mem_append,List.mem_map,List.mem_range,Prod.mk.injEq]
    constructor
    · rintro (⟨i,small,rfl,rfl⟩ | ⟨q,member,rfl,rfl⟩)
      · omega
      · have valid := (ih q).mp member
        omega
    · intro valid
      change a+3≤b ∧ b<d+1+3 at valid
      by_cases first : a=0
      · exact Or.inl ⟨b-3,by omega,first.symm,by omega⟩
      · refine Or.inr ⟨(a-1,b-1),(ih _).mpr ?_,?_,?_⟩ <;> simp <;> omega

theorem unique_pairs (d : Nat) : (pairs d).Nodup := by
  induction d with
  | zero => simp [pairs]
  | succ d ih =>
    rw [pairs,List.nodup_append]
    refine ⟨List.nodup_range.map _ (fun _ _ ne equal => ne (by
      have h := congrArg Prod.snd equal
      change _+3=_+3 at h
      omega)),ih.map _ (fun a b ne equal => ne (by
        apply Prod.ext
        · have h := congrArg Prod.fst equal; change a.1+1=b.1+1 at h; omega
        · have h := congrArg Prod.snd equal; change a.2+1=b.2+1 at h; omega)),?_⟩
    intro a atFirst b atTail equal
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp atFirst
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp atTail
    have starts := congrArg Prod.fst equal
    change 0=j.1+1 at starts
    omega

def leftPool (d cut : Nat) : List (Nat × Nat) :=
  (pairs d).filter (fun p => decide (p.1<cut))

def rightPool (d cut : Nat) : List (Nat × Nat) :=
  (pairs d).filter (fun p => decide (cut≤p.1))

theorem left_count (d cut : Nat) : (leftPool d cut).length=triangular d-triangular (d-cut) := by
  have split (xs : List (Nat × Nat)) :
      (xs.filter (fun p => decide (p.1<cut))).length +
      (xs.filter (fun p => decide (cut≤p.1))).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons p xs ih =>
      by_cases h : p.1<cut
      · simp [h,Nat.not_le_of_gt h]; omega
      · simp [h,Nat.le_of_not_gt h]; omega
  have totals := split (pairs d)
  rw [pairs_length,later_pairs] at totals
  exact Nat.eq_sub_of_add_eq totals

def startCount (n c : Nat) : Nat :=
  squareRootInverse (n+triangular (squareRootInverse c))

def chosenCut (n c : Nat) : Nat := startCount n c-squareRootInverse c

theorem count_minimum (n c : Nat) : startCount n c=minStarts n c := by
  simp [startCount,minStarts,squareRootInverse_eq]

theorem cut_fits (n c : Nat) :
    n≤(leftPool (startCount n c) (chosenCut n c)).length ∧
      c≤(rightPool (startCount n c) (chosenCut n c)).length := by
  generalize bd : startCount n c=d
  have eqd : d=minStarts n c := by rw [← bd,count_minimum]
  let r := inverseTriangle c
  have lower : c≤triangular r := (inverseTriangle_spec c).1
  have capacity : n+triangular r≤triangular d := by
    rw [eqd]
    exact (inverseTriangle_spec _).1
  have fit : r≤d := (inverseTriangle_le c d).mpr (by omega)
  have eqcut : chosenCut n c=d-r := by simp [chosenCut,bd,r,squareRootInverse_eq]
  have remain : d-(d-r)=r := by omega
  rw [eqcut,left_count,rightPool,later_pairs,remain]
  constructor <;> omega

def variablePair (n c : Nat) (v : Fin n) : Nat × Nat :=
  (leftPool (startCount n c) (chosenCut n c))[v.val]'(Nat.lt_of_lt_of_le v.isLt (cut_fits n c).1)

def tablePair (n c : Nat) (t : Fin c) : Nat × Nat :=
  (rightPool (startCount n c) (chosenCut n c))[t.val]'(Nat.lt_of_lt_of_le t.isLt (cut_fits n c).2)

def pair (n c : Nat) : Fin (n+c) → Nat × Nat :=
  Fin.addCases (variablePair n c) (tablePair n c)

theorem pair_variable (n c : Nat) (v : Fin n) : pair n c (v.castAdd c)=variablePair n c v :=
  Fin.addCases_left (motive:=fun _ => Nat × Nat) v

theorem pair_table (n c : Nat) (t : Fin c) : pair n c (t.natAdd n)=tablePair n c t :=
  Fin.addCases_right (motive:=fun _ => Nat × Nat) t

theorem variable_member (n c : Nat) (v : Fin n) :
    variablePair n c v∈leftPool (startCount n c) (chosenCut n c) :=
  List.getElem_mem _

theorem table_member (n c : Nat) (t : Fin c) :
    tablePair n c t∈rightPool (startCount n c) (chosenCut n c) :=
  List.getElem_mem _

theorem earlier (n c : Nat) (v : Fin n) (t : Fin c) :
    (pair n c (v.castAdd c)).1 < (pair n c (t.natAdd n)).1 := by
  have before := of_decide_eq_true (List.mem_filter.mp (variable_member n c v)).2
  have after := of_decide_eq_true (List.mem_filter.mp (table_member n c t)).2
  rw [pair_variable,pair_table]
  omega

theorem pair_mem (n c : Nat) (i : Fin (n+c)) : pair n c i∈pairs (startCount n c) := by
  refine Fin.addCases (motive:=fun j => pair n c j∈pairs (startCount n c)) ?_ ?_ i
  · intro v
    rw [pair_variable]
    exact (List.mem_filter.mp (variable_member n c v)).1
  · intro t
    rw [pair_table]
    exact (List.mem_filter.mp (table_member n c t)).1

theorem pair_injective (n c : Nat) (i j : Fin (n+c)) (equal : pair n c i=pair n c j) : i=j := by
  revert equal
  refine Fin.addCases (motive:=fun x => pair n c x=pair n c j → x=j) ?_ ?_ i
  · intro v
    refine Fin.addCases (motive:=fun y => pair n c (v.castAdd c)=pair n c y → v.castAdd c=y) ?_ ?_ j
    · intro w e
      rw [pair_variable,pair_variable] at e
      have nd : (leftPool (startCount n c) (chosenCut n c)).Nodup := (unique_pairs _).filter _
      have h := nd.eq_of_getElem_eq
        (Nat.lt_of_lt_of_le v.isLt (cut_fits n c).1) (Nat.lt_of_lt_of_le w.isLt (cut_fits n c).1) e
      exact Fin.ext h
    · intro t e
      have lt := earlier n c v t
      rw [e] at lt
      omega
  · intro t
    refine Fin.addCases (motive:=fun y => pair n c (t.natAdd n)=pair n c y → t.natAdd n=y) ?_ ?_ j
    · intro v e
      have lt := earlier n c v t
      rw [e] at lt
      omega
    · intro u e
      rw [pair_table,pair_table] at e
      have nd : (rightPool (startCount n c) (chosenCut n c)).Nodup := (unique_pairs _).filter _
      have h := nd.eq_of_getElem_eq
        (Nat.lt_of_lt_of_le t.isLt (cut_fits n c).2) (Nat.lt_of_lt_of_le u.isLt (cut_fits n c).2) e
      exact Fin.ext (congrArg (n+·) h)

def layout (n c : Nat) : Layout (n+c) (startCount n c+2) where
  attachment i :=
    let q := pair n c i
    let good := (allowed_iff _ q).mp (pair_mem n c i)
    (⟨q.1,by omega⟩,⟨q.2,good.2⟩)
  gap i := ((allowed_iff _ _).mp (pair_mem n c i)).1
  distinct i j equal :=
    pair_injective n c i j (congrArg (fun x => (x.1.val,x.2.val)) equal)

theorem separated (n c : Nat) (v : Fin n) (t : Fin c) :
    ((layout n c).attachment (v.castAdd c)).1.val <
      ((layout n c).attachment (t.natAdd n)).1.val :=
  earlier n c v t

theorem separated_minimum (n c d cut : Nat) (l : Layout (n+c) (d+2)) (bounded : cut≤d)
    (left : ∀ v : Fin n, (l.attachment (v.castAdd c)).1.val<cut)
    (right : ∀ t : Fin c, cut≤(l.attachment (t.natAdd n)).1.val) : startCount n c≤d := by
  let raw (i : Fin (n+c)) := ((l.attachment i).1.val,(l.attachment i).2.val)
  have injective (i j : Fin (n+c)) (eq : raw i=raw j) : i=j :=
    l.distinct i j (Prod.ext (Fin.ext (congrArg Prod.fst eq)) (Fin.ext (congrArg Prod.snd eq)))
  have inPairs (i : Fin (n+c)) : raw i∈pairs d :=
    (allowed_iff _ _).mpr ⟨l.gap i,(l.attachment i).2.isLt⟩
  have leftSub : ((List.finRange n).map (fun v => raw (v.castAdd c))) ⊆ leftPool d cut := by
    intro p mem
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
    exact List.mem_filter.mpr ⟨inPairs _,decide_eq_true (left v)⟩
  have rightSub : ((List.finRange c).map (fun t => raw (t.natAdd n))) ⊆ rightPool d cut := by
    intro p mem
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp mem
    exact List.mem_filter.mpr ⟨inPairs _,decide_eq_true (right t)⟩
  have leftUnique : ((List.finRange n).map (fun v => raw (v.castAdd c))).Nodup :=
    (List.nodup_finRange n).map _ (fun v w ne eq => by
    have equal : v.val=w.val :=
      congrArg (fun i : Fin (n+c) => i.val) (injective (v.castAdd c) (w.castAdd c) eq)
    exact ne (Fin.ext equal))
  have rightUnique : ((List.finRange c).map (fun t => raw (t.natAdd n))).Nodup :=
    (List.nodup_finRange c).map _ (fun t u ne eq => by
    apply ne
    have eqId : n+t.val=n+u.val := congrArg Fin.val (injective _ _ eq)
    exact Fin.ext (Nat.add_left_cancel eqId))
  have countL := leftUnique.length_le_of_subset leftSub
  have countR := rightUnique.length_le_of_subset rightSub
  rw [List.length_map,List.length_finRange,left_count] at countL
  rw [List.length_map,List.length_finRange,rightPool,later_pairs] at countR
  rw [count_minimum]
  exact (minimum n c d).mp ⟨cut,bounded,countL,countR⟩

theorem reference_bound (n c : Nat) : startCount n c≤n+c := by
  have growth (k : Nat) : triangular c+k≤triangular (k+c) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show k+1+c=k+c+1 by omega,triangular]
      omega
  rw [count_minimum]
  apply (minimum n c (n+c)).mp
  refine ⟨n,by omega,?_,?_⟩ <;> rw [show n+c-n=c by omega]
  · have h := growth n
    omega
  · exact self_lower c

theorem separated_starts_minimum (n c d : Nat) (l : Layout (n+c) (d+2))
    (separated : ∀ (v : Fin n) (t : Fin c),
      (l.attachment (v.castAdd c)).1.val < (l.attachment (t.natAdd n)).1.val) :
    startCount n c≤d := by
  let first (v : Fin n) := (l.attachment (v.castAdd c)).1.val+1
  let table (t : Fin c) := (l.attachment (t.natAdd n)).1.val
  let starts := 0::(List.finRange n).map first
  have existsStart : starts≠[] := by simp [starts]
  let cut := starts.max existsStart
  have every (q : Nat) (included : q∈starts) : q=0 ∨ ∃v,first v=q := by
    rcases List.mem_cons.mp included with empty | rest
    · exact Or.inl empty
    · obtain ⟨v,_,e⟩ := List.mem_map.mp rest
      exact Or.inr ⟨v,e⟩
  apply separated_minimum n c d cut l
  · apply (List.max_le_iff existsStart).mpr
    intro q included
    rcases every q included with rfl | ⟨v,rfl⟩
    · exact Nat.zero_le _
    · have gap := l.gap (v.castAdd c)
      have bound := (l.attachment (v.castAdd c)).2.isLt
      change (l.attachment (v.castAdd c)).1.val+1≤d
      omega
  · intro v
    have found : first v∈starts := List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_finRange v))
    exact List.le_max_of_mem found
  · intro t
    apply (List.max_le_iff existsStart).mpr
    intro q included
    rcases every q included with rfl | ⟨v,rfl⟩
    · exact Nat.zero_le _
    · exact Nat.succ_le_of_lt (separated v t)

def emittedPairs (n c : Nat) : List (Nat × Nat) :=
  (leftPool (startCount n c) (chosenCut n c)).take n ++
    (rightPool (startCount n c) (chosenCut n c)).take c

theorem left_take (n c : Nat) : ((leftPool (startCount n c) (chosenCut n c)).take n).length=n := by
  rw [List.length_take,Nat.min_eq_left (cut_fits n c).1]

theorem right_take (n c : Nat) : ((rightPool (startCount n c) (chosenCut n c)).take c).length=c := by
  rw [List.length_take,Nat.min_eq_left (cut_fits n c).2]

theorem emitted_length (n c : Nat) : (emittedPairs n c).length=n+c := by
  rw [emittedPairs,List.length_append,left_take,right_take]

theorem emitted_get (n c : Nat) (i : Fin (n+c)) :
    (emittedPairs n c)[i.val]'(by rw [emitted_length]; exact i.isLt)=pair n c i := by
  refine Fin.addCases (motive:=fun j =>
    (emittedPairs n c)[j.val]'(by rw [emitted_length]; exact j.isLt)=pair n c j) ?_ ?_ i
  · intro v
    rw [pair_variable]
    unfold emittedPairs
    rw [List.getElem_append_left (by rw [left_take]; exact v.isLt),List.getElem_take]
    rfl
  · intro t
    rw [pair_table]
    unfold emittedPairs
    rw [List.getElem_append_right (by rw [left_take]; change n≤n+t.val; omega),List.getElem_take]
    congr
    rw [left_take]
    change n+t.val-n=t.val
    omega

end NPFormal.OrderedAttachments
