import TableRows
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace ClauseTables
open NPFormal FiniteDomainTables FirstTrueStar

variable {d n m q : Nat}

def portPairs (d q : Nat) := (finEnumeration (d*q)).product BooleanGadgets.boolEnumeration

def pairs (pos : 0<q) (i : Fin d) : List (Fin (d*q) × Bool) :=
  (portPairs d q).values.filter fun x =>
    let j := ((WitnessEquiv.finProduct d q pos).decode x.1).1
    if i<j then !x.2 else if i=j then x.2 else true

theorem pair_mem (pos : 0<q) (i : Fin d) (x : Fin (d*q) × Bool) :
    x∈pairs pos i ↔ (clone d q pos).allows x.1 i x.2 := by
  simp only [pairs,List.mem_filter,(portPairs d q).complete,true_and,clone,allows]
  split <;> simp [Classical.or_iff_not_imp_left]

def place (i : Fin d) (x : Fin (d*q) × Bool) : Entry d (d*q) := ((x.1,i),x.2)

theorem tally (pos : 0<q) :
    ((List.finRange d).map fun i => (pairs pos i).length).sum=q*(d*d+d*(d-1)/2) := by
  let xs := (List.finRange d).flatMap fun i => (pairs pos i).map (place i)
  have simple : xs.Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun i _ => ((portPairs d q).nodup.filter _).map _
      (fun a b ne eq => ne (congrArg (fun e => (e.1.1,e.2)) eq)),?_⟩
    apply (List.nodup_finRange d).imp
    intro i j ne _ u _ v eq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp u
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp v
    exact ne (congrArg (fun e => e.1.2) eq)
  have perm : xs.Perm (entries (clone d q pos)) := by
    have nd : (entries (clone d q pos)).Nodup := (entryUniverse _ _).nodup.filter _
    apply (List.perm_ext_iff_of_nodup simple nd).mpr
    rintro ⟨⟨a,i⟩,b⟩
    simp only [xs,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map,pair_mem,mem_entries]
    constructor
    · rintro ⟨j,⟨z,c⟩,ok,h⟩
      cases h
      exact (mem_entries (clone d q pos) _).mpr ok
    · exact fun h => ⟨i,(a,b),(mem_entries (clone d q pos) _).mp h,rfl⟩
  have len := perm.length_eq.trans (cloned_tuple_count d q pos)
  simpa [xs,List.length_flatMap,Function.comp_def] using len

def tupleOf (sign : Bool) (x : Fin (d*q) × Bool) :=
  [boolCode (x.2==sign),x.1.val]

def port (inc : Fin n → Fin m) (r : List (Literal n)) (z : Fin m) (pos : 0<q)
    (i : Fin r.length) : Table m :=
  let l := r.get i
  ⟨[inc l.index,z],(pairs pos i).map (tupleOf l.positive)⟩

theorem port_shape (inc : Fin n → Fin m) (r : List (Literal n)) (z : Fin m) (pos : 0<q)
    (i : Fin r.length) :
    let a := port inc r z pos i
    a.scope.length=2 ∧ a.tuples.length=(pairs pos i).length ∧ a.tuples.Nodup ∧
    ∀ x∈a.tuples,x.length=2 := by
  refine ⟨rfl,List.length_map _,((portPairs r.length q).nodup.filter _).map _ ?_,?_⟩
  · intro a b ne eq
    simp only [tupleOf,List.cons.injEq,and_true] at eq
    have same := boolCode_injective eq.1
    apply ne
    apply Prod.ext (Fin.ext eq.2)
    have inj : ∀ s a b : Bool,(a==s)=(b==s) → a=b := by decide
    exact inj _ _ _ same
  · intro x seen
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp seen
    rfl

def view (r : List (Literal n)) (x : Fin n → Bool) (i : Fin r.length) := (r.get i).eval x

theorem view_hot (r : List (Literal n)) (x : Fin n → Bool) :
    hot r x ↔ ∃ i,view r x i=true := by
  simp only [hot,List.mem_iff_get,view]
  constructor
  · rintro ⟨l,⟨i,rfl⟩,good⟩
    exact ⟨i,good⟩
  · rintro ⟨i,h⟩
    exact ⟨_,⟨i,rfl⟩,h⟩

theorem port_iff (inc : Fin n → Fin m) (r : List (Literal n)) (z : Fin m) (pos : 0<q)
    (x : Fin n → Bool) (a : Fin (r.length*q)) (w : Fin m → Nat)
    (bits : ∀ i,w (inc i)=boolCode (x i)) (label : w z=a.val) (i : Fin r.length) :
    let t := port inc r z pos i
    t.scope.map w∈t.tuples ↔ (clone r.length q pos).allows a i (view r x i) := by
  simp only [port,List.map_cons,List.map_nil,bits,label,List.mem_map,pair_mem,tupleOf,
    List.cons.injEq,and_true]
  constructor
  · rintro ⟨⟨b,v⟩,ok,eq,h⟩
    have he : b=a := Fin.ext h
    have hv : v=view r x i := by
      have hh := boolCode_injective eq
      change (v==(r.get i).positive)=x (r.get i).index at hh
      unfold view Literal.eval
      rw [← hh]
      cases v <;> cases (r.get i).positive <;> rfl
    subst b v
    exact ok
  · intro good
    refine ⟨(a,view r x i),good,?_,rfl⟩
    simp only [view,Literal.eval]
    cases (r.get i).positive <;> cases x (r.get i).index <;> rfl

end ClauseTables
