import ChoiceCounts
import ChoiceSAT
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace SubsetChoices
open NPFormal

open FiniteRegions OrCubeBounds LocalTupleClauses LocalTupleGraph

def pin {n : Nat} (b : Nat) (r : List (Literal n)) (c : Cube r.length)
    (k : Fin r.length) : Fin (n+b) × Bool :=
  let l := r.get k
  (l.index.castAdd b,(c k==some false)==l.positive)

theorem mismatch {n b : Nat} (r : List (Literal n)) (c : Cube r.length)
    (x : Fin (n+b) × Bool) :
    accepts (b:=b) r c x=false ↔ ∃ k,(c k).isSome=true ∧ pin b r c k=x := by
  rw [accepts,List.all_eq_false]
  apply exists_congr
  intro k
  simp only [List.mem_finRange,true_and,pin,Prod.mk.injEq,Literal.eval]
  rcases x with ⟨i,z⟩
  by_cases same : i=((r.get k).index.castAdd b)
  · subst i
    cases z <;> cases (r.get k).positive <;> cases h : c k with
    | none => simp
    | some a => cases a <;> simp
  · simp only [List.get_eq_getElem] at same
    simp [same,Ne.symm same,bne_iff_ne]

theorem pin_inj {n : Nat} (b : Nat) (r : List (Literal n)) (c : Cube r.length)
    (norm : (r.map Literal.index).Nodup) {u v : Fin r.length} (eq : pin b r c u=pin b r c v) :
    u=v := by
  have same : (r.get u).index=(r.get v).index := Fin.ext (congrArg (fun x => x.1.val) eq)
  have read (k : Fin r.length) : (r.map Literal.index).idxOf (r.get k).index=k.val := by
    simpa using norm.idxOf_getElem k.val (by simp)
  exact Fin.ext ((read u).symm.trans ((congrArg (r.map Literal.index).idxOf same).trans (read v)))

theorem pinCount {d : Nat} (c : Cube d) :
    card (List.finRange d) (fun k => (c k).isSome)=pins c := by
  unfold pins positivePins negativePins
  rw [card_mass,card_mass,card_mass,← mass_add]
  apply mass_congr
  intro k
  cases h : c k with
  | none => rfl
  | some a => cases a <;> rfl

theorem pinTally (p : CNF) (b : Nat) (j : Index p) (c : Cube (width p j))
    (enum : Enumeration (Fin (p.n+b) × Bool)) :
    card enum.values (fun x => !(accepts (b:=b) (row p j) c x))=pins c := by
  let r := row p j
  let active := (List.finRange r.length).filter (fun k => (c k).isSome)
  have norm := unique_variables p r (List.get_mem _ j)
  have simple : (active.map (pin b r c)).Nodup := ((List.nodup_finRange r.length).filter (fun k => (c k).isSome)).map
    (pin b r c) (fun _ _ ne eq => ne (pin_inj b r c norm eq))
  have same : (enum.values.filter (fun x => !(accepts (b:=b) r c x))).Perm
      (active.map (pin b r c)) := by
    apply (List.perm_ext_iff_of_nodup (enum.nodup.filter _) simple).mpr
    intro x
    simp only [active,List.mem_filter,enum.complete,true_and,List.mem_map,
      List.mem_finRange,Bool.not_eq_true',mismatch]
  have h := same.length_eq
  rw [List.length_map] at h
  exact h.trans (pinCount c)

theorem distinctPins (p : CNF) (unique : Bool) (b : Nat) (j : Index p) (a : Fin (width p j)) :
    (layout p unique b).pinsAt ⟨j,a⟩=pins (cube unique a) :=
  pinTally p b j _ (layout p unique b).lefts

def rows (unique : Bool) (d : Nat) : List (Cube d) := (List.finRange d).map (cube unique)

theorem rowCount (unique : Bool) (d : Nat) : (rows unique d).length=d := by simp [rows]

theorem prefixOne (d : Nat) : rows true d=prefixRows d 1 := by
  change (List.finRange d).map firstTrueCube=_
  unfold prefixRows
  induction List.finRange d with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem rowCost (unique : Bool) (d : Nat) :
    localEdges (rows unique d)=pairs d+d+(if unique then pairs d else 0) := by
  unfold localEdges
  rw [rowCount]
  cases unique with
  | false => rw [show rows false d=decisionRows d from rfl,(decision_size d).2]; rfl
  | true => rw [prefixOne,prefix_cost,Nat.one_mul]; simp [pairs,Nat.add_assoc]

abbrev sizes (p : CNF) (b : Nat) := (p.n+b)*2 + mass (List.finRange (clauses p).length) (width p)
def costs (p : CNF) (unique : Bool) (b : Nat) :=
  p.n+b + mass (List.finRange (clauses p).length) (fun j => localEdges (rows unique (width p j)))

theorem order (p : CNF) (unique : Bool) (b : Nat) :
    (layout p unique b).output.graph.n=sizes p b := by
  exact congrArg ((p.n+b)*2+·) (SequentialSlots.size_eq_sum _ (width p))

theorem edges (p : CNF) (unique : Bool) (b : Nat) :
    GraphComplements.edgeCount (layout p unique b).output.graph=costs p unique b := by
  rw [Plan.edges,Plan.rightMass,Nat.add_assoc]
  simp only [layout,← mass_add]
  unfold costs
  apply congrArg (p.n+b+·)
  apply mass_congr
  intro j
  change _=pairs (rows unique (width p j)).length+mass (rows unique (width p j)) pins
  rw [rowCount]
  have eq := mass_congr (List.finRange (width p j)) _ _ (distinctPins p unique b j)
  simp only [layout] at eq
  rw [eq]
  simp only [rows,mass,List.map_map,Function.comp_def]

def vector (q : SubsetDuality.Instance) := (q.graph.n,GraphComplements.edgeCount q.graph,q.bound)

theorem emitted (p : CNF) (unique : Bool) (b : Nat) :
    vector (output p unique b) =
    if ([] : List (Literal p.n))∈clauses p then (0,0,(1 : Int)) else
      (sizes p b,costs p unique b,((p.n+b+(clauses p).length : Nat) : Int)) := by
  unfold output vector
  split
  · rfl
  · rw [order,edges]; rfl

end SubsetChoices
