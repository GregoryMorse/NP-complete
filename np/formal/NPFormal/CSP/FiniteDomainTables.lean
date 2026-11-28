import NPFormal.CSP.ScopedTables
import NPFormal.PrivateBlocks
import NPFormal.FiniteModels
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.FiniteDomainTables

structure Table (n : Nat) where
  scope : List (Fin n)
  tuples : List (List Nat)

/-- Domain labels are explicit. Indexing the domain is a witness codec,
    so gaps between labels never add satisfying assignments. -/
structure Instance where
  n : Nat
  domain : Fin n → List Nat
  domain_unique : ∀ i,(domain i).Nodup
  tables : List (Table n)

def InDomains (p : Instance) (w : Fin p.n → Nat) : Prop :=
  ∀ i,w i∈p.domain i

def InTables (p : Instance) (w : Fin p.n → Nat) : Prop :=
  ∀ table∈p.tables,table.scope.map w∈table.tuples

def problem : Problem where
  Instance := Instance
  Witness p := Fin p.n → Nat
  valid p w := InDomains p w ∧ InTables p w

def labelCodes (p : Instance) :
    WitnessEquiv {w // InDomains p w} ((i : Fin p.n) → Fin (p.domain i).length) where
  encode w i := ⟨(p.domain i).idxOf (w.val i),List.idxOf_lt_length_of_mem (w.property i)⟩
  decode w := ⟨fun i => (p.domain i).get (w i),fun i => List.get_mem _ _⟩
  decode_encode w := by
    apply Subtype.ext
    funext i
    exact List.getElem_idxOf _
  encode_decode w := by
    funext i
    apply Fin.ext
    exact (p.domain_unique i).idxOf_getElem (w i).val (w i).isLt

abbrev IndexModel (p : Instance) := {w : (i : Fin p.n) → Fin (p.domain i).length //
  InTables p ((labelCodes p).decode w).val}

def witnesses (p : Instance) : WitnessEquiv (Solutions problem p) (IndexModel p) where
  encode w := ⟨(labelCodes p).encode ⟨w.val,w.property.1⟩,by
    rw [(labelCodes p).decode_encode]
    exact w.property.2⟩
  decode w := ⟨((labelCodes p).decode w.val).val,((labelCodes p).decode w.val).property,w.property⟩
  decode_encode w := by
    apply Subtype.ext
    exact congrArg (fun u : {a // InDomains p a} => u.val)
      ((labelCodes p).decode_encode ⟨w.val,w.property.1⟩)
  encode_decode w := Subtype.ext ((labelCodes p).encode_decode w.val)

def domainCodes (p : Instance) : Enumeration ((i : Fin p.n) → Fin (p.domain i).length) :=
  PrivateBlocks.enumeration p.n (fun i => Fin (p.domain i).length)
    (fun i => finEnumeration (p.domain i).length)

def checked (p : Instance) (indices : (i : Fin p.n) → Fin (p.domain i).length) : Bool :=
  let labels := ((labelCodes p).decode indices).val
  p.tables.all (fun table => table.tuples.contains (table.scope.map labels))

theorem checked_iff (p : Instance) (indices : (i : Fin p.n) → Fin (p.domain i).length) :
    checked p indices=true ↔ InTables p ((labelCodes p).decode indices).val := by
  simp only [checked,InTables,List.all_eq_true,List.contains_iff_mem]

def enumerate (p : Instance) : Enumeration (Solutions problem p) :=
  (FiniteModels.filterEnumeration (domainCodes p) (checked p)).map
    (((WitnessEquiv.refl _).restrict _ _ (checked_iff p)).trans (witnesses p).symm)

theorem enumeration_bound (p : Instance) :
    (enumerate p).values.length≤PrivateBlocks.product p.n (fun i => (p.domain i).length) := by
  have total : (domainCodes p).values.length=PrivateBlocks.product p.n (fun i => (p.domain i).length) := by
    simpa only [domainCodes,finEnumeration,List.length_finRange] using
      PrivateBlocks.enumeration_length p.n (fun i => Fin (p.domain i).length)
        (fun i => finEnumeration (p.domain i).length)
  rw [← total]
  simpa only [enumerate,Enumeration.map,List.length_map,FiniteModels.filterEnumeration_length] using
    List.length_filter_le (checked p) (domainCodes p).values

def boolCode (b : Bool) : Nat := if b then 1 else 0

theorem boolCode_injective : Function.Injective boolCode := by
  intro a b same
  cases a <;> cases b <;> simp_all [boolCode]

def boolTable {n : Nat} (t : BooleanTables.Table (Fin n)) : Table n :=
  ⟨t.scope,t.rows.map (List.map boolCode)⟩

def boolInstance (p : ScopedTables.Instance) : Instance :=
  ⟨p.n,fun _ => [0,1],fun _ => by decide,p.tables.map boolTable⟩

theorem bool_row_injective : Function.Injective (List.map boolCode) := by
  intro x y same
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons a rest ih =>
    cases y with
    | nil => simp at same
    | cons b tail =>
      obtain ⟨values,tails⟩ := List.cons.inj same
      rw [boolCode_injective values,ih tails]

theorem bool_tables (p : ScopedTables.Instance) (a : Fin p.n → Bool) :
    InTables (boolInstance p) (fun i => boolCode (a i)) ↔ BooleanTables.accepts p.tables a := by
  constructor
  · intro good table present
    have included : boolTable table∈(boolInstance p).tables := List.mem_map.mpr ⟨table,present,rfl⟩
    have accepted := good _ included
    change table.scope.map (boolCode ∘ a) ∈ table.rows.map (List.map boolCode) at accepted
    rw [← List.map_map] at accepted
    obtain ⟨row,found,same⟩ := List.mem_map.mp accepted
    rwa [← bool_row_injective same]
  · intro good table present
    obtain ⟨original,found,rfl⟩ := List.mem_map.mp present
    change original.scope.map (boolCode ∘ a) ∈ original.rows.map (List.map boolCode)
    rw [← List.map_map]
    exact List.mem_map.mpr ⟨_,good original found,rfl⟩

private theorem bool_decode (w : Nat) (fits : w∈[0,1]) : boolCode (w==1)=w := by
  rcases List.mem_cons.mp fits with rfl|last
  · decide
  · rw [List.mem_singleton.mp last]
    decide

def boolWitnesses (p : ScopedTables.Instance) :
    WitnessEquiv (Solutions ScopedTables.problem p) (Solutions problem (boolInstance p)) where
  encode w := ⟨fun i => boolCode (w.val i),fun i => by
    change boolCode (w.val i) ∈ [0,1]
    cases w.val i <;> decide,
    (bool_tables p _).mpr w.property⟩
  decode w := ⟨fun i => w.val i==1,(bool_tables p _).mp (by
    have same : (fun i => boolCode (w.val i==1))=w.val := funext fun i => bool_decode _ (w.property.1 i)
    rw [same]
    exact w.property.2)⟩
  decode_encode w := by
    apply Subtype.ext
    funext i
    change (boolCode (w.val i)==1)=w.val i
    cases w.val i <;> rfl
  encode_decode w := Subtype.ext (funext fun i => bool_decode _ (w.property.1 i))

def booleanLift : ParsimoniousReduction ScopedTables.problem problem where
  map := boolInstance
  witnesses := boolWitnesses

def direct3SAT : ParsimoniousReduction NumericRoutes.threeSatProblem problem :=
  ScopedTables.reduction.trans booleanLift

end NPFormal.FiniteDomainTables
