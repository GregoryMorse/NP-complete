import TablePlan
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace ClauseTables
open NPFormal FiniteDomainTables FirstTrueStar

namespace Plan
variable {p : CNF} {c : Nat} (a : Plan p c)

def take (x : Fin a.base → Bool) (i : Fin p.n) := x (i.castAdd a.free)
def literalValues (x : Fin a.base → Bool) (i : Idx p c) := view (row p c i) (a.take x)
def valid (v : (Fin a.base → Bool) × a.labels) : Prop :=
  p.Satisfied (a.take v.1) ∧ ∀ i, accepts (clone _ _ (a.pos i)) (a.literalValues v.1 i) (v.2 i)

theorem tables_iff (x : Fin a.base → Bool) (h : a.labels) :
    InTables a.emit (a.write x h) ↔ a.valid (x,h) := by
  have bits (i : Fin p.n) : a.write x h (a.orig i)=boolCode (a.take x i) :=
    a.write_left x h _
  let good := fun t : Table a.total => t.scope.map (a.write x h)∈t.tuples
  change (∀ t∈(small p c).map (direct a.orig) ++ (List.finRange _).flatMap a.block,good t) ↔ _
  have smallLaw (r : List (Literal p.n)) : good (direct a.orig r) ↔ hot r (a.take x) :=
    direct_iff _ _ _ _ bits
  have largeLaw (i : Idx p c) (k : Fin (width p c i)) :
      good (port a.orig (row p c i) (a.center i) (a.pos i) k) ↔
      (clone _ _ (a.pos i)).allows (h i) k (a.literalValues x i k) :=
    port_iff _ _ _ _ _ _ _ bits (a.write_right x h i) k
  simp only [List.forall_mem_append,List.forall_mem_map,List.forall_mem_flatMap,block,
    List.mem_finRange,true_implies,smallLaw,largeLaw,valid,split_sat p c,accepts]
  constructor
  · rintro ⟨s,w⟩
    refine ⟨⟨s,fun i => (view_hot _ _).mpr ?_⟩,w⟩
    let l := ((WitnessEquiv.finProduct _ _ (a.pos i)).decode (h i)).1
    exact ⟨l,((first_iff (a.literalValues x i) l).mp (w i)).1⟩
  · exact fun g => ⟨g.1.1,g.2⟩

abbrev Raw := {v // a.valid v}

def legal : WitnessEquiv a.Raw (Solutions problem a.emit) :=
  let check := a.values.restrict a.valid (fun w => InTables a.emit w.val)
    (fun v => (a.tables_iff v.1 v.2).symm)
  check.trans ⟨fun v => ⟨v.val.val,v.val.property,v.property⟩,
    fun w => ⟨⟨w.val,w.property.1⟩,w.property.2⟩,fun _ => rfl,fun _ => rfl⟩

abbrev digits := (i : Idx p c) → Fin (a.copies i)
abbrev Tags := (Fin a.free → Bool) × a.digits

def pick (s : Solutions satProblem p) (i : Idx p c) :=
  (exactWitnesses (view (row p c i) s.val)
    ((view_hot _ _).mp (((split_sat p c s.val).mp s.property).2 i))).encode ()

def pack (s : Solutions satProblem p) (t : a.Tags) : a.Raw :=
  let x := Fin.addCases (motive:=fun _ => Bool) s.val t.1
  let l := fun i => (WitnessEquiv.finProduct (width p c i) _ (a.pos i)).encode ((pick s (c:=c) i).val,t.2 i)
  ⟨(x,l),by
    have same : a.take x=s.val := by
      funext i
      exact Fin.addCases_left (motive:=fun _ => Bool) (left:=s.val) (right:=t.1) i
    unfold valid
    simp only [literalValues,same]
    refine ⟨s.property,fun i => ?_⟩
    change accepts (FirstTrueStar.exact _) _ ((WitnessEquiv.finProduct _ _ (a.pos i)).decode (l i)).1
    simp only [l,WitnessEquiv.decode_encode]
    exact (pick s i).property⟩

def unpack (y : a.Raw) : Solutions satProblem p × a.Tags :=
  (⟨a.take y.val.1,y.property.1⟩,(fun i => y.val.1 (i.natAdd p.n)),
    fun i => ((WitnessEquiv.finProduct _ _ (a.pos i)).decode (y.val.2 i)).2)

def rawEquiv : WitnessEquiv (Solutions satProblem p × a.Tags) a.Raw where
  encode w := a.pack w.1 w.2
  decode := a.unpack
  decode_encode w := by
    refine Prod.ext (Subtype.ext ?_) (Prod.ext ?_ ?_)
    · funext i; exact Fin.addCases_left (motive:=fun _ => Bool) (left:=w.1.val) (right:=w.2.1) i
    · funext i; exact Fin.addCases_right (motive:=fun _ => Bool) (left:=w.1.val) (right:=w.2.1) i
    · funext i; simp only [unpack,pack,WitnessEquiv.decode_encode]
  encode_decode y := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · funext i
      cases i using Fin.addCases <;> simp [pack,unpack,take]
    · funext i
      let code := WitnessEquiv.finProduct (width p c i) _ (a.pos i)
      have uniq := exact_unique (pick (a.unpack y).1 i)
        ⟨(code.decode (y.val.2 i)).1,y.property.2 i⟩
      change code.encode ((pick (a.unpack y).1 i).val,(code.decode (y.val.2 i)).2)=_
      rw [uniq]
      exact code.encode_decode _

def codec := a.rawEquiv.trans a.legal
end Plan

end ClauseTables
