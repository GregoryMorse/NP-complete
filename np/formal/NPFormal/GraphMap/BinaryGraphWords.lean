import NPFormal.UnsignedBoundClauses
import NPFormal.GraphMap.GraphMapOneHotCosts
import NPFormal.BinaryWidths
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.BinaryGraphWords
open GraphMapRelations GraphMapTables GadgetSubstitution
open GraphMapData (Instance)

abbrev bits (h : Nat) : Nat := BinaryWidths.width (h-1)

abbrev Port (p : Instance) := Fin p.sources × Fin (bits p.targets)

def Domain (h : Nat) := {a : Fin (bits h) → Bool // BitCodes.encode (bits h) a<h}

theorem label_fits {h : Nat} (v : Fin h) : v.val<2^(bits h) :=
  Nat.lt_of_le_of_lt (by have := v.isLt; omega) (BinaryWidths.fits (h-1))

def label (h : Nat) : WitnessEquiv (Fin h) (Domain h) where
  encode v := ⟨TemplateBridge.world (bits h) v.val,by rw [BitCodes.encode_world _ _ (label_fits v)];exact v.isLt⟩
  decode w := ⟨BitCodes.encode (bits h) w.val,w.property⟩
  decode_encode v := Fin.ext (BitCodes.encode_world _ _ (label_fits v))
  encode_decode a := Subtype.ext (BitCodes.decode_encode _ a.val)

theorem label_test (h : Nat) (v u : Fin h) :
    (∀ i : Fin (bits h),v.val.testBit i.val=u.val.testBit i.val) ↔ v=u := by
  constructor
  · intro same
    apply (label h).encode_injective
    exact Subtype.ext (funext same)
  · intro e i
    rw [e]

def word {p : Instance} (w : Fin p.sources → Fin p.targets) : Port p → Bool :=
  fun i => (w i.1).val.testBit i.2.val

def Domains {p : Instance} (a : Port p → Bool) : Prop :=
  ∀ v,BitCodes.encode (bits p.targets) (fun j => a (v,j))<p.targets

def witnesses (p : Instance) : WitnessEquiv (Fin p.sources → Fin p.targets) {a : Port p → Bool // Domains a} where
  encode w := ⟨word w,fun v => ((label p.targets).encode (w v)).property⟩
  decode a v := (label p.targets).decode ⟨fun i => a.val (v,i),a.property v⟩
  decode_encode w := by
    funext v
    exact (label p.targets).decode_encode (w v)
  encode_decode a := by
    apply Subtype.ext
    funext x
    exact congrFun (congrArg Subtype.val ((label p.targets).encode_decode ⟨fun i => a.val (x.1,i),a.property x.1⟩)) x.2

def blockRows (p : Instance) (v : Fin p.sources) : Formula (Port p) :=
  substitute (fun i => ⟨(v,i),true⟩) (UnsignedBoundClauses.bounded (bits p.targets) (p.targets-1))

def domainRows (p : Instance) : Formula (Port p) :=
  (List.finRange p.sources).flatMap (blockRows p)

theorem block_valid (p : Instance) (positive : 0<p.targets) (v : Fin p.sources) (a : Port p → Bool) :
    evaluate .cnf (blockRows p v) a=true ↔ BitCodes.encode (bits p.targets) (fun i => a (v,i))<p.targets := by
  rw [blockRows,evaluate_substitute,UnsignedBoundClauses.bounded_valid _ _ (BinaryWidths.fits _)]
  change BitCodes.encode (bits p.targets) (fun i => a (v,i))≤p.targets-1 ↔ _
  omega

theorem domain_valid (p : Instance) (positive : 0<p.targets) (a : Port p → Bool) :
    evaluate .cnf (domainRows p) a=true ↔ Domains a := by
  simp only [domainRows,evaluate,List.all_flatMap,List.all_eq_true,List.mem_finRange,true_implies,Domains]
  exact forall_congr' (fun v => by simpa only [evaluate,List.all_eq_true] using block_valid p positive v a)

def difference (p : Instance) (v : Fin p.sources) (u : Fin p.targets) : List (Signed (Port p)) :=
  (List.finRange (bits p.targets)).map (fun i => ⟨(v,i),!u.val.testBit i.val⟩)

def mismatch {p : Instance} (e : PairAt p) (ab : Fin p.targets × Fin p.targets) : List (Signed (Port p)) :=
  difference p e.1 ab.1 ++ difference p e.2 ab.2

theorem difference_false (p : Instance) (v : Fin p.sources) (u : Fin p.targets)
    (w : Fin p.sources → Fin p.targets) :
    (difference p v u).any (fun l => l.eval (word w))=false ↔ u=w v := by
  rw [← label_test p.targets u (w v)]
  simp only [difference,List.any_map,Function.comp_def,List.any_eq_false,List.mem_finRange,true_implies]
  refine forall_congr' (fun i => ?_)
  change ¬(if !u.val.testBit i.val then (w v).val.testBit i.val else !(w v).val.testBit i.val)=true ↔ _
  cases u.val.testBit i.val <;> cases (w v).val.testBit i.val <;> decide

theorem mismatch_false (p : Instance) (e : PairAt p) (ab : Fin p.targets × Fin p.targets)
    (w : Fin p.sources → Fin p.targets) :
    (mismatch e ab).any (fun l => l.eval (word (p:=p) w))=false ↔ ab=(w e.1,w e.2) := by
  simp only [mismatch,List.any_append,Bool.or_eq_false_iff,difference_false,Prod.ext_iff]

def coordinates (p : Instance) : WitnessEquiv (Port p) (Fin (p.sources*bits p.targets)) :=
  WitnessEquiv.finProduct p.sources (bits p.targets) (BinaryWidths.positive _)

end NPFormal.BinaryGraphWords
