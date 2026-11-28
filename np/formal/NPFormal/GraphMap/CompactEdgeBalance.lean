import NPFormal.OrientedEdgeCounts
import NPFormal.GraphMap.OrderedGraphSizes
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CompactEdgeBalance
open FiniteDomainTables OrientedEdgeCounts

abbrev Candidate (p : Instance) := CompactGraphMap.Candidate p

def before {p : Instance} (a b : Candidate p) : Prop := a.1.val<b.1.val

def needed {p : Instance} (a b : Candidate p) : Prop := TableIncidence.needed p a.1 b.1

def linked {p : Instance} (a b : Candidate p) : Prop := TableIncidence.links p a.1 b.1 a.2 b.2

def compatible {p : Instance} (a b : Candidate p) : Prop := before a b ∧ (needed a b → linked a b)

theorem scope_order {p : Instance} {a b : Candidate p} (req : needed a b) : before a b := by
  obtain ⟨v,t,iv,jt,_⟩ := req
  change a.1.val<b.1.val
  rw [iv,jt]
  exact TableIncidence.left_before_right p v t

def candidates (p : Instance) : Enumeration (Candidate p) :=
  (finEnumeration (CompactGraphMap.targetSize p)).map (CompactGraphMap.candidateIds p).symm

def ordered (p : Instance) : Enumeration (Orientation (@before p)) :=
  let e := (candidates p).product (candidates p)
  (FiniteModels.filterEnumeration e (fun ab => decide (ab.1.1.val<ab.2.1.val))).map
    ((WitnessEquiv.refl _).restrict _ _ (fun _ => decide_eq_true_eq.to_iff))

def needBit (p : Instance) (e : Orientation (@before p)) : Bool :=
  IncidenceDecisions.neededBit p e.val.1.1 e.val.2.1

def linkBit (p : Instance) (e : Orientation (@before p)) : Bool :=
  IncidenceDecisions.linksBit p e.val.1.1 e.val.2.1 e.val.1.2 e.val.2.2

theorem specific (p : Instance) (e : Orientation (@before p)) (h : linkBit p e=true) : needBit p e=true :=
  (IncidenceDecisions.needed_iff _ _ _).mpr
    (TableIncidence.links_needed _ _ _ _ _ ((IncidenceDecisions.links_iff _ _ _ _ _).mp h))

theorem accepted (p : Instance) (e : Orientation (@before p)) :
    (!needBit p e || linkBit p e)=true ↔ (needed e.val.1 e.val.2 → linked e.val.1 e.val.2) := by
  have need : needBit p e=true ↔ needed e.val.1 e.val.2 := IncidenceDecisions.needed_iff _ _ _
  have link : linkBit p e=true ↔ linked e.val.1 e.val.2 := IncidenceDecisions.links_iff _ _ _ _ _
  constructor
  · intro valid required
    rw [need.mpr required] at valid
    exact link.mp (by simpa using valid)
  · intro valid
    cases h : needBit p e with
    | false => simp [h]
    | true => simp only [h,Bool.not_true,Bool.false_or]; exact link.mpr (valid (need.mp h))

def checked (p : Instance) :
    WitnessEquiv {e : Orientation (@before p) // (!needBit p e || linkBit p e)=true}
      (Orientation (@compatible p)) where
  encode e := ⟨e.val.val,e.val.property,(accepted p e.val).mp e.property⟩
  decode e := ⟨⟨e.val,e.property.1⟩,(accepted _ _).mpr e.property.2⟩
  encode_decode _ := rfl
  decode_encode _ := rfl

def required (p : Instance) :
    WitnessEquiv {e : Orientation (@before p) // needBit p e=true} (Orientation (@needed p)) where
  encode e := ⟨e.val.val,(IncidenceDecisions.needed_iff _ _ _).mp e.property⟩
  decode e := ⟨⟨e.val,scope_order e.property⟩,(IncidenceDecisions.needed_iff _ _ _).mpr e.property⟩
  encode_decode _ := rfl
  decode_encode _ := rfl

def realised (p : Instance) :
    WitnessEquiv {e : Orientation (@before p) // linkBit p e=true} (Orientation (@linked p)) where
  encode e := ⟨e.val.val,(IncidenceDecisions.links_iff _ _ _ _ _).mp e.property⟩
  decode e := ⟨⟨e.val,scope_order (TableIncidence.links_needed _ _ _ _ _ e.property)⟩,
    (IncidenceDecisions.links_iff _ _ _ _ _).mpr e.property⟩
  encode_decode _ := rfl
  decode_encode _ := rfl

def edges (p : Instance) : Enumeration (Orientation (@compatible p)) :=
  (FiniteModels.filterEnumeration (ordered p) (fun e => !needBit p e || linkBit p e)).map (checked p)

def requirements (p : Instance) : Enumeration (Orientation (@needed p)) :=
  (FiniteModels.filterEnumeration (ordered p) (needBit p)).map (required p)

def incidences (p : Instance) : Enumeration (Orientation (@linked p)) :=
  (FiniteModels.filterEnumeration (ordered p) (linkBit p)).map (realised p)

theorem edge_inventory (p : Instance) :
    (FiniteGraphCounts.edges (GraphMapBits.compact p).host).length=(edges p).values.length := by
  apply edge_count (CompactGraphMap.candidateIds p) _ (@compatible p) (fun a => a.1.val)
  · exact fun _ _ h => h.1
  · exact (GraphMapBits.compact p).host_spec
  · exact (GraphMapBits.compact p).host_simple.2 rfl

theorem host_balance (p : Instance) :
    (FiniteGraphCounts.edges (GraphMapBits.compact p).host).length+(requirements p).values.length=
      (ordered p).values.length+(incidences p).values.length := by
  rw [edge_inventory]
  simp only [edges,requirements,incidences,Enumeration.map,List.length_map,
    FiniteModels.filterEnumeration_length]
  exact filtering_balance (ordered p).values (needBit p) (linkBit p) (specific p)

theorem pattern_edges (p : Instance) :
    (FiniteGraphCounts.edges (GraphMapBits.compact p).pattern).length=
      TableIncidence.order p*(TableIncidence.order p-1)/2 := by
  unfold FiniteGraphCounts.edges
  change ((PermutationMatrix.pairs (TableIncidence.order p)).filter
    (fun ab => (GraphMapBits.compact p).pattern ab.1 ab.2)).length=_
  have all : ∀ ab∈PermutationMatrix.pairs (TableIncidence.order p),
      (GraphMapBits.compact p).pattern ab.1 ab.2=true := by
    intro ab h
    have lt := (PermutationMatrix.mem_pairs _ _ _).mp h
    change decide (ab.1≠ab.2)=true
    exact decide_eq_true (fun same => (Nat.ne_of_lt lt) (congrArg Fin.val same))
  rw [List.filter_eq_self.mpr all]
  exact FinitePairCounts.pairs_length _

end NPFormal.CompactEdgeBalance
