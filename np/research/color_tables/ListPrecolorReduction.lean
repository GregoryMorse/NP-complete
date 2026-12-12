import ListPaletteDomains
import PaletteTrim
import NPFormal.FiniteResolution
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ListPrecolorReduction
open ColorTableBridge ListPaletteDomains

def uses (p : Lists) (c : Fin 3) : Bool :=
  (List.finRange p.graph.n).any (fun v => decide (domain p v=.forbid c))

def first (p : Lists) (c : Fin 3) : Option (Fin p.graph.n) :=
  (List.finRange p.graph.n).find? (fun v => singleton p v==some c)

def missing (p : Lists) : List (Fin 3) :=
  (List.finRange 3).filter (fun c => uses p c && (first p c).isNone)

abbrev order (p : Lists) := p.graph.n+(missing p).length
abbrev old (p : Lists) : Fin p.graph.n → Fin (order p) := Fin.castAdd (missing p).length
abbrev new (p : Lists) : Fin (missing p).length → Fin (order p) := Fin.natAdd p.graph.n

def fixed (p : Lists) : Fin (order p) → Option (Fin 3) :=
  Fin.addCases (singleton p) (fun j => some ((missing p).get j))

@[simp] theorem fixed_old (p : Lists) (i : Fin p.graph.n) : fixed p (old p i)=singleton p i :=
  Fin.addCases_left i

@[simp] theorem fixed_new (p : Lists) (i : Fin (missing p).length) :
    fixed p (new p i)=some ((missing p).get i) := Fin.addCases_right i

def anchor (p : Lists) (c : Fin 3) : Option (Fin (order p)) :=
  match first p c with
  | some i => some (old p i)
  | none => ((missing p).finIdxOf? c).map (new p)

theorem anchor_fixed (p : Lists) (c : Fin 3) (a : Fin (order p)) (found : anchor p c=some a) :
    fixed p a=some c := by
  unfold anchor at found
  cases existing : first p c with
  | some i =>
    have same : old p i=a := Option.some.inj (by simpa only [existing] using found)
    rw [←same,fixed_old]
    have h : (singleton p i==some c)=true :=
      List.find?_some (a:=i) (p:=fun v => singleton p v==some c) existing
    exact beq_iff_eq.mp h
  | none =>
    simp only [existing,Option.map_eq_some_iff] at found
    obtain ⟨i,located,eq⟩ := found
    rw [←eq,fixed_new,show (missing p).get i=c from (List.finIdxOf?_eq_some_iff.mp located).1]

theorem anchor_exists (p : Lists) (v : Fin p.graph.n) (c : Fin 3) (ban : domain p v=.forbid c) :
    ∃ a,anchor p c=some a := by
  have used : uses p c=true := List.any_eq_true.mpr ⟨v,List.mem_finRange v,decide_eq_true ban⟩
  unfold anchor
  cases prior : first p c with
  | some i => exact ⟨old p i,rfl⟩
  | none =>
    have h : c∈missing p := by simp [missing,used,prior]
    cases located : (missing p).finIdxOf? c with
    | none => exact ((List.finIdxOf?_eq_none_iff.mp located) h).elim
    | some i => exact ⟨new p i,rfl⟩

def oriented {n : Nat} (a b : Fin n) : Fin n × Fin n := if a.val<b.val then (a,b) else (b,a)

theorem oriented_forward {n : Nat} (a b : Fin n) (diff : a≠b) :
    (oriented a b).1.val<(oriented a b).2.val := by
  have distinct : a.val≠b.val := fun h => diff (Fin.ext h)
  unfold oriented
  split <;> (dsimp; omega)

theorem oriented_proper {n : Nat} (w : Fin n → Nat) (a b : Fin n) :
    w (oriented a b).1≠w (oriented a b).2 ↔ w a≠w b := by
  unfold oriented
  split <;> simp [ne_comm]

def pair (p : Lists) (e : Fin p.graph.n × Fin p.graph.n) : Fin (order p) × Fin (order p) :=
  (old p e.1,old p e.2)

def attach (p : Lists) (v : Fin p.graph.n) : Option (Fin (order p) × Fin (order p)) :=
  match domain p v with
  | .forbid c => (anchor p c).map (oriented (old p v))
  | _ => none

theorem attached (p : Lists) (v : Fin p.graph.n) (e : Fin (order p) × Fin (order p)) :
    attach p v=some e ↔ ∃ c a,domain p v=.forbid c ∧ anchor p c=some a ∧ oriented (old p v) a=e := by
  cases h : domain p v <;> simp [attach,h,Option.map_eq_some_iff]

def raw (p : Lists) : List (Fin (order p) × Fin (order p)) :=
  p.graph.edges.map (pair p) ++ (List.finRange p.graph.n).filterMap (attach p)

theorem raw_forward (p : Lists) (e : Fin (order p) × Fin (order p)) (h : e∈raw p) : e.1.val<e.2.val := by
  rw [raw,List.mem_append,List.mem_map,List.mem_filterMap] at h
  rcases h with ⟨base,member,rfl⟩|⟨v,_,hit⟩
  · exact p.graph.forward base member
  · obtain ⟨c,a,ban,found,rfl⟩ := (attached p v e).mp hit
    apply oriented_forward
    intro same
    have pins := anchor_fixed p c a found
    rw [←same,fixed_old,singleton_iff,ban] at pins
    cases pins

def edgeTape (p : Lists) : List (PaletteLayout.Edge (order p)) :=
  (raw p).pmap (fun e h => ⟨e.1,e.2,h⟩) (raw_forward p)

def live (p : Lists) : Precolored := ⟨PaletteTrim.graph (edgeTape p),fixed p⟩

theorem edge_member (p : Lists) (e : Fin (order p) × Fin (order p)) :
    e∈(live p).graph.edges ↔ e∈raw p := by
  change e∈PaletteTrim.ordered (edgeTape p) ↔ _
  rw [PaletteTrim.ordered_member]
  constructor
  · rintro ⟨a,present,rfl⟩
    obtain ⟨b,h,rfl⟩ := List.mem_pmap.mp present
    exact h
  · intro h
    exact ⟨⟨e.1,e.2,raw_forward p e h⟩,List.mem_pmap.mpr ⟨e,h,rfl⟩,rfl⟩

theorem proper_iff (p : Lists) (w : Fin (order p) → Nat) : proper (live p).graph w ↔
    proper p.graph (w ∘ old p) ∧
    ∀ v c,domain p v=.forbid c → ∀ a,anchor p c=some a → w (old p v)≠w a := by
  have edges : proper (live p).graph w ↔ ∀ e∈raw p,w e.1≠w e.2 :=
    ⟨fun h e present => h e ((edge_member p e).mpr present),
      fun h e present => h e ((edge_member p e).mp present)⟩
  apply edges.trans
  constructor
  · intro properAll
    refine ⟨fun e h => properAll (pair p e) (List.mem_append_left _ (List.mem_map.mpr ⟨e,h,rfl⟩)),?_⟩
    intro v c ban a hit
    apply (oriented_proper w (old p v) a).mp
    apply properAll _ (List.mem_append_right _ (List.mem_filterMap.mpr _))
    exact ⟨v,List.mem_finRange v,(attached p _ _).mpr ⟨c,a,ban,hit,rfl⟩⟩
  · rintro ⟨base,bans⟩ e found
    rw [raw,List.mem_append,List.mem_map,List.mem_filterMap] at found
    rcases found with ⟨e,he,rfl⟩|⟨v,_,slot⟩
    · exact base e he
    · obtain ⟨c,a,ban,hit,rfl⟩ := (attached p v e).mp slot
      exact (oriented_proper w _ _).mpr (bans v c ban a hit)

def extend (p : Lists) (w : Fin p.graph.n → Nat) : Fin (order p) → Nat :=
  Fin.addCases w (fun x => ((missing p).get x).val)

@[simp] theorem extend_old (p : Lists) (w : Fin p.graph.n → Nat) (v : Fin p.graph.n) :
    extend p w (old p v)=w v := Fin.addCases_left v

@[simp] theorem extend_new (p : Lists) (w : Fin p.graph.n → Nat) (v : Fin (missing p).length) :
    extend p w (new p v)=((missing p).get v).val := Fin.addCases_right v

theorem extend_valid (p : Lists) (w : Solutions listsProblem p) : preAccepts (live p) (extend p w.val) := by
  have pins : ∀ i,extend p w.val i<3 ∧ ∀ c,fixed p i=some c → extend p w.val i=c.val := by
    intro i
    induction i using Fin.addCases with
    | left v =>
      rw [fixed_old p v,extend_old p w.val v]
      refine ⟨p.colors v _ (w.property.1 v),?_⟩
      intro c pin
      have h := (member_iff p v ⟨w.val v,p.colors v _ (w.property.1 v)⟩).mp (w.property.1 v)
      rw [(singleton_iff p v c).mp pin] at h
      exact congrArg Fin.val (beq_iff_eq.mp h)
    | right v =>
      rw [fixed_new p v,extend_new p w.val v]
      exact ⟨((missing p).get v).isLt,fun _ h => congrArg Fin.val (Option.some.inj h)⟩
  refine ⟨pins,(proper_iff p _).mpr ⟨?_,?_⟩⟩
  · intro e found
    change extend p w.val (old p e.1)≠extend p w.val (old p e.2)
    rw [extend_old p w.val e.1,extend_old p w.val e.2]
    exact w.property.2 e found
  · intro v c ban a found
    have pinned := (pins a).2 _ (anchor_fixed p _ _ found)
    have h := (member_iff p v ⟨w.val v,p.colors v _ (w.property.1 v)⟩).mp (w.property.1 v)
    rw [ban] at h
    rw [extend_old p w.val v,pinned]
    exact fun eq => (bne_iff_ne.mp h) (Fin.ext eq)

theorem restrict_valid (p : Lists) (nonempty : empty p=false) (w : Solutions precoloredProblem (live p)) :
    accepts p (w.val ∘ old p) := by
  have properBits := (proper_iff p w.val).mp w.property.2
  refine ⟨fun i => ?_,properBits.1⟩
  let c : Fin 3 := ⟨w.val (old p i),(w.property.1 _).1⟩
  apply (member_iff p i c).mpr
  cases classified : domain p i with
  | empty => exact False.elim (Bool.noConfusion (nonempty.symm.trans ((empty_iff p).mpr ⟨i,classified⟩)))
  | singleton pin =>
    have fixedAt : fixed p (old p i)=some pin := (fixed_old p i).trans ((singleton_iff p i pin).mpr classified)
    exact beq_iff_eq.mpr (Fin.ext ((w.property.1 _).2 _ fixedAt))
  | forbid banned =>
    obtain ⟨a,found⟩ := anchor_exists p i banned classified
    have pinned := (w.property.1 a).2 _ (anchor_fixed p banned a found)
    have unequal := properBits.2 i banned classified a found
    exact bne_iff_ne.mpr (fun same => unequal ((congrArg Fin.val same).trans pinned.symm))
  | full => rfl

def liveWitnesses (p : Lists) (possible : empty p=false) :
    WitnessEquiv (Solutions listsProblem p) (Solutions precoloredProblem (live p)) where
  encode w := ⟨extend p w.val,extend_valid p w⟩
  decode w := ⟨w.val ∘ old p,restrict_valid p possible w⟩
  decode_encode w := Subtype.ext (funext fun i => extend_old p w.val i)
  encode_decode w := Subtype.ext (funext fun i => by
    induction i using Fin.addCases with
    | left v => exact extend_old p (w.val ∘ old p) v
    | right v =>
      change extend p (w.val ∘ old p) (new p v)=w.val (new p v)
      rw [extend_new p (w.val ∘ old p) v]
      exact ((w.property.1 _).2 _ (fixed_new p v)).symm)

def impossible : Precolored :=
  ⟨⟨2,[(0,1)],by decide,by decide⟩,fun _ => some 0⟩

theorem impossible_rejects (w : Solutions precoloredProblem impossible) : False := by
  let a : Fin 2 := 0
  let b : Fin 2 := 1
  exact w.property.2 (a,b) (List.mem_cons_self)
    (((w.property.1 a).2 0 rfl).trans ((w.property.1 b).2 0 rfl).symm)

def reduction : ParsimoniousReduction listsProblem precoloredProblem where
  map p := if empty p then impossible else live p
  witnesses p := by
    cases flag : empty p <;> simp only [flag,Bool.false_eq_true,ite_false,ite_true]
    · exact liveWitnesses p flag
    · exact FiniteResolution.empty (empty_rejects p flag) impossible_rejects

theorem live_dimensions (p : Lists) :
    ((live p).graph.n,(live p).graph.edges.length)=(p.graph.n+(missing p).length,(raw p).eraseDups.length) := by
  have normalized : (edgeTape p).map PaletteTrim.pair=raw p := by
    change (List.pmap _ (raw p) (raw_forward p)).map PaletteTrim.pair=_
    rw [List.map_pmap]
    exact (List.pmap_eq_map (f:=id) (raw_forward p)).trans (List.map_id _)
  simp [live,PaletteTrim.graph,PaletteTrim.ordered,normalized]

/-- Each demanded color absent from the source pins requires one distinct
    new fixed-color vertex in the unary pin-and-edge layout. -/
theorem fresh_minimum (p : Lists) (pins : List (Fin 3))
    (covered : ∀ c,uses p c=true → (first p c).isNone=true → c∈pins) :
    (missing p).length≤pins.length := by
  have unique : (missing p).Nodup := (List.nodup_finRange 3).filter _
  apply unique.length_le_of_subset
  intro c h
  have reasons := (List.mem_filter.mp h).2
  obtain ⟨selected,absent⟩ := (Bool.and_eq_true _ _).mp reasons
  exact covered c selected absent

end NPFormal.ListPrecolorReduction
