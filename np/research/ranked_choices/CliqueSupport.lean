import SubsetCountBounds
import ThreeColorExtension
import NPFormal.SupportCompression
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CliqueSupport
open SubsetDuality (Instance problem valid)
open VertexSubsets (card clique)
open GraphComplements (edgeCount)
open FiniteGraphCounts (Arc arcEnumeration arcEnumeration_length doubled)
open SupportCompression (selected)

def endpoints (g : SymmetricGraphs.Instance) : List (Fin g.n) :=
  (ThreeColorExtension.edges g).flatMap fun (u,v) => [u,v]

def live (g : SymmetricGraphs.Instance) (v : Fin g.n) : Bool := (endpoints g).contains v

abbrev order (g : SymmetricGraphs.Instance) := SupportCompression.size (live g)

def slots (g : SymmetricGraphs.Instance) :
    WitnessEquiv {i : Fin g.n // live g i=true} (Fin (order g)) := (selected (live g)).index

abbrev original (g : SymmetricGraphs.Instance) (i : Fin (order g)) : Fin g.n := ((slots g).decode i).val

theorem original_slot (g : SymmetricGraphs.Instance) (i : {i : Fin g.n // live g i=true}) :
    original g ((slots g).encode i)=i.val := congrArg Subtype.val ((slots g).decode_encode i)

theorem original_injective (g : SymmetricGraphs.Instance) {a b : Fin (order g)}
    (same : original g a=original g b) : a=b := by
  have eq := congrArg (slots g).encode (Subtype.ext same)
  simpa only [(slots g).encode_decode] using eq

theorem endpoint_live (g : SymmetricGraphs.Instance) (u v : Fin g.n)
    (different : u≠v) (edge : g.adjacent u v=true) : live g u=true := by
  apply List.contains_iff_mem.mpr
  unfold endpoints
  by_cases before : u.val<v.val
  · exact List.mem_flatMap.mpr ⟨(u,v),(ThreeColorExtension.mem_edges _ _ _).mpr ⟨before,edge⟩,by simp⟩
  · have ne : u.val≠v.val := fun same => different (Fin.ext same)
    have rev := (ThreeColorExtension.mem_edges g v u).mpr ⟨by omega,(g.symmetric _ _).trans edge⟩
    exact List.mem_flatMap.mpr ⟨(v,u),rev,by simp⟩

theorem order_bound (g : SymmetricGraphs.Instance) : order g≤g.n ∧ order g≤2*edgeCount g := by
  have mass : order g=((List.finRange g.n).filter (live g)).length :=
    FiniteModels.filterEnumeration_length _ _
  have distinct : ((List.finRange g.n).filter (live g)).Nodup := (List.nodup_finRange g.n).filter (live g)
  have inEndpoints : (List.finRange g.n).filter (live g) ⊆ endpoints g := by
    intro v h
    exact List.contains_iff_mem.mp (List.mem_filter.mp h).2
  have length : (endpoints g).length=2*edgeCount g := by
    change ((ThreeColorExtension.edges g).flatMap (fun (u,v) => [u,v])).length=
      2*(ThreeColorExtension.edges g).length
    induction ThreeColorExtension.edges g with
    | nil => rfl
    | cons e es ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]
      omega
  rw [mass]
  exact ⟨by simpa only [List.length_finRange] using List.length_filter_le (live g) (List.finRange g.n),
    Nat.le_trans (List.Nodup.length_le_of_subset distinct inEndpoints) (Nat.le_of_eq length)⟩

abbrev core (g : SymmetricGraphs.Instance) : SymmetricGraphs.Instance where
  n := order g
  adjacent a b := g.adjacent (original g a) (original g b)
  symmetric _ _ := g.symmetric _ _

def arcCode (g : SymmetricGraphs.Instance) : WitnessEquiv (Arc g.adjacent) (Arc (core g).adjacent) where
  encode e := by
    let a : {i : Fin g.n // live g i=true} := ⟨e.val.1,endpoint_live g _ _ e.property.1 e.property.2⟩
    let b : {i : Fin g.n // live g i=true} := ⟨e.val.2,
      endpoint_live g _ _ e.property.1.symm ((g.symmetric _ _).trans e.property.2)⟩
    refine ⟨((slots g).encode a,(slots g).encode b),?_,?_⟩
    · intro same
      have eq := congrArg (original g) same
      rw [original_slot,original_slot] at eq
      exact e.property.1 eq
    · change g.adjacent (original g ((slots g).encode a)) (original g ((slots g).encode b))=true
      simpa only [original_slot] using e.property.2
  decode e := ⟨(original g e.val.1,original g e.val.2),
    fun same => e.property.1 (original_injective g same),e.property.2⟩
  decode_encode e := by
    apply Subtype.ext
    apply Prod.ext <;> apply original_slot
  encode_decode e := by
    apply Subtype.ext
    apply Prod.ext
    · change (slots g).encode ((slots g).decode e.val.1)=e.val.1
      exact (slots g).encode_decode _
    · change (slots g).encode ((slots g).decode e.val.2)=e.val.2
      exact (slots g).encode_decode _

theorem edges_same (g : SymmetricGraphs.Instance) : edgeCount (core g)=edgeCount g := by
  classical
  let A := Arc (core g).adjacent
  letI : BEq A := ⟨fun a b => decide (a=b)⟩
  letI : LawfulBEq A := {eq_of_beq := of_decide_eq_true,rfl := of_decide_eq_self_eq_true _}
  have eq := witness_count_eq (arcCode g) (arcEnumeration g.adjacent) (arcEnumeration (core g).adjacent)
  rw [arcEnumeration_length,arcEnumeration_length,doubled _ g.symmetric,doubled _ (core g).symmetric] at eq
  change edgeCount g*2=edgeCount (core g)*2 at eq
  omega

def project (g : SymmetricGraphs.Instance) (w : Fin g.n → Bool) : Fin (order g) → Bool :=
  SupportCompression.restrict (live g) w

def extend (g : SymmetricGraphs.Instance) (w : Fin (order g) → Bool) : Fin g.n → Bool :=
  SupportCompression.join (live g) (w,fun _ => false)

def Supported (g : SymmetricGraphs.Instance) (w : Fin g.n → Bool) : Prop :=
  ∀ i,w i=true → live g i=true

theorem project_extend (g : SymmetricGraphs.Instance) (w : Fin (order g) → Bool) :
    project g (extend g w)=w := by
  exact congrArg Prod.fst ((SupportCompression.split (live g)).encode_decode (w,fun _ => false))

theorem extend_supported (g : SymmetricGraphs.Instance) (w : Fin (order g) → Bool) :
    Supported g (extend g w) := by
  intro i pick
  by_cases h : live g i=true
  · exact h
  · simp [extend,SupportCompression.join,h] at pick

theorem extend_project (g : SymmetricGraphs.Instance) (w : Fin g.n → Bool) (h : Supported g w) :
    extend g (project g w)=w := by
  have zeros : SupportCompression.restrict (fun i => !live g i) w=(fun _ => false) := by
    funext j
    let x := (selected (fun i => !live g i)).index.decode j
    have off : live g x.val≠true := by simpa using x.property
    exact Bool.eq_false_of_ne_true (fun pick => off (h _ pick))
  have expanded := (SupportCompression.split (live g)).decode_encode w
  change SupportCompression.join (live g) (project g w,SupportCompression.restrict (fun i => !live g i) w)=w at expanded
  rw [zeros] at expanded
  exact expanded

def selectedCode (g : SymmetricGraphs.Instance) (w : Fin g.n → Bool) (h : Supported g w) :
    WitnessEquiv {i : Fin g.n // w i=true} {j : Fin (order g) // project g w j=true} where
  encode i := ⟨(slots g).encode ⟨i.val,h _ i.property⟩,by
    change w (original g ((slots g).encode ⟨i.val,h _ i.property⟩))=true
    simpa only [original_slot] using i.property⟩
  decode j := ⟨original g j.val,j.property⟩
  decode_encode i := by apply Subtype.ext; apply original_slot
  encode_decode j := by
    apply Subtype.ext
    exact (slots g).encode_decode j.val

theorem card_project (g : SymmetricGraphs.Instance) (w : Fin g.n → Bool) (h : Supported g w) :
    card (project g w)=card w := by
  have eq := witness_count_eq (selectedCode g w h) (selected w) (selected (project g w))
  simpa only [selected,FiniteModels.filterEnumeration_length,finEnumeration,card,FiniteRegions.card] using eq.symm

theorem clique_project (g : SymmetricGraphs.Instance) (w : Fin g.n → Bool) (h : Supported g w) :
    clique (core g) (project g w) ↔ clique g w := by
  constructor
  · intro proper u v ne a b
    let i := (slots g).encode ⟨u,h u a⟩
    let j := (slots g).encode ⟨v,h v b⟩
    have ui : original g i=u := by simp only [i,original,(slots g).decode_encode]
    have vj : original g j=v := by simp only [j,original,(slots g).decode_encode]
    have diff : i≠j := fun same => ne (ui.symm.trans ((congrArg (original g) same).trans vj))
    have edge := proper i j diff (by change w (original g i)=true; rwa [ui])
      (by change w (original g j)=true; rwa [vj])
    change g.adjacent (original g i) (original g j)=true at edge
    rwa [ui,vj] at edge
  · intro proper i j diff a b
    exact proper (original g i) (original g j) (fun same => diff (original_injective g same)) a b

theorem other_selected {n : Nat} (w : Fin n → Bool) (many : 2≤card w) (u : Fin n) :
    ∃ v, u≠v ∧ w v=true := by
  classical
  apply Classical.byContradiction
  intro no
  have inside : (List.finRange n).filter w ⊆ [u] := by
    intro v hv
    have yes := (List.mem_filter.mp hv).2
    simp only [List.mem_singleton]
    exact Classical.byContradiction (fun different => no ⟨v,fun same => different same.symm,yes⟩)
  have le := List.Nodup.length_le_of_subset ((List.nodup_finRange n).filter w) inside
  change card w≤1 at le
  omega

theorem large_supported (g : SymmetricGraphs.Instance) (w : Fin g.n → Bool)
    (proper : clique g w) (many : 2≤card w) : Supported g w := by
  intro u pick
  obtain ⟨v,ne,yes⟩ := other_selected w many u
  exact endpoint_live g u v ne (proper u v ne pick yes)

def output (p : Instance) : Instance := ⟨core p.graph,p.bound⟩

def largeCode (p : Instance) (lower : 2≤p.bound) :
    WitnessEquiv (Solutions (problem .clique) p) (Solutions (problem .clique) (output p)) where
  encode w := by
    have fits : p.bound≤(card w.val : Int) := w.property.1
    have h := large_supported p.graph w.val w.property.2 (by omega)
    have size := card_project p.graph w.val h
    exact ⟨project p.graph w.val,⟨by change p.bound≤(card (project p.graph w.val) : Int); omega,
      (clique_project _ _ h).mpr w.property.2⟩⟩
  decode w := by
    let full := extend p.graph w.val
    have h := extend_supported p.graph w.val
    have eq := project_extend p.graph w.val
    have sizes := card_project p.graph full h
    rw [eq] at sizes
    have proper := (clique_project p.graph full h).mp (eq ▸ w.property.2)
    exact ⟨full,⟨by rw [← sizes]; exact w.property.1,proper⟩⟩
  decode_encode w := by
    have fits : p.bound≤(card w.val : Int) := w.property.1
    exact Subtype.ext (extend_project p.graph w.val (large_supported _ _ w.property.2 (by omega)))
  encode_decode w := Subtype.ext (project_extend p.graph w.val)

theorem large_count (p : Instance) (lower : 2≤p.bound) :
    SubsetCountBounds.models .clique p=SubsetCountBounds.models .clique (output p) := by
  classical
  let A := Solutions (problem .clique) (output p)
  letI : BEq A := ⟨fun a b => decide (a=b)⟩
  letI : LawfulBEq A := {eq_of_beq := of_decide_eq_true,rfl := of_decide_eq_self_eq_true _}
  exact (SubsetCountBounds.equivalent_count .clique p (largeCode p lower) (SubsetCountBounds.enumeration _ _)).trans
    (SubsetCountBounds.equivalent_count .clique (output p) (WitnessEquiv.refl _) (SubsetCountBounds.enumeration _ _)).symm

end NPFormal.CliqueSupport
