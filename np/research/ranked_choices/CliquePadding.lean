import CliqueLowThreshold
import KnapsackDisjoint
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CliquePadding
open SubsetDuality (Instance problem)
open SubsetCountBounds (models equivalent_count)
open VertexSubsets (card clique)
open GraphComplements (edgeCount)

abbrev pad (g : SymmetricGraphs.Instance) (free : Nat) : SymmetricGraphs.Instance where
  n := g.n+free
  adjacent := Fin.addCases (fun u => Fin.addCases (g.adjacent u) (fun _ => false)) (fun _ _ => false)
  symmetric u v := by
    refine Fin.addCases (fun a => ?_) (fun a => ?_) u <;>
      refine Fin.addCases (fun b => ?_) (fun b => ?_) v <;>
      simp only [Fin.addCases_left,Fin.addCases_right,g.symmetric]

def target (g : SymmetricGraphs.Instance) (free : Nat) (k : Int) : Instance := ⟨pad g free,k⟩

theorem edge_list (g : SymmetricGraphs.Instance) (free : Nat) :
    (ThreeColorExtension.edges (pad g free)).Perm
      ((ThreeColorExtension.edges g).map (fun (u,v) => (u.castAdd free,v.castAdd free))) := by
  have different : ((ThreeColorExtension.edges g).map
      (fun (u,v) => (u.castAdd free,v.castAdd free))).Nodup := by
    apply (ThreeColorExtension.edges_unique g).map
    intro a b ne eq
    exact ne (Prod.ext (Fin.ext (congrArg (fun e => e.1.val) eq))
      (Fin.ext (congrArg (fun e => e.2.val) eq)))
  apply (List.perm_ext_iff_of_nodup (ThreeColorExtension.edges_unique _) different).mpr
  rintro ⟨u,v⟩
  rw [ThreeColorExtension.mem_edges]
  constructor
  · refine Fin.addCases (motive:=fun u => ∀ v, u.val<v.val ∧ (pad g free).adjacent u v=true →
      (u,v)∈(ThreeColorExtension.edges g).map (fun (a,b) => (a.castAdd free,b.castAdd free))) ?_ ?_ u v
    · intro a v
      refine Fin.addCases (fun b => ?_) (fun b => ?_) v
      · rintro ⟨lt,edge⟩
        have e : g.adjacent a b=true := by simpa only [pad,Fin.addCases_left] using edge
        exact List.mem_map.mpr ⟨(a,b),(ThreeColorExtension.mem_edges _ _ _).mpr ⟨lt,e⟩,rfl⟩
      · simp [pad]
    · intro a v h
      simp [pad] at h
  · rintro h
    obtain ⟨⟨a,b⟩,member,equal⟩ := List.mem_map.mp h
    change (a.castAdd free,b.castAdd free)=(u,v) at equal
    rw [← (Prod.mk.inj equal).1,← (Prod.mk.inj equal).2]
    have h := (ThreeColorExtension.mem_edges g a b).mp member
    exact ⟨h.1,by simpa only [pad,Fin.addCases_left] using h.2⟩

theorem edges_same (g : SymmetricGraphs.Instance) (free : Nat) :
    edgeCount (pad g free)=edgeCount g := by
  change (ThreeColorExtension.edges (pad g free)).length=(ThreeColorExtension.edges g).length
  simpa only [List.length_map] using (edge_list g free).length_eq

abbrev extend {n : Nat} (free : Nat) (w : Fin n → Bool) : Fin (n+free) → Bool :=
  Fin.addCases w (fun _ => false)

abbrev project {n free : Nat} (w : Fin (n+free) → Bool) : Fin n → Bool :=
  fun i => w (i.castAdd free)

theorem project_extend {n : Nat} (free : Nat) (w : Fin n → Bool) :
    project (extend free w)=w := by
  funext i
  simp

theorem card_extend {n : Nat} (free : Nat) (w : Fin n → Bool) : card (extend free w)=card w := by
  unfold card FiniteRegions.card
  rw [ILPFreePrefix.finRange_parts]
  simp [List.filter_append,List.filter_map,Function.comp_def]

theorem clique_extend (g : SymmetricGraphs.Instance) (free : Nat) (w : Fin g.n → Bool) :
    clique (pad g free) (extend free w) ↔ clique g w := by
  constructor
  · intro proper a b ne first second
    have distinct : a.castAdd free≠b.castAdd free :=
      fun eq => ne (Fin.ext (congrArg (fun i : Fin (g.n+free) => i.val) eq))
    have e := proper _ _ distinct (by simpa using first) (by simpa using second)
    simpa only [pad,Fin.addCases_left] using e
  · intro proper a b
    revert a b
    apply Fin.addCases
    · intro a
      apply Fin.addCases
      · intro b ne first second
        have distinct : a≠b := fun eq => ne (congrArg (Fin.castAdd free) eq)
        simpa [pad] using proper a b distinct (by simpa using first) (by simpa using second)
      · simp
    · intro a b
      simp

theorem unselected (g : SymmetricGraphs.Instance) (free : Nat) (w : Fin (g.n+free) → Bool)
    (proper : clique (pad g free) w) (large : 2≤card w) (j : Fin free) : w (j.natAdd g.n)=false := by
  apply Bool.eq_false_of_ne_true
  intro pick
  obtain ⟨v,ne,yes⟩ := CliqueSupport.other_selected w large (j.natAdd g.n)
  have impossible := proper (j.natAdd g.n) v ne pick yes
  simp [pad] at impossible

theorem extend_project (g : SymmetricGraphs.Instance) (free : Nat) (w : Fin (g.n+free) → Bool)
    (proper : clique (pad g free) w) (large : 2≤card w) : extend free (project w)=w := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp
  · simpa only [Fin.addCases_right] using (unselected g free w proper large j).symm

def largeCode (g : SymmetricGraphs.Instance) (free : Nat) (k : Int) (large : 2≤k) :
    WitnessEquiv (Solutions (problem .clique) ⟨g,k⟩) (Solutions (problem .clique) (target g free k)) where
  encode w := by
    let mask : Fin g.n → Bool := w.val
    have mass := card_extend free mask
    have fit : k≤(card mask : Int) := w.property.1
    exact ⟨extend free mask,⟨by change k≤(card (extend free mask) : Int); omega,
      (clique_extend g free mask).mpr w.property.2⟩⟩
  decode w := by
    let mask : Fin (g.n+free) → Bool := w.val
    have fit : k≤(card mask : Int) := w.property.1
    have proper : clique (pad g free) mask := w.property.2
    have eq := extend_project g free mask proper (Int.ofNat_le.mp (Int.le_trans large fit))
    have size := card_extend free (project mask)
    rw [eq] at size
    have extended : clique (pad g free) (extend free (project mask)) := by rw [eq]; exact proper
    exact ⟨project mask,⟨by change k≤(card (project mask) : Int); omega,
      (clique_extend g free _).mp extended⟩⟩
  decode_encode w := Subtype.ext (project_extend free w.val)
  encode_decode w := by
    let mask : Fin (g.n+free) → Bool := w.val
    have fit : k≤(card mask : Int) := w.property.1
    exact Subtype.ext (extend_project g free mask w.property.2 (Int.ofNat_le.mp (Int.le_trans large fit)))

theorem large_count (g : SymmetricGraphs.Instance) (free : Nat) (k : Int) (large : 2≤k) :
    models .clique (target g free k)=models .clique ⟨g,k⟩ := by
  classical
  let A := Solutions (problem .clique) ⟨g,k⟩
  letI : BEq A := ⟨fun a b => decide (a=b)⟩
  letI : LawfulBEq A := {eq_of_beq := of_decide_eq_true,rfl := of_decide_eq_self_eq_true _}
  exact (equivalent_count .clique (target g free k) (largeCode g free k large).symm
    (SubsetCountBounds.enumeration _ _)).trans
      (equivalent_count .clique ⟨g,k⟩ (WitnessEquiv.refl _) (SubsetCountBounds.enumeration _ _)).symm

theorem count_formula (g : SymmetricGraphs.Instance) (free : Nat) (k : Int) :
    models .clique (target g free k)=models .clique ⟨g,max k 2⟩+CliqueLowThreshold.smallMass (g.n+free) k := by
  rw [CliqueLowThreshold.count_decompose (target g free k)]
  exact congrArg (· + CliqueLowThreshold.smallMass (g.n+free) k)
    (large_count g free _ (Int.le_max_right _ _))

end NPFormal.CliquePadding
