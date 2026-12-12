import ComponentCompiler
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PairedCover.Small
open ClauseFrontier Blocks FiniteRegions
variable {n : Nat}

abbrev Perm (n : Nat) := WitnessEquiv (Fin n) (Fin n)

def relabel (s : Perm n) (l : Literal n) : Literal n := ⟨s.encode l.index,l.positive⟩
def permute (s : Perm n) (t : Tape n) : Tape n := t.map (List.map (relabel s))

theorem permute_price (s : Perm n) (t : Tape n) :
    (permute s t).length=t.length ∧
    ClauseFrontier.occurrences (permute s t)=ClauseFrontier.occurrences t ∧
    width (permute s t)=width t := by
  simp [permute,width,ClauseFrontier.occurrences,Function.comp_def]

theorem permute_weight (s : Perm n) (x : Word n) : chosen (restrict (relabel s) x)=chosen x := by
  let indices := List.finRange n
  have nodup : indices.Nodup := List.nodup_finRange _
  have unique : (indices.map s.encode).Nodup :=
    nodup.map s.encode (fun _ _ ne eq => ne (s.encode_injective eq))
  have perm : (indices.map s.encode).Perm indices := by
    refine (List.perm_ext_iff_of_nodup unique nodup).mpr ?_
    intro i
    exact ⟨fun _ => List.mem_finRange _,fun _ =>
      List.mem_map.mpr ⟨s.decode i,List.mem_finRange _,s.encode_decode i⟩⟩
  have eq (i : Fin n) : localSum (restrict (relabel s) x) i=localSum x (s.encode i) := by
    simp only [localSum,read_restrict,relabel]
  rw [chosen_split,chosen_split,mass_congr _ _ _ eq]
  exact ((congrArg List.sum (List.map_map ..)).symm.trans (perm.map (localSum x)).sum_nat)

theorem permute_accepts (s : Perm n) (t : Tape n) (x : Word n) :
    accepts (permute s t) x ↔ accepts t (restrict (relabel s) x) := by
  simp only [accepts,permute,List.forall_mem_map,permute_weight,
    mapped (relabel s) x (restrict (relabel s) x) (fun l => (read_restrict _ _ l).symm)]

theorem unpermute (s : Perm n) (x : Word n) :
    restrict (relabel s) (restrict (relabel s.symm) x)=x := by
  apply ext_read
  intro l
  simp only [read_restrict,relabel,WitnessEquiv.symm,s.decode_encode]

theorem permute_optimal (s : Perm n) {t : Tape n} (best : Optimal t) : Optimal (permute s t) := by
  intro ys eq
  have reverse (x : Word n) : accepts (permute s.symm ys) x ↔ accepts t x := by
    rw [permute_accepts,eq,permute_accepts,unpermute]
  obtain ⟨num,inc,wid⟩ := best _ reverse
  obtain ⟨a,b,c⟩ := permute_price s t
  obtain ⟨d,e,f⟩ := permute_price s.symm ys
  omega

theorem encoded_restrict (s : Perm n) (a : Fin n → Bool) :
    restrict (relabel s) (encode a) = encode (a ∘ s.encode) := by
  apply ext_read
  intro l
  rw [read_restrict,read_encode,read_encode]
  rfl

/-- Components can be interleaved. The single hypothesis permits
reordering clauses and semantics-preserving preprocessing as well. -/
theorem move {src dst : Tape n} (s : Perm n) {t : Tape n}
    (h : Certified ⟨n,src⟩ t)
    (same : ∀ a, eval dst a=eval src (a ∘ s.encode)) :
    Certified ⟨n,dst⟩ (permute s t) := by
  refine ⟨?_,?_,permute_optimal s h.optimum⟩
  · intro w
    change Word n at w
    apply (selected_iff ⟨n,dst⟩ w).trans
    apply Iff.trans _ (permute_accepts s t w).symm
    apply Iff.trans _ (h.same _)
    apply Iff.trans _ (selected_iff ⟨n,src⟩ _).symm
    constructor
    · rintro ⟨a,ok,rfl⟩
      exact ⟨_,(truth src _).mp ((same a) ▸ (truth dst _).mpr ok),(encoded_restrict s a).symm⟩
    · rintro ⟨b,ok,e⟩
      let a := b ∘ s.decode
      have back : a ∘ s.encode=b := by funext i; simp [a,Function.comp_def,s.decode_encode]
      refine ⟨a,(truth dst a).mp ?_,?_⟩
      · rw [same,back]
        exact (truth src _).mpr ok
      · have rev : encode a=restrict (relabel s.symm) (encode b) :=
          (encoded_restrict s.symm b).symm
        exact rev.trans ((congrArg (restrict (relabel s.symm)) e).trans (unpermute s.symm w))
  · intro r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    apply (h.simple q hq).map
    rintro ⟨i,u⟩ ⟨j,v⟩ ne eq
    exact ne (congr (congrArg Literal.mk (s.encode_injective (congrArg Literal.index eq) : i=j))
      (show u=v from congrArg Literal.positive eq))

def cycle (k : Nat) (large : 2≤k) : Compiled (Cycle.ring k) where
  tests := supports (Cycle.ring k)
  valid := ⟨fun _ => Iff.rfl,clean_support _,cycle_optimal large⟩
  live := true
  existence := ⟨fun _ => ⟨_,Cycle.constants false⟩,fun _ => rfl⟩

def monotone (p : CNF) (a : Fin p.n → Bool) (sat : p.Satisfied a)
    (all : ∀ r∈rows p,∀ l∈r,l.eval a=true) : Compiled p where
  tests := supports p
  valid := by
    refine ⟨fun _ => Iff.rfl,clean_support _,?_⟩
    intro ys same
    have h := semantic_optimum p ys (unate p a all) (fun w => (same w).symm)
    exact ⟨h.count,h.mass,h.widest⟩
  live := true
  existence := ⟨fun _ => ⟨_,sat⟩,fun _ => rfl⟩

end NPFormal.PairedCover.Small
