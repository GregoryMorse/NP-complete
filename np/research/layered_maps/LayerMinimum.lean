import LayerReduction
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace Layered
open NPFormal FiniteDomainTables TableIncidence

open OrderedGraphSizes (NoLarger emitted)
open FiniteGraphCounts (Arc arcEnumeration arcEnumeration_length)

theorem arcs_le {n m : Nat} {e : Edges n} {g : Edges m} (f : Fin n → Fin m)
    (inj : ∀ a b, f a=f b → a=b) (lift : ∀ a b, e a b=true → g (f a) (f b)=true) :
    (HamiltonianBounds.arcs e).length ≤ (HamiltonianBounds.arcs g).length := by
  let sendArc : Arc e → Arc g := fun a =>
    ⟨(f a.val.1,f a.val.2),fun eq => a.property.1 (inj _ _ eq),lift _ _ a.property.2⟩
  have distinct : ((arcEnumeration e).values.map sendArc).Nodup := (arcEnumeration e).nodup.map sendArc (fun a b ne eq =>
    ne (Subtype.ext (Prod.ext (inj _ _ (congrArg (fun c : Arc g => c.val.1) eq))
      (inj _ _ (congrArg (fun c : Arc g => c.val.2) eq)))))
  have le := distinct.length_le_of_subset (l₂:=(arcEnumeration g).values)
    (fun b _ => (arcEnumeration g).complete b)
  simpa only [List.length_map,arcEnumeration_length] using le

variable (p : Instance) (a b : Layout p)

def includeVertex (h : ∀ i, a.extra i ≤ b.extra i) (x : Vertex p a) : Vertex p b :=
  ⟨x.1,x.2.1,⟨x.2.2.val,Nat.lt_of_lt_of_le x.2.2.isLt (Nat.succ_le_succ (h x.1))⟩⟩

theorem include_inj (h : ∀ i, a.extra i ≤ b.extra i) (x y : Vertex p a)
    (eq : includeVertex p a b h x=includeVertex p a b h y) : x=y := by
  obtain ⟨i,u,r⟩ := x
  obtain ⟨j,v,t⟩ := y
  have same : i=j := congrArg Sigma.fst eq
  subst j
  have pair := eq_of_heq (Sigma.mk.inj eq).2
  exact congrArg (Sigma.mk i) (Prod.ext (congrArg (fun z : Pick p b i => z.1) pair)
    (Fin.ext (congrArg (fun z : Pick p b i => z.2.val) pair)))

theorem monotone (h : ∀ i, a.extra i ≤ b.extra i)
    (subset : ∀ i j, a.edge i j=true → b.edge i j=true) :
    NoLarger (emitted (graph p a)) (emitted (graph p b)) := by
  let f := fun i => (ids p b).encode (includeVertex p a b h ((ids p a).decode i))
  have read i : (ids p b).decode (f i)=includeVertex p a b h ((ids p a).decode i) :=
    (ids p b).decode_encode _
  have inj (i j) (eq : f i=f j) : i=j := by
    have same := congrArg (ids p b).decode eq
    rw [read,read] at same
    have e := congrArg (ids p a).encode (include_inj p a b h _ _ same)
    rwa [(ids p a).encode_decode,(ids p a).encode_decode] at e
  have nd : ((List.finRange _).map f).Nodup := (List.nodup_finRange _).map f (fun i j ne e => ne (inj i j e))
  have le := nd.length_le_of_subset
    (l₂:=List.finRange (size p b)) (fun j _ => List.mem_finRange j)
  simp only [List.length_map,List.length_finRange] at le
  refine ⟨Nat.le_refl _,arcs_le id (fun _ _ h => h) subset,le,arcs_le f inj ?_⟩
  intro i j e
  change linked p a ((ids p a).decode i) ((ids p a).decode j)=true at e
  change linked p b ((ids p b).decode (f i)) ((ids p b).decode (f j))=true
  rw [read i,read j,linked_iff]
  rw [linked_iff] at e
  exact ⟨subset _ _ e.1,e.2⟩

theorem exactMinimum : NoLarger (emitted (graph p (single p))) (emitted (graph p b)) :=
  monotone p (single p) b (fun _ => Nat.zero_le _) (least p b.edge b.increasing b.keep b.rigid)

theorem strictFrontier (strict : ∃ k, 0<b.extra k) :
    ∃ k, NoLarger (emitted (graph p (double p k))) (emitted (graph p b)) := by
  obtain ⟨k,positive⟩ := strict
  refine ⟨k,monotone p (double p k) b ?_ (least p b.edge b.increasing b.keep b.rigid)⟩
  intro i
  by_cases eq : i=k
  · subst i; simp [double,base]; omega
  · simp [double,base,eq]

theorem exactEmitted (mode : GraphMapRelations.Mode) (x : Input)
    (live : CSPCNF.bad x.val.val=false) (other : Layout (core x)) :
    NoLarger (emitted ((finite mode).map x)) (emitted (graph (core x) other)) := by
  simp only [finite,emit,live,Bool.false_eq_true,dite_eq_right,not_false_eq_true]
  exact exactMinimum _ other

theorem strictEmitted (mode : GraphMapRelations.Mode) (x : Input)
    (live : CSPCNF.bad x.val.val=false) (other : Layout (core x)) (strict : ∃ k, 0<other.extra k) :
    ∃ k : Fin (order (core x)), NoLarger (emitted ((twice mode k.val).map x))
      (emitted (graph (core x) other)) := by
  obtain ⟨k,good⟩ := strictFrontier _ other strict
  have nonempty : order (core x)≠0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)
  refine ⟨k,?_⟩
  simp only [twice,emitTwice,live,Bool.false_eq_true,dite_eq_right,not_false_eq_true,nonempty,Nat.mod_eq_of_lt k.isLt]
  exact good

end Layered
