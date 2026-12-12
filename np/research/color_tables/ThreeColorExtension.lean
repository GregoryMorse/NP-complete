import ThreeColorWords
import SortedTourMask
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ThreeColorExtension
open ThreeColorWords

def extensionAdj (g : Graph) (parent : Option (Fin g.n)) : Fin (g.n+1) → Fin (g.n+1) → Bool :=
  Fin.lastCases (Fin.lastCases false (fun j => parent==some j))
    (fun i => Fin.lastCases (parent==some i) (g.adjacent i))

abbrev append (g : Graph) (parent : Option (Fin g.n)) : Graph where
  n := g.n+1
  adjacent := extensionAdj g parent
  symmetric a b := by
    refine Fin.lastCases (motive := fun a => ∀ b, extensionAdj g parent a b=extensionAdj g parent b a) ?_ ?_ a b
    · intro b
      refine Fin.lastCases ?_ (fun _ => ?_) b <;> simp [extensionAdj]
    · intro i b
      refine Fin.lastCases ?_ (fun j => ?_) b <;> simp [extensionAdj,g.symmetric]

def constraint (g : Graph) (parent : Option (Fin g.n)) (w : Word g) (c : Color) : Prop :=
  ∀ v, parent=some v → w v≠c

theorem valid (g : Graph) (parent : Option (Fin g.n)) (w : Word (append g parent)) :
    proper (append g parent) w ↔
      proper g (fun i => w i.castSucc) ∧ constraint g parent (fun i => w i.castSucc) (w (Fin.last g.n)) := by
  constructor
  · intro proper
    refine ⟨fun a b order edge => ?_,fun v linked neq => ?_⟩
    · exact proper a.castSucc b.castSucc order (by simpa [append,extensionAdj] using edge)
    · have h := proper v.castSucc (Fin.last g.n) v.isLt (by simp [append,extensionAdj,linked])
      exact h (congrArg Fin.val neq)
  · rintro ⟨old,last⟩ a b
    refine Fin.lastCases (motive := fun a => ∀ b, a.val<b.val → (append g parent).adjacent a b=true →
      (w a).val≠(w b).val) ?_ ?_ a b
    · intro j low
      have upper := j.isLt
      change g.n<j.val at low
      change j.val<g.n+1 at upper
      omega
    · intro i j
      refine Fin.lastCases (motive := fun j => i.castSucc.val<j.val →
        (append g parent).adjacent i.castSucc j=true → (w i.castSucc).val≠(w j).val) ?_ ?_ j
      · intro _ attached same
        have linked : parent=some i := by simpa [append,extensionAdj] using attached
        exact last i linked (Fin.ext same)
      · intro j low edge
        exact old i j low (by simpa [append,extensionAdj] using edge)

def split (g : Graph) (parent : Option (Fin g.n)) :
    WitnessEquiv (Models (append g parent)) (Σ w : Models g, {c // constraint g parent w.val c}) :=
  ((RawColorRank.lastDigit g.n 3).restrict _ (fun v => proper g v.2 ∧ constraint g parent v.2 v.1)
    (valid g parent)).trans {
      encode w := ⟨⟨w.val.2,w.property.1⟩,⟨w.val.1,w.property.2⟩⟩
      decode w := ⟨(w.2.val,w.1.val),w.1.property,w.2.property⟩
      decode_encode _ := rfl
      encode_decode _ := rfl }

def isolate (g : Graph) : WitnessEquiv (Models (append g none)) (Models g × Color) :=
  (split g none).trans {
    encode w := (w.1,w.2.val)
    decode w := ⟨w.1,⟨w.2,by simp [constraint]⟩⟩
    encode_decode _ := rfl
    decode_encode _ := rfl }

def leaf (g : Graph) (parent : Fin g.n) : WitnessEquiv (Models (append g (some parent))) (Models g × Bool) :=
  let allowed (w : Models g) : WitnessEquiv {c // constraint g (some parent) w.val c}
      {c // w.val parent≠c} :=
    (WitnessEquiv.refl _).restrict _ _ (by intro c; simp [constraint,WitnessEquiv.refl])
  let choices (w : Models g) := (allowed w).trans (binaryChoice (w.val parent))
  (split g (some parent)).trans {
    encode w := (w.1,(choices w.1).encode w.2)
    decode w := ⟨w.1,(choices w.1).decode w.2⟩
    encode_decode w := Prod.ext rfl ((choices w.1).encode_decode w.2)
    decode_encode w := by rw [(choices w.1).decode_encode w.2] }

def edges (g : Graph) : List (Fin g.n × Fin g.n) := FiniteGraphCounts.edges g.adjacent

theorem mem_edges (g : Graph) (u v : Fin g.n) :
    (u,v)∈edges g ↔ u.val<v.val ∧ g.adjacent u v=true :=
  RawColorCNF.mem_edges ⟨g,3⟩ u v

theorem edges_unique (g : Graph) : (edges g).Nodup :=
  (SortedTourMask.pairs_distinct g.n).filter _

def liftEdge {n : Nat} (e : Fin n × Fin n) : Fin (n+1) × Fin (n+1) :=
  (e.1.castSucc,e.2.castSucc)

def added {n : Nat} (p : Option (Fin n)) : List (Fin (n+1) × Fin (n+1)) :=
  p.toList.map (fun v => (v.castSucc,Fin.last n))

theorem extend_edges (g : Graph) (p : Option (Fin g.n)) :
    (edges (append g p)).Perm ((edges g).map liftEdge ++ added p) := by
  have front : ((edges g).map liftEdge).Nodup :=
    (edges_unique g).map _ (fun a b different equal => different (Prod.ext
      (Fin.ext (congrArg (fun e => e.1.val) equal)) (Fin.ext (congrArg (fun e => e.2.val) equal))))
  have tail : (added p).Nodup := by cases p <;> simp [added]
  have separate : ∀ a∈(edges g).map liftEdge,∀ b∈added p,a≠b := by
    rintro a ha b hb rfl
    obtain ⟨⟨u,v⟩,_,eq⟩ := List.mem_map.mp ha
    have last : ∃ t : Fin g.n, a=(t.castSucc,Fin.last g.n) := by
      cases p with
      | none => simp [added] at hb
      | some t => exact ⟨t,by simpa [added,eq_comm] using hb⟩
    obtain ⟨t,h⟩ := last
    have bad : v.val=g.n := congrArg (fun e => e.2.val) (eq.trans h)
    have := v.isLt
    omega
  apply (List.perm_ext_iff_of_nodup (edges_unique _) (List.nodup_append.mpr ⟨front,tail,separate⟩)).mpr
  rintro ⟨u,v⟩
  let good (u v : Fin (g.n+1)) : Prop :=
    (u.val<v.val ∧ extensionAdj g p u v=true) ↔
      (u,v)∈(edges g).map liftEdge ∨ (u,v)∈added p
  rw [mem_edges,List.mem_append]
  change good u v
  refine Fin.lastCases (motive := fun a => ∀ b,good a b) ?_ ?_ u v
  · intro j
    have no : ¬g.n<j.val := by have bound := j.isLt; omega
    simp only [good,Fin.val_last,no,false_and,false_iff]
    rintro (ha | ha)
    · obtain ⟨⟨x,y⟩,_,eq⟩ := List.mem_map.mp ha
      have bad : x.val=g.n := congrArg (fun e => e.1.val) eq
      have := x.isLt
      omega
    · cases p with
      | none => simp [added] at ha
      | some t =>
        have eq : (t.castSucc,Fin.last g.n)=(Fin.last g.n,j) := by simpa [added,eq_comm] using ha
        have bad : t.val=g.n := congrArg (fun e => e.1.val) eq
        have := t.isLt
        omega
  · intro i j
    refine Fin.lastCases (motive := fun j => good i.castSucc j) ?_ ?_ j
    · have front : (i.castSucc,Fin.last g.n)∉(edges g).map liftEdge := by
        intro h
        obtain ⟨⟨x,y⟩,_,eq⟩ := List.mem_map.mp h
        have bad : y.val=g.n := congrArg (fun e => e.2.val) eq
        have := y.isLt
        omega
      simp only [good,front,false_or,extensionAdj,Fin.lastCases_castSucc,Fin.lastCases_last,
        Fin.val_castSucc,Fin.val_last,i.isLt,true_and]
      cases p with
      | none => simp [added]
      | some pinned =>
        simp only [added,Option.toList_some,List.map_cons,List.map_nil,List.mem_singleton,
          Prod.mk.injEq,and_true,beq_iff_eq,Option.some.injEq]
        exact ⟨fun h => congrArg Fin.castSucc h.symm,fun h => Fin.ext (congrArg Fin.val h).symm⟩
    · intro j
      have tail : (i.castSucc,j.castSucc)∉added p := by
        cases p with
        | none => simp [added]
        | some t =>
          intro h
          have eq : (t.castSucc,Fin.last g.n)=(i.castSucc,j.castSucc) := by
            simpa [added,eq_comm] using h
          have bad : g.n=j.val := congrArg (fun e => e.2.val) eq
          have := j.isLt
          omega
      simp only [good,extensionAdj,Fin.lastCases_castSucc,tail,or_false,List.mem_map,Fin.val_castSucc]
      constructor
      · intro existsEdge
        exact ⟨(i,j),(mem_edges g i j).mpr existsEdge,rfl⟩
      · rintro ⟨⟨a,b⟩,member,equal⟩
        have eqA : a=i := Fin.ext (congrArg (fun e => e.1.val) equal)
        have eqB : b=j := Fin.ext (congrArg (fun e => e.2.val) equal)
        exact eqA ▸ eqB ▸ (mem_edges g a b).mp member

theorem edge_count (g : Graph) (p : Option (Fin g.n)) :
    (edges (append g p)).length=(edges g).length+p.isSome.toNat := by
  rw [(extend_edges g p).length_eq,List.length_append,List.length_map]
  cases p <;> rfl

end NPFormal.ThreeColorExtension
