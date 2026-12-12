import SelectorRowWord
import SelectorPathDecode

namespace NPFormal.SelectorTargetWord

open SelectorLabels SelectorGraph SelectorIncidence SelectorWalk SelectorRowWord SelectorSuffix SelectorPathDecode
open PermutationMatrix HamiltonianMatrix

def exteriorWord {p k : Nat} (order : Fin k → Fin k) : List (Vertex p k) :=
  (List.finRange k).map (fun i => .exterior (order i))

def outsideWord {p k : Nat} (chosen : Fin p) (order : Fin k → Fin k) : List (Vertex p k) :=
  .port chosen false :: (exteriorWord order ++ [.port chosen true])

def headWord {p k : Nat} (chosen : Fin p) : List (Vertex p k) :=
  .connector 0 :: rowsFrom chosen 0

def targetWord {p k : Nat} (chosen : Fin p) (order : Fin k → Fin k) : List (Vertex p k) :=
  headWord chosen ++ outsideWord chosen order

/-- Executable labeled tour with the same vertex IDs as the compact emitter. -/
def encodeWord {p k : Nat} (chosen : Fin p) (order : Fin k → Fin k) :
    List (Fin (TargetOrder p k)) :=
  (targetWord chosen order).map label

theorem exteriorWord_length {p k : Nat} (order : Fin k → Fin k) :
    (exteriorWord (p:=p) order).length=k := by
  simp [exteriorWord]

theorem exteriorWord_at {p k : Nat} (order : Fin k → Fin k) (i : Fin k) :
    (exteriorWord (p:=p) order)[i.val]'(by rw [exteriorWord_length]; exact i.isLt) = .exterior (order i) := by
  simp [exteriorWord]

private theorem exterior_mem {p k : Nat} (order : Permutation k) (v : Vertex p k) :
    v ∈ exteriorWord order.val ↔ ∃ x : Fin k, v = .exterior x := by
  constructor
  · intro mem
    obtain ⟨i,_,hit⟩ := List.mem_map.mp mem
    exact ⟨order.val i,hit.symm⟩
  · rintro ⟨u,rfl⟩
    obtain ⟨i,hit⟩ := order.property.2 u
    exact List.mem_map.mpr ⟨i,List.mem_finRange i,by simp [hit]⟩

theorem outsideWord_mem {p k : Nat} (chosen : Fin p) (order : Permutation k) (v : Vertex p k) :
    v ∈ outsideWord chosen order.val ↔ externalRegion chosen v = true := by
  cases v with
  | connector c => simp [outsideWord,exterior_mem,externalRegion]
  | row i s => simp [outsideWord,exterior_mem,externalRegion]
  | port i exit => cases exit <;> simp [outsideWord,exterior_mem,externalRegion]
  | exterior u => simp [outsideWord,exterior_mem,externalRegion]

private theorem outsideWord_nodup {p k : Nat} (chosen : Fin p) (order : Permutation k) :
    (outsideWord chosen order.val).Nodup := by
  have payload : (exteriorWord (p:=p) order.val).Nodup :=
    (List.nodup_finRange k).map _ (fun i j different eq =>
      different (order.property.1 _ _ (Vertex.exterior.inj eq)))
  refine List.nodup_cons.mpr ⟨?_,?_⟩
  · simp [exterior_mem]
  · apply List.nodup_append.mpr
    refine ⟨payload,by simp,?_⟩
    intro u inPayload v atExit equality
    subst v
    have exteriorRole := (exterior_mem order u).mp inPayload
    rcases exteriorRole with ⟨x,hit⟩
    simp [hit] at atExit

theorem targetWord_nodup {p k : Nat} (chosen : Fin p) (order : Permutation k) :
    (targetWord chosen order.val).Nodup := by
  change (.connector 0 :: (rowsFrom chosen 0 ++ outsideWord chosen order.val)).Nodup
  apply List.nodup_cons.mpr
  constructor
  · intro conflict
    rcases List.mem_append.mp conflict with inRows | inOutside
    · obtain ⟨i,_,hit⟩ := (rowsFrom_mem chosen 0 (.connector 0)).mp inRows
      have impossible : (0 : Fin (p+1))=i.succ := (rowBlock_mem chosen i _).mp hit
      have value := congrArg Fin.val impossible
      change 0=i.val+1 at value
      omega
    · have impossible := (outsideWord_mem chosen order _).mp inOutside
      simp [externalRegion] at impossible
  · apply List.nodup_append.mpr
    refine ⟨rowsFrom_nodup chosen 0,outsideWord_nodup chosen order,?_⟩
    intro u inRows v inOutside same
    subst v
    obtain ⟨i,_,mem⟩ := (rowsFrom_mem chosen 0 u).mp inRows
    have here := (rowBlock_mem chosen i u).mp mem
    have there := (outsideWord_mem chosen order u).mp inOutside
    cases u with
    | connector c => simp [externalRegion] at there
    | row j s => simp [externalRegion] at there
    | port j exit =>
      have selected : j=chosen := by simpa [externalRegion] using there
      exact (here.2 (here.1.symm.trans selected)).elim
    | exterior u => exact here.elim

theorem targetWord_complete {p k : Nat} (chosen : Fin p) (order : Permutation k) (v : Vertex p k) :
    v ∈ targetWord chosen order.val := by
  change v ∈ .connector 0 :: (rowsFrom chosen 0 ++ outsideWord chosen order.val)
  apply List.mem_cons.mpr
  cases v with
  | connector c =>
    by_cases atRoot : c=0
    · exact Or.inl (congrArg Vertex.connector atRoot)
    · apply Or.inr
      apply List.mem_append_left
      have nonzero : c.val≠0 := by intro z; exact atRoot (Fin.ext z)
      have bound := c.isLt
      let i : Fin p := ⟨c.val-1, by omega⟩
      have agrees : c=i.succ := Fin.ext (by change c.val=c.val-1+1; omega)
      exact (rowsFrom_mem chosen 0 _).mpr ⟨i,Nat.zero_le _,(rowBlock_mem chosen i _).mpr agrees⟩
  | row j s =>
    exact Or.inr (List.mem_append_left _ ((rowsFrom_mem chosen 0 _).mpr
      ⟨j,Nat.zero_le _,(rowBlock_mem chosen j _).mpr rfl⟩))
  | port j exit =>
    apply Or.inr
    by_cases selected : j=chosen
    · exact List.mem_append_right _ ((outsideWord_mem chosen order _).mpr (by simp [externalRegion,selected]))
    · exact List.mem_append_left _ ((rowsFrom_mem chosen 0 _).mpr
        ⟨j,Nat.zero_le _,(rowBlock_mem chosen j _).mpr ⟨rfl,selected⟩⟩)
  | exterior x =>
    exact Or.inr (List.mem_append_right _ ((outsideWord_mem chosen order _).mpr rfl))

theorem encodeWord_nodup {p k : Nat} (chosen : Fin p) (order : Permutation k) :
    (encodeWord chosen order.val).Nodup :=
  (targetWord_nodup chosen order).map label (fun _ _ different same => different (label_injective same))

theorem encodeWord_complete {p k : Nat} (chosen : Fin p) (order : Permutation k)
    (u : Fin (TargetOrder p k)) : u ∈ encodeWord chosen order.val := by
  obtain ⟨v,name⟩ := label_surjective u
  exact List.mem_map.mpr ⟨v,targetWord_complete chosen order v,name⟩

theorem encodeWord_size {p k : Nat} (chosen : Fin p) (order : Permutation k) :
    (encodeWord chosen order.val).length=TargetOrder p k := by
  have bound := (encodeWord_nodup chosen order).length_le_of_subset
    (l₂:=List.finRange (TargetOrder p k)) (fun v _ => List.mem_finRange v)
  have covers := (List.nodup_finRange (TargetOrder p k)).length_le_of_subset
    (l₂:=encodeWord chosen order.val) (fun v _ => encodeWord_complete chosen order v)
  rw [List.length_finRange] at bound covers
  exact Nat.le_antisymm bound covers

private theorem exterior_walk {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (room : 2 ≤ k) (path : SourcePath pairs outside room) :
    WalkBetween (EmittedEdge pairs outside) (.port path.chosen false)
      (exteriorWord path.order.val) (.port path.chosen true) := by
  let enter : Vertex p k := .port path.chosen false
  let leave : Vertex p k := .port path.chosen true
  let payload := exteriorWord (p:=p) path.order.val
  let w := enter :: (payload ++ [leave])
  have payloadSize : payload.length=k := exteriorWord_length path.order.val
  have wordSize : w.length=k+2 := by simp [w,payloadSize]
  have atPayload (i : Nat) (inside : i<k) :
      w[i+1]'(by rw [wordSize]; omega) = .exterior (path.order.val ⟨i,inside⟩) := by
    change (payload ++ [leave])[i]'(by simp [payloadSize]; omega) = _
    rw [List.getElem_append_left (by rwa [payloadSize])]
    exact exteriorWord_at path.order.val ⟨i,inside⟩
  apply of_indexed
  intro i bound
  change i+1<w.length at bound
  rw [wordSize] at bound
  change EmittedEdge pairs outside (w[i]'(by rw [wordSize]; omega))
    (w[i+1]'(by rw [wordSize]; exact bound))
  by_cases atStart : i=0
  · subst i
    rw [atPayload 0 (by omega)]
    change EmittedEdge pairs outside enter (.exterior (path.order.val (zero k room)))
    rw [path.first_vertex]
    exact edge_in_block pairs outside path.chosen (by simp [pairArcs,enter])
  · have index : i-1<k := by omega
    have below : i-1+1=i := by omega
    have fromPayload : w[i]'(by rw [wordSize]; omega) =
        .exterior (path.order.val ⟨i-1,index⟩) := by
      simpa only [below] using atPayload (i-1) index
    rw [fromPayload]
    by_cases more : i<k
    · rw [atPayload i more]
      exact (exterior_adjacent pairs outside _ _).mpr (path.consecutive ⟨i-1,index⟩ ⟨i,more⟩ below.symm)
    · have atEnd : i=k := by omega
      have endRole : w[i+1]'(by rw [wordSize]; exact bound) = leave := by
        change (payload ++ [leave])[i]'(by simp [payloadSize,atEnd]) = leave
        rw [List.getElem_append_right (by rw [payloadSize,atEnd]; exact Nat.le_refl k)]
        simp [payloadSize,atEnd]
      have lastIndex : (⟨i-1,index⟩ : Fin k) = last k room := Fin.ext (by change i-1=k-1; omega)
      rw [endRole,lastIndex,path.last_vertex]
      exact edge_in_block pairs outside path.chosen (by simp [pairArcs,leave])

theorem targetWord_walk {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (room : 2 ≤ k) (path : SourcePath pairs outside room) :
    WalkBetween (EmittedEdge pairs outside) (.connector 0)
      (rowsFrom path.chosen 0 ++ outsideWord path.chosen path.order.val) (.connector 0) := by
  have exitArc : WalkBetween (EmittedEdge pairs outside) (.port path.chosen true)
      [] (.connector 0) :=
    edge_in_block pairs outside path.chosen (by simp [pairArcs])
  have whole := join (join (rows_walk pairs outside path.chosen 0 (Nat.zero_le p))
    (exterior_walk pairs outside room path)) exitArc
  simpa [outsideWord,List.append_assoc] using whole

end NPFormal.SelectorTargetWord
