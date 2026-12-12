import SelectorTargetWord

namespace NPFormal.SelectorEncode

open SelectorLabels SelectorGraph SelectorWalk SelectorRowWord SelectorSuffix SelectorPathDecode SelectorTargetWord
open PermutationMatrix HamiltonianMatrix

private theorem labeled_word_split {p k : Nat} (chosen : Fin p) (order : Fin k → Fin k) :
    encodeWord chosen order = (headWord chosen).map label ++
      label (.port chosen false) :: ((exteriorWord order).map label ++ [label (.port chosen true)]) := by
  simp [encodeWord,targetWord,outsideWord]

theorem headWord_size {p k : Nat} (chosen : Fin p) (order : Permutation k) :
    (headWord (k:=k) chosen).length+1=11*p := by
  have size := encodeWord_size chosen order
  change (encodeWord chosen order.val).length=11*p+1+k at size
  simp only [labeled_word_split,List.length_append,List.length_map,List.length_cons,
    exteriorWord_length,List.length_nil] at size
  omega

/-- Assemble the executable compact tour and certify all of its arcs. -/
def encode {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (room : 2 ≤ k) (large : 3 ≤ TargetOrder p k)
    (path : SourcePath pairs outside room) : RootedTarget pairs outside large := by
  refine ⟨permutationOfWord (encodeWord path.chosen path.order.val) (encodeWord_size path.chosen path.order)
    (encodeWord_nodup path.chosen path.order) (encodeWord_complete path.chosen path.order),?_,?_⟩
  · have walk := map_walk (edge := fun a b => adjacent pairs outside a b=true) label
      (targetWord_walk pairs outside room path)
    exact permutationOfWord_traversal _ _ _ _ _ _ walk
  · rfl

theorem encode_at {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (room : 2 ≤ k) (large : 3 ≤ TargetOrder p k)
    (path : SourcePath pairs outside room) (j : Fin (TargetOrder p k)) :
    (encode pairs outside room large path).val.val j =
      (encodeWord path.chosen path.order.val)[j.val]'(by
        rw [encodeWord_size path.chosen path.order]; exact j.isLt) := rfl

theorem projectEntry_encode {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (room : 2 ≤ k) (large : 3 ≤ TargetOrder p k)
    (path : SourcePath pairs outside room) :
    projectEntry (encode pairs outside room large path).val.val = some path.chosen := by
  let j : Fin (TargetOrder p k) := ⟨11*p-1, by change 11*p-1 < 11*p+1+k; omega⟩
  have headLen := headWord_size path.chosen path.order
  have atEntry : (encode pairs outside room large path).val.val j = label (.port path.chosen false) := by
    simp only [encode_at,labeled_word_split]
    have offset : j.val-(headWord (k:=k) path.chosen).length = 0 := by
      change 11*p-1-(headWord (k:=k) path.chosen).length=0
      omega
    have inTail : ((headWord (k:=k) path.chosen).map label).length ≤ j.val := by
      rw [List.length_map]
      change (headWord (k:=k) path.chosen).length ≤ 11*p-1
      omega
    rw [List.getElem_append_right inTail]
    simp [offset]
  change (match vertexAt ((encode pairs outside room large path).val.val j) with
    | .port i false => some i | _ => none) = some path.chosen
  rw [atEntry,vertexAt_label]

theorem projectExterior_encode {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (room : 2 ≤ k) (large : 3 ≤ TargetOrder p k)
    (path : SourcePath pairs outside room) (i : Fin k) :
    projectExterior (encode pairs outside room large path).val.val i = some (path.order.val i) := by
  have headLen := headWord_size path.chosen path.order
  have atVertex : (encode pairs outside room large path).val.val (exteriorAddress i) =
      label (.exterior (path.order.val i)) := by
    simp only [encode_at,labeled_word_split]
    have inTail : ((headWord (k:=k) path.chosen).map label).length ≤
        (exteriorAddress (p:=p) i).val := by
      rw [List.length_map]
      change (headWord (k:=k) path.chosen).length ≤ 11*p+i.val
      omega
    have offset : (exteriorAddress (p:=p) i).val-(headWord (k:=k) path.chosen).length=i.val+1 := by
      change 11*p+i.val-(headWord (k:=k) path.chosen).length=i.val+1
      omega
    rw [List.getElem_append_right inTail]
    simp only [List.length_map,offset,List.getElem_cons_succ]
    have inPayload : i.val < ((exteriorWord (p:=p) path.order.val).map label).length := by
      rw [List.length_map,exteriorWord_length]
      exact i.isLt
    rw [List.getElem_append_left inPayload,List.getElem_map,exteriorWord_at]
  change (match vertexAt ((encode pairs outside room large path).val.val (exteriorAddress i)) with
    | .exterior v => some v | _ => none) = some (path.order.val i)
  rw [atVertex,vertexAt_label]

theorem decode_encode {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (room : 2 ≤ k) (large : 3 ≤ TargetOrder p k)
    (path : SourcePath pairs outside room) :
    decode pairs outside room large (encode pairs outside room large path) = path := by
  let tour := encode pairs outside room large path
  have samePair := Option.some.inj
    ((projectEntry_decodes pairs outside room large tour).symm.trans
      (projectEntry_encode pairs outside room large path))
  have sameOrder : (decode pairs outside room large tour).order=path.order := by
    apply Subtype.ext
    funext i
    exact Option.some.inj ((projectExterior_decodes pairs outside room large tour i).symm.trans
      (projectExterior_encode pairs outside room large path i))
  exact sourcePath_ext samePair sameOrder

theorem encode_injective {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (room : 2 ≤ k) (large : 3 ≤ TargetOrder p k) :
    Function.Injective (encode pairs outside room large) := by
  intro x y same
  have decoded := congrArg (decode pairs outside room large) same
  simpa only [decode_encode] using decoded

theorem decision_equivalence {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (room : 2 ≤ k) (large : 3 ≤ TargetOrder p k) :
    Nonempty (SourcePath pairs outside room) ↔ Nonempty (RootedTarget pairs outside large) :=
  ⟨fun ⟨path⟩ => ⟨encode pairs outside room large path⟩,
    fun ⟨tour⟩ => ⟨decode pairs outside room large tour⟩⟩

end NPFormal.SelectorEncode
