import CutBridge
import HardPathCuts
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.HardPathGraph
open IntegerSums HardPathCuts

abbrev insideWidth (negative : Bool) : Nat := if negative then 2 else 1

theorem inside_positive (negative : Bool) : 0<insideWidth negative := by cases negative <;> decide

abbrev dimension (n p : Nat) (negative : Bool) := n+1+p*insideWidth negative

def old {n : Nat} (p : Nat) (negative : Bool) (i : Fin n) : Fin (dimension n p negative) :=
  Fin.castAdd (p*insideWidth negative) (Fin.castAdd 1 i)

def clone (n p : Nat) (negative : Bool) : Fin (dimension n p negative) :=
  Fin.castAdd (p*insideWidth negative) (Fin.last n)

def position (n p : Nat) (negative : Bool) (i : Fin p) (j : Fin (insideWidth negative)) :
    Fin (dimension n p negative) :=
  Fin.natAdd (n+1) ((WitnessEquiv.finProduct p (insideWidth negative) (inside_positive negative)).encode (i,j))

def cloneEdge {n : Nat} (p : Nat) (negative : Bool) (i : Fin n) : CutBridge.Edge (dimension n p negative) :=
  ⟨old p negative i,clone n p negative,i.isLt⟩

theorem before_position {n p : Nat} {negative : Bool} (v : Fin (n+1)) (i : Fin p) (j : Fin (insideWidth negative)) :
    (Fin.castAdd (p*insideWidth negative) v).val < (position n p negative i j).val := by
  have fit := v.isLt
  have nonneg := Nat.zero_le ((WitnessEquiv.finProduct p (insideWidth negative) (inside_positive negative)).encode (i,j)).val
  change v.val < n+1+_
  omega

def pathEdges {n : Nat} (p : Nat) (b : Fin n) (negative : Bool) (i : Fin p) :
    List (CutBridge.Edge (dimension n p negative)) :=
  match negative with
  | false =>
    let mid := position n p false i 0
    [⟨old p false b,mid,before_position (negative:=false) (Fin.castAdd 1 b) i 0⟩,
     ⟨clone n p false,mid,before_position (negative:=false) (Fin.last n) i 0⟩]
  | true =>
    let x := position n p true i 0
    let y := position n p true i 1
    [⟨old p true b,x,before_position (negative:=true) (Fin.castAdd 1 b) i 0⟩,
     ⟨x,y,by change n+1+(i.val*2+0)<n+1+(i.val*2+1); omega⟩,
     ⟨clone n p true,y,before_position (negative:=true) (Fin.last n) i 1⟩]

def edges {n : Nat} (p : Nat) (negative : Bool) (a b : Fin n) : List (CutBridge.Edge (dimension n p negative)) :=
  cloneEdge p negative a :: (List.finRange p).flatMap (pathEdges p b negative)

def edgeScore {n : Nat} (edges : List (CutBridge.Edge n)) (w : Fin n → Bool) : Int :=
  total edges (fun e => link (w e.first) (w e.second))

theorem link_symm (a b : Bool) : link a b=link b a := by cases a <;> cases b <;> decide

def restrict {n : Nat} (p : Nat) (negative : Bool) (w : Fin (dimension n p negative) → Bool) : Fin n → Bool :=
  fun i => w (old p negative i)

def readPath {n p : Nat} : {negative : Bool} → (Fin (dimension n p negative) → Bool) → Fin p → inside negative
  | false,w,i => w (position n p false i 0)
  | true,w,i => (w (position n p true i 0),w (position n p true i 1))

def insideWord : (negative : Bool) → inside negative → Fin (insideWidth negative) → Bool
  | false,b => fun _ => b
  | true,(a,b) => Fin.cases (motive:=fun _ => Bool) a (fun _ => b)

def extension {n : Nat} (p : Nat) (negative : Bool) (b : Fin n) (w : Fin n → Bool) :
    Fin (dimension n p negative) → Bool :=
  Fin.addCases (motive:=fun _ => Bool)
    (Fin.addCases (motive:=fun _ => Bool) w (fun _ : Fin 1 => phase negative (w b)))
    (fun j => insideWord negative (canonical (w b) negative)
      ((WitnessEquiv.finProduct p (insideWidth negative) (inside_positive negative)).decode j).2)

@[simp] theorem extension_old {n p : Nat} (negative : Bool) (b i : Fin n) (w : Fin n → Bool) :
    extension p negative b w (old p negative i)=w i := by simp [extension,old]

@[simp] theorem extension_clone {n p : Nat} (negative : Bool) (b : Fin n) (w : Fin n → Bool) :
    extension p negative b w (clone n p negative)=phase negative (w b) := by
  have same : Fin.last n=Fin.natAdd n (0 : Fin 1) := rfl
  simp [extension,clone,same]

@[simp] theorem extension_position {n p : Nat} (negative : Bool) (b : Fin n) (w : Fin n → Bool)
    (i : Fin p) (j : Fin (insideWidth negative)) :
    extension p negative b w (position n p negative i j)=insideWord negative (canonical (w b) negative) j := by
  simp [extension,position,WitnessEquiv.decode_encode]

theorem restrict_extension {n p : Nat} (negative : Bool) (b : Fin n) (w : Fin n → Bool) :
    restrict p negative (extension p negative b w)=w := by funext i; exact extension_old negative b i w

theorem paths_extension {n p : Nat} (negative : Bool) (b : Fin n) (w : Fin n → Bool) (i : Fin p) :
    readPath (negative:=negative) (extension p negative b w) i=canonical (w b) negative := by
  cases negative <;> simp [readPath,insideWord,canonical] <;> rfl

theorem readPath_spec {n p : Nat} (negative : Bool) (w : Fin (dimension n p negative) → Bool) (i : Fin p)
    (j : Fin (insideWidth negative)) :
    w (position n p negative i j)=insideWord negative (readPath (negative:=negative) w i) j := by
  cases negative
  · have eq : j=0 := Fin.ext (by have bound := j.isLt; change j.val<1 at bound; exact Nat.eq_zero_of_le_zero (by omega))
    subst j
    rfl
  · refine Fin.cases ?_ (fun h => ?_) j
    · rfl
    · have eq : h=0 := Fin.ext (by have bound := h.isLt; simp only [Fin.val_zero]; omega)
      subst h
      rfl

theorem restores {n p : Nat} (negative : Bool) (b : Fin n) (w : Fin (dimension n p negative) → Bool)
    (c : w (clone n p negative)=phase negative (restrict p negative w b))
    (xs : ∀ i,readPath (negative:=negative) w i=canonical (restrict p negative w b) negative) :
    extension p negative b (restrict p negative w)=w := by
  funext j
  refine Fin.addCases (motive:=fun j => extension p negative b (restrict p negative w) j=w j)
    (m:=n+1) (n:=p*insideWidth negative) ?_ ?_ j
  · intro j
    refine Fin.addCases (motive:=fun j => extension p negative b (restrict p negative w) (Fin.castAdd _ j)=
      w (Fin.castAdd _ j)) (m:=n) (n:=1) ?_ ?_ j
    · intro i
      exact extension_old negative b i _
    · intro i
      have same : i=0 := Fin.ext (by have bound := i.isLt; simp only [Fin.val_zero]; omega)
      subst i
      change extension p negative b (restrict p negative w) (clone n p negative)=_
      rw [extension_clone]
      exact c.symm
  · intro i
    let eqv := WitnessEquiv.finProduct p (insideWidth negative) (inside_positive negative)
    let j := eqv.decode i
    have same : position n p negative j.1 j.2=Fin.natAdd (n+1) i := by
      change Fin.natAdd (n+1) (eqv.encode (j.1,j.2))=_
      exact congrArg (Fin.natAdd (n+1)) (eqv.encode_decode i)
    rw [← same,extension_position,readPath_spec negative w j.1 j.2,xs j.1]

theorem path_score {n p : Nat} (negative : Bool) (b : Fin n) (w : Fin (dimension n p negative) → Bool)
    (i : Fin p) :
    edgeScore (pathEdges p b negative i) w =
      pathScore (restrict p negative w b) (w (clone n p negative)) negative (readPath (negative:=negative) w i) := by
  cases negative <;>
    simp [edgeScore,pathEdges,restrict,readPath,pathScore,total,link_symm,Int.add_assoc]

theorem edgeScore_append {n : Nat} (a b : List (CutBridge.Edge n)) (w : Fin n → Bool) :
    edgeScore (a++b) w=edgeScore a w+edgeScore b w := by simp [edgeScore,total,List.sum_append]

theorem flatMap_score {A : Type} {n : Nat} (xs : List A) (f : A → List (CutBridge.Edge n)) (w : Fin n → Bool) :
    edgeScore (xs.flatMap f) w=total xs (fun x => edgeScore (f x) w) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.flatMap_cons,edgeScore_append,ih]; rfl

theorem graph_score {n p : Nat} (negative : Bool) (a b : Fin n) (w : Fin (dimension n p negative) → Bool) :
    edgeScore (edges p negative a b) w =
      bundleScore negative (restrict p negative w a) (restrict p negative w b)
        (w (clone n p negative)) (readPath (negative:=negative) w) := by
  change link (restrict p negative w a) (w (clone n p negative)) +
    edgeScore ((List.finRange p).flatMap (pathEdges p b negative)) w = _
  rw [flatMap_score]
  simp only [bundleScore,hardScore,path_score]

theorem graph_exact {n p : Nat} (negative : Bool) (a b : Fin n) (w : Fin (dimension n p negative) → Bool)
    (priority : 2≤p) :
    let top := ideal (p:=p) negative (restrict p negative w a) (restrict p negative w b)
    edgeScore (edges p negative a b) w≤top ∧
      (edgeScore (edges p negative a b) w=top ↔ extension p negative b (restrict p negative w)=w) := by
  rw [graph_score]
  have h := bundle_exact negative (restrict p negative w a) (restrict p negative w b)
    (w (clone n p negative)) (readPath (negative:=negative) w) priority
  refine ⟨h.1,?_⟩
  rw [h.2]
  constructor
  · exact fun ⟨c,xs⟩ => restores negative b w c xs
  · intro eq
    have atClone := congrFun eq (clone n p negative)
    rw [extension_clone] at atClone
    refine ⟨atClone.symm,fun i => ?_⟩
    rw [← eq,paths_extension,restrict_extension]

theorem edges_count {n : Nat} (p : Nat) (negative : Bool) (a b : Fin n) :
    (edges p negative a b).length=1+p*HardPathCuts.length negative := by
  have len : ∀ xs : List (Fin p),
      (xs.flatMap (pathEdges p b negative)).length=xs.length*HardPathCuts.length negative := by
    intro xs
    induction xs with
    | nil => simp
    | cons i xs ih => cases negative <;> simp [pathEdges,HardPathCuts.length,List.length_flatMap,ih] <;> omega
  simp only [edges,List.length_cons,len,List.length_finRange]
  omega

end NPFormal.HardPathGraph
