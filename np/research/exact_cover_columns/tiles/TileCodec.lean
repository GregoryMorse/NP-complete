import TileFormula
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace CoverTiles

open NPFormal LocalTupleClauses IndexedExactCover NumericRoutes
variable (p : Input) (e t : Bool)

def write (x : Mask p.val.n) (b : Bool) : Bits := fun i =>
  if h : i/2<p.val.n then x ⟨i/2,h⟩ == (i%2==1)
  else ((code e (clauses p.val) x)[i-2*p.val.n]?).getD b

def push (x : Mask p.val.n) (b : Bool) : Mask (rows p e t) :=
  fun i => write p e x b i.val

theorem atIndex (w : Mask (rows p e t)) (i : Nat) (h : i<rows p e t) :
    expand w i=w ⟨i,h⟩ := by simp [expand,h]

theorem ports (x : Mask p.val.n) (b : Bool) :
    coded x (expand (push p e t x b)) := by
  intro i v
  have bound : 2*i.val+bit v<rows p e t := by unfold rows bit; split <;> omega
  rw [atIndex _ _ _ _ _ bound]
  have eq : (2*i.val+bit v)/2=i.val := by unfold bit; split <;> omega
  have same : ((2*i.val+bit v)%2==1)=v := by
    cases v <;> apply Bool.eq_iff_iff.mpr <;> simp [bit] <;> omega
  simp [push,write,eq,same]
  cases v <;> rfl

theorem first (x : Mask p.val.n) (b : Bool) :
    pull p e t (push p e t x b)=x := by
  funext i
  exact (ports p e t x b i true).trans (by simp)

theorem tail (x : Mask p.val.n) (b : Bool) :
    fits (expand (push p e t x b)) (2*p.val.n) (code e (clauses p.val) x) := by
  apply (fits_iff _ _ _).mpr
  intro i
  have len := Nat.lt_of_lt_of_eq i.isLt (codeSize e _ _)
  have bound : 2*p.val.n+i.val<rows p e t := by unfold rows; omega
  have ne : ¬(2*p.val.n+i.val)/2<p.val.n := by omega
  rw [atIndex _ _ _ _ _ bound]
  simp [push,write,ne]

theorem endBit (x : Mask p.val.n) (b : Bool) :
    tag p e true (push p e true x b)=b := by
  let k := 2*p.val.n+slots e (clauses p.val)
  have bound : k<rows p e true := Nat.lt_succ_self _
  have ne : ¬k/2<p.val.n := by unfold k; omega
  rw [tag,atIndex _ _ _ _ _ bound]
  unfold k at ne
  simp [push,write,k,ne,List.getElem?_eq_none (show (code e (clauses p.val) x).length≤_
    from Nat.le_of_eq (codeSize e _ _))]

theorem complete (x : Mask p.val.n) (ok : threeSatProblem.valid p x) (b : Bool) :
    valid (emit p e t) (push p e t x b) := by
  apply (actual _ _ (allClean p e t) _).mpr
  rw [cols,appendOK,markersOK]
  have h := ports p e t x b
  exact ⟨by rw [show read _ _=x from first p e t x b]; exact h,
    (makeCodec _ _ _ (normalized p) _ _ h).2 ((trueClauses p x).mp ok) (tail p e t x b)⟩

theorem restore (w : Mask (rows p true t)) (ok : valid (emit p true t) w)
    (b : Bool) (last : t=true → tag p true t w=b) :
    push p true t (pull p true t w) b=w := by
  let x := pull p true t w
  let v := push p true t x b
  obtain ⟨_,h,q⟩ := sound p true t w ok
  have f := (fits_iff _ _ _).mp (q rfl)
  have g := (fits_iff _ _ _).mp (tail p true t x b)
  funext i
  change v i=w i
  rw [← atIndex p true t v i.val i.isLt,← atIndex p true t w i.val i.isLt]
  by_cases small : i.val<2*p.val.n
  · let j : Fin p.val.n := ⟨i.val/2,by omega⟩
    let a := i.val%2==1
    have eq : i.val=2*j.val+bit a := by
      simp [j,bit,a]
      split <;> omega
    exact (congrArg (expand v) eq).trans (((ports p true t x b j a).trans
      (h j a).symm).trans (congrArg (expand w) eq.symm))
  have top := i.isLt
  unfold rows at top
  by_cases mid : i.val<2*p.val.n+slots true (clauses p.val)
  · let j : Fin (code true (clauses p.val) x).length :=
      ⟨i.val-2*p.val.n,by rw [codeSize]; omega⟩
    have eq : i.val=2*p.val.n+j.val := by simp [j]; omega
    exact (congrArg (expand v) eq).trans (((g j).trans (f j).symm).trans (congrArg (expand w) eq.symm))
  cases t
  · simp [bit] at top; omega
  · have eq : i.val=2*p.val.n+slots true (clauses p.val) := by simp [bit] at top; omega
    exact (congrArg (expand _) eq).trans (((endBit p true _ b).trans (last rfl).symm).trans
      (congrArg (expand w) eq.symm))

def decision : DecisionReduction threeSatProblem problem where
  map p := emit p false false
  correct p := ⟨fun ⟨x⟩ => ⟨⟨_,complete p false false x.val x.property false⟩⟩,
                fun ⟨w⟩ => ⟨⟨_,(sound p false false w.val w.property).1⟩⟩⟩

def plain : ParsimoniousReduction threeSatProblem problem where
  map p := emit p true false
  witnesses p := {
    encode := fun x => ⟨_,complete p true false x.val x.property false⟩
    decode := fun y => ⟨_,(sound p true false y.val y.property).1⟩
    decode_encode := fun x => Subtype.ext (first p true false x.val false)
    encode_decode := fun y => Subtype.ext (restore p false y.val y.property false (by simp)) }

def tagVal (b : Bool) : Fin 2 := ⟨bit b,by cases b <;> decide⟩

def doubled : UniformReduction threeSatProblem problem where
  map p := emit p true true
  factor _ := 2
  positive _ := by decide
  witnesses p := {
    encode := fun y => (⟨_,(sound p true true y.val y.property).1⟩, tagVal (tag p true true y.val))
    decode := fun xt => ⟨_,complete p true true xt.1.val xt.1.property (xt.2.val==1)⟩
    decode_encode := fun y => Subtype.ext (restore p true y.val y.property _ (by
      intro _
      cases tag p true true y.val <;> rfl))
    encode_decode := fun xt => Prod.ext (Subtype.ext (first p true true xt.1.val _)) (by
      have h : ∀ i : Fin 2,tagVal (i.val==1)=i := by decide
      exact (congrArg tagVal (endBit p true xt.1.val _)).trans (h xt.2)) }

end CoverTiles
