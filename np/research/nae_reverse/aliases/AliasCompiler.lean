import AliasRows

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.NaeAliases
open TripleBridge PositiveNaeAnchor PositiveNaeRows PositiveNaeDense PositiveNaeWitnesses
open ExactOnePositiveWires (Slots)

theorem aliases (p : Input) (hn : 0 < p.n) (w : Fin (p.n+(labels p).length+4) → Bool)
    (h : Contract (index p) hn w) (l : Literal p.n) (ha : anchored l = true) :
    w (reference (duplicate l)) = w (wire (index p) l) := by
  have eq : l.index = ⟨0,hn⟩ := Fin.ext (by simpa [anchored] using ha)
  cases sign : l.positive
  · simp only [wire,anchorNeg,ha,sign,duplicate]
    exact h.1.2.2.1.trans h.1.2.1.symm
  · simp only [wire,anchorNeg,ha,sign,duplicate,dense,eq]
    exact h.1.1

theorem body_eval (p : Input) (valid : bad p = false) (hn : 0 < p.n)
    (w : Fin (p.n+(labels p).length+4) → Bool) (h : Contract (index p) hn w)
    (t : Triple p.n) (mem : t ∈ (clean p).tape) :
    (body (index p) (shape t)).all (eval w) = TripleBridge.holds false (decode w) t := by
  rw [← shape_semantics t (decode w) (clean_nontaut p t mem)]
  have corr (l : Literal p.n) (seen : l ∈ (shape t).literals) :=
    wire_eval p hn w h t mem l (shape_mem _ _ seen)
  cases sh : shape t with
  | unit =>
    have f := no_unit p t mem valid
    simp [sh,Shape.isUnit] at f
  | binary a b =>
    rw [sh] at corr
    have opposite : w (reference 2) = !(w (reference 0)) :=
      h.1.2.2.1.trans (congrArg Bool.not h.1.1.symm)
    simp only [Shape.meaning,body,← corr a (by simp [Shape.literals]),← corr b (by simp [Shape.literals])]
    split
    · rename_i ha
      simp only [List.all_cons,List.all_nil,Bool.and_true,eval,aliases _ _ _ h a ha,tail_swap,repeat_left]
    · split
      · rename_i hb
        simp only [List.all_cons,List.all_nil,Bool.and_true,eval,aliases _ _ _ h b hb]
        rw [swap,tail_swap,repeat_left]
        cases w (wire (index p) a) <;> cases w (wire (index p) b) <;> rfl
      · simp [eval,opposite,two_rows]
  | wide row =>
    rw [sh] at corr
    have a := corr row.first (by simp [Shape.literals,Triple.literals])
    have b := corr row.second (by simp [Shape.literals,Triple.literals])
    have c := corr row.third (by simp [Shape.literals,Triple.literals])
    simp [body,eval,Shape.meaning,TripleBridge.holds,a,b,c]

abbrev compiled (p : Input) (hp : 0 < p.n) : Input :=
  ⟨p.n+(labels p).length+4,tape (index p) hp (clean p).tape⟩

theorem semantics (p : Input) (valid : bad p = false) (hp : 0 < p.n)
    (b : Bool) (w : Fin (compiled p hp).n → Bool) :
    accepts (positiveKind b) (compiled p hp) w = true ↔
      Contract (index p) hp w ∧ accepts (signedKind b) p (decode w) = true := by
  have header := tape_semantics (index p) hp [] (by simp) (by simp) (by simp [Covered]) w
  simp only [outputTape,List.flatMap_nil,List.append_nil,tapeAccepts,List.all_nil,and_true] at header
  have pinEq : satisfied (compiled p hp).n w (pin (compiled p hp).n b) =
      satisfied p.n (decode w) (pin p.n b) := by
    have out : 0 < p.n + (labels p).length + 4 := by omega
    cases b <;> simp [compiled,pin,satisfied,hp,out,Literal.eval,decode,original]
  rw [← clean_accepts _ (signed_inexact _) p (decode w)]
  simp only [accepts,positive_inexact,signed_inexact,positive_mode,signed_mode,pinEq,
    compiled,tape,List.map_append,List.all_append,Bool.and_eq_true,and_assoc]
  simp only [List.map_append,List.all_append,Bool.and_eq_true] at header
  rw [← and_assoc,header]
  have pos (e : Edge (compiled p hp).n) : TripleBridge.holds false w (positive e) = eval w e := rfl
  simp only [List.all_map,Function.comp_def,pos,List.all_flatMap]
  constructor
  · rintro ⟨h,hs,eq⟩
    exact ⟨h,List.all_eq_true.mpr (fun t m => (body_eval p valid hp w h t m).symm.trans
      (List.all_eq_true.mp hs t m)),eq⟩
  · rintro ⟨h,hs,eq⟩
    exact ⟨h,List.all_eq_true.mpr (fun t m => (body_eval p valid hp w h t m).trans
      (List.all_eq_true.mp hs t m)),eq⟩

def compiled_equiv (p : Input) (valid : bad p = false) (hp : 0 < p.n) (b : Bool) :
    WitnessEquiv {w : Fin p.n → Bool // accepts (signedKind b) p w = true}
      {w : Fin (compiled p hp).n → Bool // accepts (positiveKind b) (compiled p hp) w = true} where
  encode w := ⟨lift (index p) hp w.val,(semantics p valid hp b _).mpr
    ⟨lift_contract _ _ _,by
      rw [show decode (lift (index p) hp w.val) = w.val from funext (lift_original _ _ _)]
      exact w.property⟩⟩
  decode w := ⟨PositiveNaeDense.decode w.val,((semantics p valid hp b _).mp w.property).2⟩
  decode_encode w := Subtype.ext (funext fun i => lift_original _ _ _ i)
  encode_decode w := Subtype.ext (lift_decode _ _ _ ((semantics p valid hp b _).mp w.property).1)


def compile (b : Bool) (p : Input) : (sourceProblem (positiveKind b)).Instance :=
  if h : bad p = false ∧ useFrame p = true then
    ⟨compiled p (frame_nonempty p h.2),tape_positive _ _ _ _ (positive_kind b) (positive_inexact b)⟩
  else PositiveNaeWitnesses.target b p

def aliasReduction (b : Bool) : ParsimoniousReduction (sourceProblem (signedKind b))
    (sourceProblem (positiveKind b)) where
  map s := compile b s.val
  witnesses s := by
    by_cases h : bad s.val = false ∧ useFrame s.val = true
    · rw [show compile b s.val = _ from dite_eq_left h]
      exact compiled_equiv s.val h.1 (frame_nonempty _ h.2) b
    · rw [show compile b s.val = _ from dite_eq_right h]
      exact (PositiveNaeWitnesses.exact b).witnesses s

def reduction (b : Bool) := (orientation b).trans (aliasReduction b)

end NPFormal.NaeAliases
