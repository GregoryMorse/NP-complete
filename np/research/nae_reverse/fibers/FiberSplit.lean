import NaeSizes
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NaeFibers.Split
open NPFormal Complexity.SAT TripleBridge NaeTape NaeEmission

def links (i : Nat) (a : Raw) (last : Option Raw) : List Raw → List RTriple
  | [] => [terminal a last]
  | b::bs =>
    let z := FlatCompiler.positive i
    (a,b,FlatCompiler.negative z) :: links (i+1) z last bs

def part (i : Nat) : List Raw → List RTriple
  | [] => [(reference,reference,reference)]
  | a::bs => links i a (residual true bs) (gateInputs true bs)

def emit (i : Nat) : List (List Raw) → List RTriple
  | [] => []
  | c::cs => part i c ++ emit (i+extra true c) cs

theorem subLinks (i : Nat) (a : Raw) (last : Option Raw) (bs : List Raw) :
    (links i a last bs).Sublist (chain i a last bs) := by
  induction bs generalizing i a with
  | nil => exact List.Sublist.refl _
  | cons b bs ih =>
    simp only [links,chain,gate,List.cons_append,List.nil_append]
    exact .cons_cons _ (.cons _ (.cons _ (ih _ _)))

theorem subEmit (i : Nat) (cs : List (List Raw)) :
    (emit i cs).Sublist (tape true i cs) := by
  induction cs generalizing i with
  | nil => exact List.Sublist.refl _
  | cons c cs ih =>
    apply List.Sublist.append _ (ih _)
    cases c with
    | nil => exact List.Sublist.refl _
    | cons => exact subLinks _ _ _ _

theorem linkLaw (a b z : Bool) (on : truth false a b (!z)=true)
    (need : z=true) : (a || b)=true := by
  subst z
  cases a <;> cases b <;> first | rfl | contradiction

theorem soundLinks (w : NaeTape.Word) (anchor : w 0=false) (i : Nat) (a : Raw) (last : Option Raw)
    (bs : List Raw) (h : holdsTape w (links i a last bs)=true) :
    (evalLiteral w a || bs.any (evalLiteral w) || lastHit w last)=true := by
  induction bs generalizing i a with
  | nil => exact ((chain_iff w anchor i a last []).mp h).2
  | cons b bs ih =>
    obtain ⟨step,rest⟩ := Bool.and_eq_true_iff.mp h
    change row w (a,b,FlatCompiler.negative (FlatCompiler.positive i))=true at step
    simp only [row,FlatCompiler.eval_negative] at step
    have need := ih (i+1) (FlatCompiler.positive i) rest
    simp only [List.any_cons,Bool.or_eq_true] at need ⊢
    rcases need with (now|later)|final
    · have r := Bool.or_eq_true_iff.mp (linkLaw _ _ _ step now)
      exact .inl (r.imp_right .inl)
    · exact .inl (.inr (.inr later))
    · exact .inr final

theorem soundPart (w : NaeTape.Word) (anchor : w 0=false) (i : Nat) (c : List Raw)
    (h : holdsTape w (part i c)=true) : evalClause w c=true := by
  cases c with
  | nil => exact ((clause_iff true w anchor i []).mp h).2
  | cons a bs =>
    have hit := soundLinks w anchor i a (residual true bs) (gateInputs true bs) h
    have eq : ((gateInputs true bs).any (evalLiteral w) || lastHit w (residual true bs)) =
        bs.any (evalLiteral w) := by
      have append : bs.dropLast ++ bs.getLast?.toList=bs := by
        simp [List.dropLast_eq_take]
      have law := congrArg (List.any · (evalLiteral w)) append
      simp only [List.any_append] at law
      unfold gateInputs residual lastHit
      cases g : bs.getLast? <;> simp [g] at law ⊢ <;> exact law
    rw [Bool.or_assoc,eq] at hit
    exact hit

theorem soundEmit (w : NaeTape.Word) (anchor : w 0=false) (i : Nat) (cs : List (List Raw))
    (h : holdsTape w (emit i cs)=true) : evalCNF w cs=true := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    simp only [holdsTape,emit,List.all_append,Bool.and_eq_true] at h
    exact Bool.and_eq_true_iff.mpr ⟨soundPart w anchor i c h.1,ih _ h.2⟩

theorem size (i : Nat) (cs : List (List Raw)) :
    (emit i cs).length=cs.length+auxiliaries true cs := by
  have one (j : Nat) (a : Raw) (last : Option Raw) (bs : List Raw) :
      (links j a last bs).length=1+bs.length := by
    induction bs generalizing j a with
    | nil => rfl
    | cons b bs ih => simp [links,ih,Nat.add_assoc]
  have block (j : Nat) (c : List Raw) : (part j c).length=1+extra true c := by
    cases c with
    | nil => rfl
    | cons => exact one _ _ _ _
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    simp only [emit,List.length_append,block,ih,auxiliaries,List.map_cons,List.sum_cons,List.length_cons]
    omega

end NaeFibers.Split
