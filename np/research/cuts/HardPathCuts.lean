import CutRows
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.HardPathCuts
open IntegerSums

def link (b c : Bool) : Int := bit (CutRows.cut b c)

def phase (negative b : Bool) : Bool := if negative then !b else b

abbrev inside : Bool → Type
  | false => Bool
  | true => Bool × Bool

def canonical (b : Bool) : (negative : Bool) → inside negative
  | false => !b
  | true => (!b,b)

def length (negative : Bool) : Nat := if negative then 3 else 2

def pathScore (b c : Bool) : (negative : Bool) → inside negative → Int
  | false,x => link b x+link x c
  | true,(x,y) => link b x+link x y+link y c

theorem path_correct (negative b c : Bool) (x : inside negative) :
    pathScore b c negative x≤length negative ∧
      (pathScore b c negative x=length negative ↔ c=phase negative b ∧ x=canonical b negative) := by
  cases negative
  · cases b <;> cases c <;> cases x <;> decide
  · obtain ⟨x,y⟩ := x
    cases b <;> cases c <;> cases x <;> cases y <;> decide

theorem path_loss (negative b c : Bool) (x : inside negative) (broken : c≠phase negative b) :
    pathScore b c negative x≤(length negative : Int)-1 := by
  have h := path_correct negative b c x
  have strict : pathScore b c negative x≠length negative := fun e => broken ((h.2.mp e).1)
  omega

theorem link_upper (a b : Bool) : link a b≤1 := by cases a <;> cases b <;> decide

theorem link_lower (a b : Bool) : 0≤link a b := by cases a <;> cases b <;> decide

theorem capped_total {A : Type} (xs : List A) (f : A → Int) (cap : Int) (localCap : ∀ i∈xs,f i≤cap) :
    total xs f≤(xs.length : Int)*cap ∧
      (total xs f=(xs.length : Int)*cap ↔ ∀ i∈xs,f i=cap) := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    have head := localCap a (by simp)
    have tail := ih (fun i hi => localCap i (List.mem_cons_of_mem _ hi))
    have join : total (a::xs) f=f a+total xs f := rfl
    rw [join,List.length_cons,Int.natCast_add,Int.add_mul,Int.natCast_one,Int.one_mul]
    refine ⟨by omega,?_⟩
    constructor
    · intro equal i hi
      rcases List.mem_cons.mp hi with rfl|later
      · omega
      · exact tail.2.mp (by omega) i later
    · intro every
      have h := every a (by simp)
      have z := tail.2.mpr (fun i hi => every i (List.mem_cons_of_mem _ hi))
      omega

def hardScore {p : Nat} (negative b c : Bool) (xs : Fin p → inside negative) : Int :=
  total (List.finRange p) (fun i => pathScore b c negative (xs i))

def bundleScore {p : Nat} (negative a b c : Bool) (xs : Fin p → inside negative) : Int :=
  link a c+hardScore negative b c xs

def ideal {p : Nat} (negative a b : Bool) : Int :=
  link a (phase negative b)+(p : Int)*(length negative)

theorem clone_loss {p : Nat} (negative a b c : Bool) (xs : Fin p → inside negative)
    (priority : 2≤p) (broken : c≠phase negative b) :
    bundleScore negative a b c xs<ideal (p:=p) negative a b := by
  have hard := (capped_total (List.finRange p) (fun i => pathScore b c negative (xs i))
    ((length negative : Int)-1) (fun i _ => path_loss negative b c (xs i) broken)).1
  rw [List.length_finRange,Int.mul_sub,Int.mul_one] at hard
  have soft := link_upper a c
  have low := link_lower a (phase negative b)
  unfold bundleScore hardScore ideal
  omega

theorem bundle_exact {p : Nat} (negative a b c : Bool) (xs : Fin p → inside negative) (priority : 2≤p) :
    bundleScore negative a b c xs≤ideal (p:=p) negative a b ∧
      (bundleScore negative a b c xs=ideal (p:=p) negative a b ↔
        c=phase negative b ∧ ∀ i,xs i=canonical b negative) := by
  by_cases agrees : c=phase negative b
  · subst c
    have hard := capped_total (List.finRange p) (fun i => pathScore b (phase negative b) negative (xs i))
      (length negative) (fun i _ => (path_correct negative _ _ (xs i)).1)
    rw [List.length_finRange] at hard
    simp only [bundleScore,hardScore,ideal]
    refine ⟨by omega,?_⟩
    constructor
    · intro equal
      refine ⟨True.intro,fun i => ?_⟩
      exact ((path_correct negative _ _ (xs i)).2.mp (hard.2.mp (by omega) i (List.mem_finRange _))).2
    · intro equal
      have score := hard.2.mpr (fun i _ => (path_correct negative _ _ (xs i)).2.mpr ⟨rfl,equal.2 i⟩)
      omega
  · have below := clone_loss negative a b c xs priority agrees
    exact ⟨Int.le_of_lt below,⟨fun e => (Int.ne_of_lt below e).elim,fun h => (agrees h.1).elim⟩⟩

theorem one_path_ties (negative : Bool) :
    ∃ (a b c : Bool) (xs : Fin 1 → inside negative),c≠phase negative b ∧
      bundleScore negative a b c xs=ideal (p:=1) negative a b := by
  cases negative
  · exact ⟨false,false,true,fun _ => false,by decide,by decide⟩
  · exact ⟨false,true,true,fun _ => (false,true),by decide,by decide⟩

end NPFormal.HardPathCuts
