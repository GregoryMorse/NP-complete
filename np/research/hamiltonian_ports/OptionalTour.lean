import PortNumberedCodec
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.OptionalTour
open PortTraversal PortGraph PortNumbering GuardedRows GuardedClauses GuardedUniqueness
open PortSplice PortCodec PermutationMatrix

/-- Each slot is distinguished even when literals repeat. -/
abbrev Picks {r m : Nat} {w : Fin r → Nat} (t : Tape w m) (bits : Fin r → Bool) :=
  ∀ c, {q : Fin (owned t c).length // (clauseLayout t false).lit bits c q=true}

section Rows
variable {r m : Nat} {w : Fin r → Nat} {t : Tape w m} {bits : Fin r → Bool}

def chosen (p : Picks t bits) : Choice t false bits where
  pick c := (owned t c).get (p c).val
  belongs c := (mem_owned ..).mp (List.get_mem ..)
  chosenSign c := eq_of_beq (p c).property
  full h := by cases h

def Matches (s : Tour (PortGraph.Arc t false)) (p : Picks t bits) : Prop :=
  ∀ c, s.prevOf (.clause c)=fromPosition t ((chosen p).pick c)

theorem picks_unique (s : Tour (PortGraph.Arc t false)) (p q : Picks t bits)
    (hp : Matches s p) (hq : Matches s q) : p=q := by
  funext c
  exact Subtype.ext (Fin.ext ((owned_nodup t c).getElem_inj.mp
    (fromPosition_injective t ((hp c).symm.trans (hq c)))))

theorem visit (s : Tour (PortGraph.Arc t false)) (j : Fin r)
    (i : Fin (w j)) (b : Bool)
    (rule : (row t j).approach s ((rowLayout t false j).direction s) i ∧
      (row t j).middle s ((rowLayout t false j).direction s) b i ∧
      (b=true → (rowLayout t false j).direction s=t.positive j i)) :
    s.prevOf (.clause (t.owner j i))=fromPosition t ⟨j,i⟩ ↔ b=true := by
  rw [s.prev_iff_next,← slot_entry]
  exact entry_visits _ s i _ b rule.1 rule.2.1 rule.2.2 ((clauseLayout t false).isolated j i)

def findEntry (s : Tour (PortGraph.Arc t false)) (h : (clauseLayout t false).assignment s=bits)
    (c : Fin m) : {q : Fin (owned t c).length // (clauseLayout t false).lit bits c q=true ∧
      s.prevOf (.clause c)=fromPosition t ((owned t c).get q)} := by
  let seen (q : Fin (owned t c).length) :=
    decide (s.prevOf (.clause c)=fromPosition t ((owned t c).get q))
  have existsQ : ∃ q, seen q=true := by
    obtain ⟨q,hq⟩ := (clauseLayout t false).incoming c _ (s.incoming (.clause c))
    exact ⟨q,decide_eq_true (hq.symm.trans (slot_entry t ((owned t c).get q)))⟩
  let q := select (vertices _) seen existsQ
  refine ⟨q.val,?_,of_decide_eq_true q.property⟩
  let a := (owned t c).get q.val
  obtain ⟨via,_,rule⟩ := (rowLayout t false a.1).optional s
  have own : t.owner a.1 a.2=c := (mem_owned ..).mp (List.get_mem ..)
  have used := visit s a.1 a.2 (via a.2) (rule a.2)
  rw [own] at used
  rw [← h]
  exact beq_iff_eq.mpr ((rule a.2).2.2 (used.mp (of_decide_eq_true q.property)))

def read (s : Tour (PortGraph.Arc t false)) (h : (clauseLayout t false).assignment s=bits) :
    Picks t bits := fun c => ⟨(findEntry s h c).val,(findEntry s h c).property.1⟩

theorem read_matches (s : Tour (PortGraph.Arc t false)) (h : (clauseLayout t false).assignment s=bits) :
    Matches s (read s h) :=
  fun c => (findEntry s h c).property.2

/-- The selected clause entrances force both directions of every port crossing. -/
theorem row_rule (s : Tour (PortGraph.Arc t false)) (p : Picks t bits)
    (a : (clauseLayout t false).assignment s=bits) (h : Matches s p) (j : Fin r) :
    (rowLayout t false j).endsFollow s (bits j) ∧ ∀ i,
      (row t j).approach s (bits j) i ∧
      (row t j).middle s (bits j) (decide ((chosen p).pick (t.owner j i)=⟨j,i⟩)) i := by
  obtain ⟨via,ends,rule⟩ := (rowLayout t false j).optional s
  have dir : bits j=(rowLayout t false j).direction s := (congrFun a j).symm
  rw [dir]
  refine ⟨ends,fun i => ⟨(rule i).1,?_⟩⟩
  have used := visit s j i (via i) (rule i)
  rw [h] at used
  have same : decide ((chosen p).pick (t.owner j i)=⟨j,i⟩)=via i :=
    Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans
      ((Iff.intro (congrArg (fromPosition t)) (fromPosition_injective t)).trans used))
  rw [same]
  exact (rule i).2.1

theorem determined (s u : Tour (PortGraph.Arc t false)) (p : Picks t bits)
    (a : (clauseLayout t false).assignment s=bits) (b : (clauseLayout t false).assignment u=bits)
    (h : Matches s p) (g : Matches u p) : s.nextOf=u.nextOf := by
  have cmp {x y} (l : s.nextOf x=y) (r : u.nextOf x=y) := l.trans r.symm
  funext v
  rcases coverage t false v with ⟨j,hj⟩|⟨c,rfl⟩|⟨_,forced⟩
  · obtain ⟨es,rs⟩ := row_rule s p a h j
    obtain ⟨eu,ru⟩ := row_rule u p b g j
    rcases hj with rfl|rfl|⟨k,rfl⟩|⟨i,rfl|rfl⟩
    · cases d : bits j <;> rw [d] at es eu <;> exact cmp es.1 eu.1
    · cases d : bits j <;> rw [d] at es eu
      · exact cmp es.2.1 eu.2.1
      · exact cmp es.2.2.2 eu.2.2.2
    · cases d : bits j <;> rw [d] at es eu rs ru
      · cases k using Fin.cases with
        | zero => exact cmp es.2.2.2 eu.2.2.2
        | succ i => exact cmp (rs i).1.1 (ru i).1.1
      · cases k using Fin.lastCases with
        | last => exact cmp es.2.2.1 eu.2.2.1
        | cast i => exact cmp (rs i).1.1 (ru i).1.1
    · have l := rs i
      have r' := ru i
      cases d : bits j <;> rw [d] at l r'
      · exact cmp l.1.2 r'.1.2
      · cases z : decide ((chosen p).pick (t.owner j i)=⟨j,i⟩) <;> rw [z] at l r'
        · exact cmp l.2 r'.2
        · exact cmp l.2.1 r'.2.1
    · have l := rs i
      have r' := ru i
      cases d : bits j <;> rw [d] at l r'
      · cases z : decide ((chosen p).pick (t.owner j i)=⟨j,i⟩) <;> rw [z] at l r'
        · exact cmp l.2 r'.2
        · exact cmp l.2.1 r'.2.1
      · exact cmp l.1.2 r'.1.2
  · let x := (chosen p).pick c
    have l := ((row_rule s p a h x.1).2 x.2).2
    have r' := ((row_rule u p b g x.1).2 x.2).2
    have own : t.owner x.1 x.2=c := (chosen p).belongs c
    have goes : (chosen p).pick (t.owner x.1 x.2)=⟨x.1,x.2⟩ := by rw [own]
    change s.nextOf (.clause c)=u.nextOf (.clause c)
    rw [← own]
    cases d : bits x.1 <;> rw [d,decide_eq_true goes] at l r' <;> exact cmp l.2 r'.2
  · exact cmp (forced _ (s.follows v)) (forced _ (u.follows v))

end Rows
end NPFormal.OptionalTour
