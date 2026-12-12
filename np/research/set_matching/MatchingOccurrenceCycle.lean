import Std
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.MatchingOccurrenceCycle

def occurrences {n m : Nat} (owner : Fin m → Fin n) (v : Fin n) : List (Fin m) :=
  (List.finRange m).filter (fun i => owner i == v)

theorem listed {n m : Nat} (owner : Fin m → Fin n) (v : Fin n) (i : Fin m) :
    i ∈ occurrences owner v ↔ owner i = v := by
  simp [occurrences]

abbrev Slot {n m : Nat} (owner : Fin m → Fin n) := Σ v, Fin (occurrences owner v).length

def read {n m : Nat} (owner : Fin m → Fin n) (slot : Slot owner) : Fin m :=
  (occurrences owner slot.1).get slot.2

theorem owner_read {n m : Nat} (owner : Fin m → Fin n) (slot : Slot owner) :
    owner (read owner slot) = slot.1 :=
  (listed owner _ _).mp (List.get_mem _ _)

def locate {n m : Nat} (owner : Fin m → Fin n) (i : Fin m) : Slot owner :=
  ⟨owner i,⟨(occurrences owner (owner i)).idxOf i,
    List.idxOf_lt_length_of_mem ((listed owner (owner i) i).mpr rfl)⟩⟩

@[simp] theorem read_locate {n m : Nat} (owner : Fin m → Fin n) (i : Fin m) :
    read owner (locate owner i) = i := List.getElem_idxOf _

theorem read_injective {n m : Nat} (owner : Fin m → Fin n) (s t : Slot owner)
    (same : read owner s = read owner t) : s = t := by
  have var := (owner_read owner s).symm.trans ((congrArg owner same).trans (owner_read owner t))
  obtain ⟨v,j⟩ := s
  obtain ⟨u,k⟩ := t
  change v=u at var
  subst u
  have noDup : (occurrences owner v).Nodup := (List.nodup_finRange m).filter (fun i => owner i == v)
  have eq : j=k := Fin.ext (noDup.getElem_inj.mp same)
  cases eq
  rfl

@[simp] theorem locate_read {n m : Nat} (owner : Fin m → Fin n) (s : Slot owner) :
    locate owner (read owner s) = s :=
  read_injective owner _ _ (read_locate owner _)

def advance {k : Nat} (i : Fin k) : Fin k :=
  if h : i.val+1 < k then ⟨i.val+1,h⟩ else ⟨0,by have := i.isLt; omega⟩

def retreat {k : Nat} (i : Fin k) : Fin k :=
  if i.val=0 then ⟨k-1,by have := i.isLt; omega⟩ else ⟨i.val-1,by have := i.isLt; omega⟩

theorem advance_value {k : Nat} (i : Fin k) : (advance i).val = (if i.val+1 < k then i.val+1 else 0) := by
  unfold advance
  split <;> rfl

theorem retreat_value {k : Nat} (i : Fin k) : (retreat i).val = (if i.val=0 then k-1 else i.val-1) := by
  unfold retreat
  split <;> rfl

@[simp] theorem advance_retreat {k : Nat} (i : Fin k) : advance (retreat i) = i := by
  apply Fin.ext
  have bound := i.isLt
  simp only [advance_value,retreat_value]
  split <;> split <;> omega

@[simp] theorem retreat_advance {k : Nat} (i : Fin k) : retreat (advance i) = i := by
  apply Fin.ext
  have bound := i.isLt
  simp only [retreat_value,advance_value]
  split <;> split <;> omega

def forward {n m : Nat} {owner : Fin m → Fin n} (s : Slot owner) : Slot owner := ⟨s.1,advance s.2⟩

def backward {n m : Nat} {owner : Fin m → Fin n} (s : Slot owner) : Slot owner := ⟨s.1,retreat s.2⟩

def next {n m : Nat} (owner : Fin m → Fin n) (i : Fin m) := read owner (forward (locate owner i))

def previous {n m : Nat} (owner : Fin m → Fin n) (i : Fin m) := read owner (backward (locate owner i))

theorem next_previous {n m : Nat} (owner : Fin m → Fin n) (i : Fin m) : next owner (previous owner i) = i := by
  rw [next,previous,locate_read]
  have eq (s : Slot owner) : forward (backward s) = s := by cases s; simp [forward,backward]
  rw [eq,read_locate]

theorem previous_next {n m : Nat} (owner : Fin m → Fin n) (i : Fin m) : previous owner (next owner i) = i := by
  rw [previous,next,locate_read]
  have eq (s : Slot owner) : backward (forward s) = s := by cases s; simp [forward,backward]
  rw [eq,read_locate]

theorem owner_next {n m : Nat} (owner : Fin m → Fin n) (i : Fin m) : owner (next owner i) = owner i :=
  owner_read owner _

theorem cycle_constant {k : Nat} {A : Type} (w : Fin k → A) (equal : ∀ i, w (advance i)=w i)
    (i j : Fin k) : w i = w j := by
  have nonempty : 0<k := by have := i.isLt; omega
  have agrees (t : Nat) : ∀ ht : t<k, w ⟨t,ht⟩ = w ⟨0,nonempty⟩ := by
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      let prev : Fin k := ⟨t,by omega⟩
      have step : advance prev = ⟨t+1,ht⟩ := dite_eq_left ht
      exact (congrArg w step.symm).trans ((equal prev).trans (ih prev.isLt))
  exact (agrees i.val i.isLt).trans (agrees j.val j.isLt).symm

/-- The two occurrence columns of the matching construction force both
    complementarity at each occurrence and equality along its variable cycle. -/
def Closed {n m : Nat} (owner : Fin m → Fin n) (yes no : Fin m → Bool) : Prop :=
  ∀ i, yes i = !(no i) ∧ yes (next owner i) = !(no i)

theorem closed_consistency {n m : Nat} (owner : Fin m → Fin n) (yes no : Fin m → Bool)
    (closed : Closed owner yes no) (i j : Fin m) (same : owner i=owner j) : yes i = yes j := by
  have preserved (k : Fin m) : yes (next owner k)=yes k := (closed k).2.trans (closed k).1.symm
  have along (v : Fin n) (s : Fin (occurrences owner v).length) :
      yes (read owner ⟨v,advance s⟩) = yes (read owner ⟨v,s⟩) := by
    have h := preserved (read owner ⟨v,s⟩)
    rw [next,locate_read] at h
    exact h
  obtain ⟨v,s,hi⟩ : ∃ v s, (⟨v,s⟩ : Slot owner) = locate owner i := ⟨_,_,rfl⟩
  obtain ⟨u,t,hj⟩ : ∃ u t, (⟨u,t⟩ : Slot owner) = locate owner j := ⟨_,_,rfl⟩
  have left := (congrArg (read owner) hi).trans (read_locate owner i)
  have right := (congrArg (read owner) hj).trans (read_locate owner j)
  have uv : v=u := (owner_read owner _).symm.trans
    (((congrArg owner left).trans (same.trans (congrArg owner right).symm)).trans (owner_read owner _))
  subst u
  rw [← left,← right]
  exact cycle_constant (fun k => yes (read owner ⟨v,k⟩)) (along v) s t

def extract {n m : Nat} (owner : Fin m → Fin n) (yes : Fin m → Bool)
    (unused : Fin n → Bool) (v : Fin n) : Bool :=
  if h : 0 < (occurrences owner v).length then yes (read owner ⟨v,⟨0,h⟩⟩) else unused v

theorem closed_extract {n m : Nat} (owner : Fin m → Fin n) (yes no : Fin m → Bool)
    (closed : Closed owner yes no) (unused : Fin n → Bool) (i : Fin m) :
    extract owner yes unused (owner i) = yes i := by
  have live := (locate owner i).2.isLt
  change _ < (occurrences owner (owner i)).length at live
  unfold extract
  rw [dite_eq_left (by omega)]
  exact closed_consistency owner yes no closed _ i (owner_read owner _)

theorem extract_roundtrip {n m : Nat} (owner : Fin m → Fin n) (w : Fin n → Bool) (v : Fin n) :
    extract owner (fun i => w (owner i)) w v = w v := by
  unfold extract
  split
  · rename_i h
    exact congrArg w (owner_read owner ⟨v,⟨0,h⟩⟩)
  · rfl

end NPFormal.MatchingOccurrenceCycle
