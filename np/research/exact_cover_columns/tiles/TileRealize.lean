import TileMinimum
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace CoverTiles

open NPFormal
def forkTiles (i : Fin 4) : W := [AB,B,AC,C].get i
def starTiles (i : Fin 5) : W := [F,C,A,B,O].get i
def fourth : List (List (Contact 5)) := [[.middle true,.aux 2,.aux 4]]

theorem forkLaw (x y z : Bool) (w : Mask 4) :
    localLaw forkTiles [] (!x,y,z) w ↔ check4 x y z (w 0) (w 1) (w 2) (w 3) := by
  have cols : covers forkTiles (!x,y,z) w ↔ check4 x y z (w 0) (w 1) (w 2) (w 3) := by
    change (bit (w 0)+(0+(bit (w 2)+0))=bit (!x) ∧ bit (w 0)+(bit (w 1)+(0+0))=bit y ∧
      0+(0+(bit (w 2)+bit (w 3)))=bit z) ↔ _
    cases x <;> cases y <;> cases z <;> simp [check4,bit] <;> omega
  simp [localLaw,cols]

theorem starLaw (x y z : Bool) (w : Mask 5) :
    localLaw starTiles fourth (!y,!z,x) w ↔ check5 x y z (w 0) (w 1) (w 2) (w 3) (w 4) := by
  have eq : localLaw starTiles fourth (!y,!z,x) w ↔
      (covers starTiles (!y,!z,x) w ∧ tally [.middle true,.aux 2,.aux 4] (!y,!z,x) w=1) := by
    simp [localLaw,fourth]
  rw [eq]
  change ((bit (w 0)+(0+(bit (w 2)+(0+0)))=bit (!y) ∧ bit (w 0)+(0+(0+(bit (w 3)+0)))=bit (!z) ∧
    bit (w 0)+(bit (w 1)+(0+(0+0)))=bit x) ∧ bit (!z==true)+(bit (w 2)+bit (w 4))=1) ↔ _
  cases x <;> cases y <;> cases z <;> simp [check5,bit,and_assoc] <;> grind

theorem forkTruth (t : W) : (∃ w,localLaw forkTiles [] t w) ↔ t≠A := by
  obtain ⟨i,y,z⟩ := t
  let x := !i
  have e : i=(!x) := by simp [x]
  rw [e]
  have ok : (!x,y,z)≠A ↔ (x||y||z)=true := by
    cases i <;> cases y <;> cases z <;> simp [A,x]
  rw [ok]
  constructor
  · rintro ⟨w,g⟩
    exact (four _ _ _ _ _ _ _).1 ((forkLaw x y z w).mp g)
  intro g
  let w : Mask 4 := fun i => (decisionWord x y z).get i
  exact ⟨w,(forkLaw x y z w).mpr ((four _ _ _ _ _ _ _).2 g rfl)⟩

theorem starTruth (t : W) : (∃ w,localLaw starTiles fourth t w) ↔ t≠AB := by
  obtain ⟨i,j,x⟩ := t
  let y := !i
  let z := !j
  have e : (i,j,x)=(!y,!z,x) := by simp [y,z]
  rw [e]
  have ok : (!y,!z,x)≠AB ↔ (x||y||z)=true := by
    cases i <;> cases j <;> cases x <;> simp [AB,y,z]
  rw [ok]
  constructor
  · rintro ⟨w,g⟩
    exact ((five _ _ _ _ _ _ _ _).mp ((starLaw x y z w).mp g)).1
  intro g
  let w : Mask 5 := fun i => (exactWord x y z).get i
  exact ⟨w,(starLaw x y z w).mpr ((five _ _ _ _ _ _ _ _).mpr ⟨g,rfl⟩)⟩

def forkShape : Projection 4 where
  bad := A
  order := by simp
  p := forkTiles
  split := by
    intro g m
    simp at m
    rcases m with rfl|rfl|rfl
    · exact ⟨0,2,by decide,rfl,rfl⟩
    · exact ⟨0,1,by decide,rfl,rfl⟩
    · exact ⟨2,3,by decide,rfl,rfl⟩
  ok := localLaw forkTiles []
  marks _ _ h := h.1
  truth := forkTruth
  linear := localClosed _ _

def starShape : Projection 5 where
  bad := AB
  order := by simp
  p := starTiles
  split := by
    intro g m
    simp at m
    rcases m with rfl|rfl|rfl
    · exact ⟨0,2,by decide,rfl,rfl⟩
    · exact ⟨0,3,by decide,rfl,rfl⟩
    · exact ⟨0,1,by decide,rfl,rfl⟩
  ok := localLaw starTiles fourth
  marks _ _ h := h.1
  truth := starTruth
  linear := localClosed _ _

theorem starUnique : starShape.unique := by
  rintro ⟨i,j,x⟩ w v hw hv
  have word (u : Mask 5) (good : starShape.ok (i,j,x) u) :
      [u 0,u 1,u 2,u 3,u 4]=exactWord x (!i) (!j) := by
    apply ((five _ _ _ _ _ _ _ _).mp _).2
    exact (starLaw x (!i) (!j) u).mp (by simpa [starShape] using good)
  have eq := (word w hw).trans (word v hv).symm
  simp at eq
  funext k
  have cases' : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
  rcases cases' with rfl|rfl|rfl|rfl|rfl <;> simp_all

theorem admissible (e : Bool) (d : Nat) (h : d≤3) : Bid e d false (price e d) := by
  have cases' : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
  rcases cases' with rfl|rfl|rfl|rfl
  · exact .empty
  · refine .unit (m:=0) [[.left true]] false ?_ (by simp)
    intro x
    simp [tests,tally,Contact.read,FiniteRegions.mass,bit]
  · refine .pair (m:=1) [[.left false,.middle false,.aux 0]] false ?_ (by simp)
    intro x y
    simp [tests,tally,Contact.read,FiniteRegions.mass]
    constructor
    · rintro ⟨w,h⟩
      cases x <;> cases y <;> simp [bit] at h ⊢ <;> omega
    · intro hot
      exact ⟨fun _ => x && y,by cases x <;> cases y <;> simp [bit] at *⟩
  · cases e
    · exact .triple forkShape [] false (fun _ _ => Iff.rfl) (by simp) (by simp) (by simp)
    exact .triple starShape fourth false (fun _ _ => Iff.rfl) (by simp [fourth])
      (fun _ _ => starUnique) (by simp)

theorem member {n : Nat} (e t : Bool) (rs : List (Row n)) (narrow' : narrow rs) :
    Portfolio e rs t ((bill e rs).tagged t) := by
  induction rs with
  | nil =>
    cases t
    · exact .fixed
    exact .tag 1 0 0 (by decide)
  | cons r rs ih =>
    have h := ih (fun c m => narrow' c (List.mem_cons_of_mem _ m))
    have step := Portfolio.cons (r:=r) (admissible e r.length (narrow' _ (by simp)).1) h
    simpa [bill,Cost.tagged,Cost.plus,Nat.add_assoc] using step

end CoverTiles
