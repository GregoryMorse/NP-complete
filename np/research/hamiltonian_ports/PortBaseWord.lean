import PortRowWord
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PortGraph
open PortSplice SelectorWalk

def startSpine (r k : Nat) : Fin (r+1) := ⟨r-k,by omega⟩

def suffixRow {r k : Nat} (fits : k+1≤r) : Fin r := ⟨r-(k+1),by omega⟩

def suffix {r m : Nat} {width : Fin r → Nat} (bits : Fin r → Bool) : (k : Nat) → k≤r → List (Vertex width m)
  | 0,_ => []
  | k+1,fits => rowWord bits (suffixRow fits) ++ (.spine (startSpine r k) :: suffix bits k (by omega))

def baseWord {r m : Nat} {width : Fin r → Nat} (bits : Fin r → Bool) : List (Vertex width m) :=
  .spine 0 :: suffix bits r (Nat.le_refl r)

theorem Choice.suffix_walk {r m : Nat} {width : Fin r → Nat} {t : Tape width m} {mandatory : Bool}
    {bits : Fin r → Bool} (choice : Choice t mandatory bits) (k : Nat) (fits : k≤r) :
    WalkBetween (link (Arc t mandatory) choice.via) (.spine (startSpine r k)) (suffix bits k fits) (.spine 0) := by
  induction k with
  | zero =>
    change link (Arc t mandatory) choice.via (.spine (startSpine r 0)) (.spine 0)
    rw [link,choice.via_spine]
    exact ⟨Fin.ext (Nat.sub_zero r),rfl⟩
  | succ k ih =>
    let j := suffixRow fits
    have before : j.castSucc=startSpine r (k+1) := Fin.ext rfl
    have after : j.succ=startSpine r k := Fin.ext (by
      change r-(k+1)+1=r-k
      omega)
    have walk := choice.row_walk j
    rw [before,after] at walk
    exact SelectorWalk.join walk (ih (by omega))

theorem Choice.base_walk {r m : Nat} {width : Fin r → Nat} {t : Tape width m} {mandatory : Bool}
    {bits : Fin r → Bool} (choice : Choice t mandatory bits) :
    WalkBetween (link (Arc t mandatory) choice.via) (.spine 0) (suffix bits r (Nat.le_refl r)) (.spine 0) := by
  simpa only [show startSpine r r=0 from Fin.ext (Nat.sub_self r)] using choice.suffix_walk r (Nat.le_refl r)

def InSuffix {r m : Nat} {width : Fin r → Nat} (k : Nat) : Vertex width m → Prop
  | .spine j => r-k<j.val
  | .row j _ => r-k≤j.val
  | .clause _ => False

theorem mem_suffix {r m : Nat} {width : Fin r → Nat} (bits : Fin r → Bool) (k : Nat) (fits : k≤r)
    (u : Vertex width m) : u ∈ suffix bits k fits ↔ InSuffix k u := by
  induction k with
  | zero =>
    cases u with
    | spine j =>
      have fit := j.isLt
      simp only [suffix,List.not_mem_nil,InSuffix,Nat.sub_zero, false_iff]
      omega
    | row j a =>
      have fit := j.isLt
      simp only [suffix,List.not_mem_nil,InSuffix,Nat.sub_zero,false_iff]
      omega
    | clause j => simp [suffix,InSuffix]
  | succ k ih =>
    rw [suffix,List.mem_append,List.mem_cons,ih (by omega),mem_rowWord]
    let j := suffixRow fits
    cases u with
    | spine p =>
      simp only [reduceCtorEq,exists_false,false_or,Vertex.spine.injEq,InSuffix]
      constructor
      · rintro (rfl|later)
        · change r-(k+1)<r-k
          omega
        · omega
      · intro ordered
        by_cases equal : p.val=r-k
        · exact Or.inl (Fin.ext equal)
        · exact Or.inr (by omega)
    | row p a =>
      simp only [reduceCtorEq,false_or,InSuffix]
      constructor
      · rintro (⟨x,seen⟩|later)
        · have index : p.val=r-(k+1) := congrArg Fin.val (Vertex.row.inj seen).1
          omega
        · omega
      · intro ordered
        by_cases equal : p.val=r-(k+1)
        · have atRow : p=j := Fin.ext equal
          subst p
          exact Or.inl ⟨a,rfl⟩
        · exact Or.inr (by omega)
    | clause c =>
      simp [InSuffix]

theorem suffix_nodup {r m : Nat} {width : Fin r → Nat} (bits : Fin r → Bool) (k : Nat) (fits : k≤r) :
    (suffix (width:=width) (m:=m) bits k fits).Nodup := by
  induction k with
  | zero => exact List.nodup_nil
  | succ k ih =>
    let j := suffixRow fits
    let z : Vertex width m := .spine (startSpine r k)
    have notSeen : z ∉ suffix bits k (by omega) := by
      intro viewed
      have impossible : r-k<r-k := (mem_suffix bits k _ z).mp viewed
      exact (Nat.not_lt_of_ge (Nat.le_refl _)) impossible
    change (rowWord bits j ++ (z :: suffix bits k (by omega))).Pairwise (· ≠ ·)
    rw [List.pairwise_append]
    refine ⟨rowWord_nodup bits j,List.nodup_cons.mpr ⟨notSeen,ih (by omega)⟩,?_⟩
    intro p listed q rest same
    subst q
    obtain ⟨a,rfl⟩ := (mem_rowWord bits j p).mp listed
    rcases List.mem_cons.mp rest with position|later
    · change Vertex.row j a = Vertex.spine (startSpine r k) at position
      cases position
    · have impossible : r-k≤r-(k+1) := (mem_suffix bits k _ _).mp later
      omega

theorem base_nodup {r m : Nat} {width : Fin r → Nat} (bits : Fin r → Bool) :
    (baseWord (width:=width) (m:=m) bits).Nodup := by
  refine List.nodup_cons.mpr ⟨?_,suffix_nodup bits r _⟩
  intro listed
  have wrong : r-r<0 := (mem_suffix bits r _ (.spine 0)).mp listed
  omega

theorem base_contains {r m : Nat} {width : Fin r → Nat} (bits : Fin r → Bool) (u : Vertex width m) :
    u ∈ baseWord bits ↔ ∀ c,u≠.clause c := by
  simp only [baseWord,List.mem_cons,mem_suffix]
  cases u with
  | spine k =>
    constructor
    · intro _ _ impossible
      cases impossible
    · intro _
      by_cases h : k.val=0
      · exact Or.inl (congrArg Vertex.spine (Fin.ext h))
      · exact Or.inr (by change r-r<k.val; omega)
  | row j x => simp [InSuffix]
  | clause c => simp [InSuffix]

end NPFormal.PortGraph
