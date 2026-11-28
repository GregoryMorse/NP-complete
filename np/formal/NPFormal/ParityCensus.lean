import NPFormal.MajorityClosure
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192

namespace NPFormal.ParityCensus

def evenWorlds : List Nat := [0,3,5,6,9,10,12,15]

def evenAt (i : Fin 8) : Nat := evenWorlds.get i

def chosen (mask : Nat) : List Nat :=
  ((List.finRange 8).filter (fun i => mask.testBit i.val)).map evenAt

def majority (a b c : Nat) : Nat := (a &&& b) ||| (a &&& c) ||| (b &&& c)

def closed (worlds : List Nat) : Bool :=
  worlds.all (fun a => worlds.all (fun b => worlds.all (fun c => worlds.contains (majority a b c))))

def code (worlds : List Nat) : Nat := (worlds.map (fun u => 2^u)).sum

def maximumMasks : List Nat := [1632,4680,5160,33345,33825,36873]

theorem capacity : ∀ mask : Fin 256,closed (chosen mask.val)=true → (chosen mask.val).length≤4 := by
  simp only [Fin.forall_fin_succ]
  repeat' constructor
  all_goals decide +kernel

theorem maximum_patterns : ∀ mask : Fin 256,closed (chosen mask.val)=true →
    (chosen mask.val).length=4 → code (chosen mask.val)∈maximumMasks := by
  simp only [Fin.forall_fin_succ]
  repeat' constructor
  all_goals decide +kernel

theorem maximum_balanced : ∀ mask : Fin 256,closed (chosen mask.val)=true →
    (chosen mask.val).length=4 → ∀ i : Fin 4,
      ((chosen mask.val).filter (fun u => u.testBit i.val)).length=2 := by
  simp only [Fin.forall_fin_succ]
  repeat' constructor
  all_goals decide +kernel

theorem fixed_capacity : ∀ mask : Fin 256,closed (chosen mask.val)=true →
    ∀ i : Fin 4,∀ sign : Bool,(chosen mask.val).all (fun u => u.testBit i.val == sign)=true →
      (chosen mask.val).length≤2 := by
  simp only [Fin.forall_fin_succ]
  repeat' constructor
  all_goals decide +kernel

theorem evenAt_mem (i : Fin 8) : evenAt i∈evenWorlds := List.get_mem _ _

theorem evenAt_small (i : Fin 8) : evenAt i<16 := by
  revert i
  decide +kernel

theorem evenAt_complete {u : Nat} (member : u∈evenWorlds) : ∃ i : Fin 8,evenAt i=u :=
  List.mem_iff_get.mp member

theorem chosen_mem (mask u : Nat) :
    u∈chosen mask ↔ ∃ i : Fin 8,evenAt i=u ∧ mask.testBit i.val=true := by
  simp only [chosen,List.mem_map,List.mem_filter,List.mem_finRange,true_and]
  exact ⟨fun ⟨i,selected,same⟩ => ⟨i,same,selected⟩,
    fun ⟨i,same,selected⟩ => ⟨i,selected,same⟩⟩

end NPFormal.ParityCensus
