import ChoiceGraph
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace SubsetChoices
open NPFormal

open FiniteRegions OrCubeBounds LocalTupleGraph

theorem permMass {A : Type} {xs ys : List A} (h : xs.Perm ys) (f : A → Nat) :
    mass xs f=mass ys f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [mass] at *; exact ih
  | swap => simp [mass,Nat.add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

theorem parts {A B : Type} (e : Enumeration A) (d : Enumeration B)
    (f : Sum A B → Nat) :
    mass (e.sum d).values f=mass e.values (fun x => f (.inl x))+mass d.values (fun x => f (.inr x)) := by
  simp [Enumeration.sum,mass,List.map_map,Function.comp_def]

theorem overList {A B : Type} (xs : List A) (ys : A → List B) (f : B → Nat) :
    mass (xs.flatMap ys) f=mass xs (fun x => mass (ys x) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [mass] at *; exact ih

theorem blockMass {n : Nat} (i : Fin n) (d : Fin n → Nat) :
    mass (List.finRange n) (fun j => if i=j then d j else 0)=d i := by
  have one : card (List.finRange n) (fun j => j==i)=1 := by
    simp [card,List.filter_beq,(List.nodup_finRange n).count_of_mem (List.mem_finRange i)]
  have eq : (fun j => if i=j then d j else 0)=(fun j => d i*indicator (j==i)) := by
    funext j
    by_cases h : i=j <;> simp [h,indicator,Ne.symm]
  rw [eq,mass_mul,← card_mass,one,Nat.mul_one]

namespace Plan
variable (p : Plan)
def lefts := (finEnumeration p.n).product BooleanGadgets.boolEnumeration
def rights : Enumeration p.Right :=
  OrderedIncidenceCounts.sigmaEnumeration (finEnumeration p.m) (fun j => finEnumeration (p.d j))
def all := p.lefts.sum p.rights

theorem leftMass (f : p.Left → Nat) :
    mass p.lefts.values f=mass (List.finRange p.n) (fun i => f (i,false)+f (i,true)) := by
  unfold lefts Enumeration.product
  rw [overList]
  simp [BooleanGadgets.boolEnumeration,finEnumeration,mass]

theorem rightMass (f : p.Right → Nat) : mass p.rights.values f=
    mass (List.finRange p.m) (fun j => mass (List.finRange (p.d j)) (fun k => f ⟨j,k⟩)) := by
  unfold rights OrderedIncidenceCounts.sigmaEnumeration
  rw [overList]
  simp [finEnumeration,mass,List.map_map,Function.comp_def]

def missed (v : p.Vertex) := card p.all.values (fun u => !(p.link v u))
def pinsAt (r : p.Right) := card p.lefts.values (fun x => !(p.fits x r))

theorem leftDeg (x : p.Left) :
    p.missed (.inl x)=2+card p.rights.values (fun r => !(p.fits x r)) := by
  unfold missed all
  rw [card_mass,parts,leftMass,card_mass]
  apply congrArg (·+_)
  refine Eq.trans ?_ (blockMass x.1 (fun _ => 2))
  apply mass_congr
  intro i
  by_cases same : x.1=i <;> simp [link,same,indicator]

theorem rightDeg (r : p.Right) : p.missed (.inr r)=p.pinsAt r+p.d r.1 := by
  unfold missed all pinsAt
  rw [card_mass,parts,rightMass,card_mass]
  apply congrArg (_+·)
  refine Eq.trans ?_ (blockMass r.1 p.d)
  apply mass_congr
  intro j
  simp only [link,mass_const,List.length_finRange]
  by_cases same : r.1=j <;> simp [link,same,indicator]

theorem total : mass p.all.values p.missed =
    2*p.n*2 + 2*mass p.rights.values p.pinsAt + mass (List.finRange p.m) (fun j => p.d j*p.d j) := by
  unfold all
  rw [parts]
  simp only [leftDeg,rightDeg]
  rw [mass_add,mass_add,mass_const]
  have swap := card_swap p.lefts.values p.rights.values (fun x r => !(p.fits x r))
  have sub : mass p.rights.values (fun r => p.d r.fst)=
      mass (List.finRange p.m) (fun j => p.d j*p.d j) := by
    rw [rightMass]
    simp only [mass_const,List.length_finRange]
  change _=mass p.rights.values p.pinsAt at swap
  rw [swap,sub]
  simp only [lefts,Enumeration.product_length,finEnumeration,BooleanGadgets.boolEnumeration,List.length_finRange,List.length_cons,
    List.length_nil]
  omega

theorem diagonalSum :
    mass p.all.values p.missed=GraphComplements.edgeCount p.output.graph*2+p.order := by
  let enum := p.all.map p.ids
  have perm : enum.values.Perm (List.finRange p.order) :=
    (List.perm_ext_iff_of_nodup enum.nodup (List.nodup_finRange _)).mpr
      (fun a => iff_of_true (enum.complete a) (List.mem_finRange a))
  let missingEdge := fun i j : Fin p.order => !(p.host.adjacent i j)
  let degree := fun i => card (List.finRange p.order) (missingEdge i)
  have eq (a : p.Vertex) : degree (p.ids.encode a)=p.missed a := by
    unfold degree
    rw [card_mass,← permMass perm]
    unfold missed
    rw [card_mass]
    simp [enum,Enumeration.map,mass,List.map_map,Function.comp_def,missingEdge,host,p.ids.decode_encode]
  have changeIds : mass p.all.values p.missed=mass (List.finRange p.order) degree := by
    rw [← permMass perm]
    simp [enum,Enumeration.map,mass,List.map_map,Function.comp_def,eq]
  let adj := p.output.graph.adjacent
  have degreeEq (i : Fin p.order) : degree i =
      card (List.finRange p.order) (fun j => i != j && adj i j) + 1 := by
    have diff : (fun j => missingEdge i j && (i != j))=(fun j => i != j && adj i j) := by
      funext j
      by_cases same : i=j
      · subst j; simp
      · have diff : (i != j)=true := bne_iff_ne.mpr same
        have graph : adj i j=missingEdge i j := GraphComplements.offdiagonal p.host i j same
        rw [diff,graph,Bool.true_and,Bool.and_true]
    have diag : (fun j => missingEdge i j && !(i != j))=(fun j => j==i) := by
      funext j
      by_cases same : i=j
      · subst j; simp [missingEdge,p.within i i rfl]
      · rw [show (i != j)=true from bne_iff_ne.mpr same,show (j==i)=false from beq_eq_false_iff_ne.mpr (Ne.symm same)]; simp
    have h := card_partition (List.finRange p.order) (missingEdge i) (fun j => i != j)
    rw [diff,diag] at h
    have single : card (List.finRange p.order) (fun j => j==i)=1 := by
      simp [card,List.filter_beq,(List.nodup_finRange _).count_of_mem (List.mem_finRange i)]
    rw [single] at h
    exact h.symm
  have twice := FiniteGraphCounts.doubled adj p.output.graph.symmetric
  rw [changeIds,mass_congr _ _ _ degreeEq,mass_add,mass_const,List.length_finRange,Nat.one_mul]
  unfold GraphComplements.edgeCount
  rw [← twice]
  simp only [mass,card,HamiltonianBounds.arcs,List.length_flatMap,List.length_map]
  rfl

theorem edges :
    GraphComplements.edgeCount p.output.graph =
      p.n+mass (List.finRange p.m) (fun j => pairs (p.d j))+mass p.rights.values p.pinsAt := by
  have split := mass_congr (List.finRange p.m) _ _ (fun j => pairs_twice (p.d j))
  rw [mass_add,mass_mul] at split
  have eq := p.diagonalSum.symm.trans p.total
  unfold order at eq
  rw [SequentialSlots.size_eq_sum] at eq
  change _ + mass (List.finRange p.m) p.d=_ at split
  unfold mass at *
  omega

end Plan
end SubsetChoices
