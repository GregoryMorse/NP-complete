import NPFormal.CSP.OneHotProduct
import NPFormal.GuardedPrograms
import NPFormal.Composition
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.OneHotProductRows
open OneHotProduct GadgetSubstitution

structure Rectangle (n r c : Nat) where
  fits : n≤r*c
  columns_positive : 0<c

abbrev Word (n r c : Nat) := Fin (n+(r+c)) → Bool

def inputId {n r c : Nat} (i : Fin n) : Fin (n+(r+c)) := i.castAdd (r+c)
def rowId {n r c : Nat} (i : Fin r) : Fin (n+(r+c)) := (i.castAdd c).natAdd n
def colId {n r c : Nat} (i : Fin c) : Fin (n+(r+c)) := (i.natAdd r).natAdd n

def state {n r c : Nat} (w : Word n r c) : State n r c :=
  ⟨w ∘ inputId,w ∘ rowId,w ∘ colId⟩

def stateWords (n r c : Nat) : WitnessEquiv (State n r c) (Word n r c) :=
  let view : WitnessEquiv (State n r c) ((Fin n → Bool) × ((Fin r → Bool) × (Fin c → Bool))) :=
    ⟨fun s => (s.input,(s.rows,s.cols)),fun (x,(a,b)) => ⟨x,a,b⟩,
      fun s => by cases s; rfl,fun _ => rfl⟩
  (view.trans ((WitnessEquiv.refl _).product (PrivateLayout.join r c Bool))).trans
    (PrivateLayout.join n (r+c) Bool)

abbrev rank {n r c : Nat} (g : Rectangle n r c) := WitnessEquiv.finProduct r c g.columns_positive

def placement {n r c : Nat} (g : Rectangle n r c) : Placement n r c where
  address i := (rank g).decode (i.castLE g.fits)
  injective := by
    intro i j same
    have codes := congrArg (rank g).encode same
    rw [(rank g).encode_decode,(rank g).encode_decode] at codes
    exact Fin.ext (congrArg (fun x : Fin (r*c) => x.val) codes)

def padRank {n r c : Nat} (i : Fin (r*c-n)) : Fin (r*c) :=
  ⟨n+i.val,by have bound := i.isLt; omega⟩

def filled {n r c : Nat} (g : Rectangle n r c) (i : Fin n) : Formula (Fin (n+(r+c))) :=
  let x := inputId i
  let a := rowId ((placement g).address i).1
  let b := colId ((placement g).address i).2
  [[⟨x,false⟩,⟨a,true⟩],[⟨x,false⟩,⟨b,true⟩],[⟨a,false⟩,⟨b,false⟩,⟨x,true⟩]]

def padded {n r c : Nat} (g : Rectangle n r c) (i : Fin (r*c-n)) : List (Signed (Fin (n+(r+c)))) :=
  let (a,b) := (rank g).decode (padRank i)
  [⟨rowId a,false⟩,⟨colId b,false⟩]

def guards {n r c : Nat} (g : Rectangle n r c) : Formula (Fin (n+(r+c))) :=
  (List.finRange n).flatMap (filled g) ++ (List.finRange (r*c-n)).map (padded g)

theorem filled_valid {n r c : Nat} (g : Rectangle n r c) (w : Word n r c) (i : Fin n) :
    evaluate .cnf (filled g i) w=true ↔
      ((state w).input i=true ↔ (state w).rows ((placement g).address i).1=true ∧
        (state w).cols ((placement g).address i).2=true) := by
  cases x : w (inputId i) <;> cases a : w (rowId ((placement g).address i).1) <;>
    cases b : w (colId ((placement g).address i).2) <;>
    simp [filled,state,evaluate,rowTruth,Signed.eval,x,a,b]

theorem padded_valid {n r c : Nat} (g : Rectangle n r c) (w : Word n r c) (i : Fin (r*c-n)) :
    evaluate .cnf [padded g i] w=true ↔ ¬((state w).rows ((rank g).decode (padRank i)).1=true ∧
      (state w).cols ((rank g).decode (padRank i)).2=true) := by
  cases a : w (rowId ((rank g).decode (padRank i)).1) <;>
    cases b : w (colId ((rank g).decode (padRank i)).2) <;>
    simp [padded,state,evaluate,rowTruth,Signed.eval,a,b]

theorem padding_iff {n r c : Nat} (g : Rectangle n r c) (s : State n r c) :
    (∀ z : Fin (r*c-n),¬(s.rows ((rank g).decode (padRank z)).1=true ∧
      s.cols ((rank g).decode (padRank z)).2=true)) ↔
      ∀ a b,s.rows a=true → s.cols b=true → ∃ i,(placement g).address i=(a,b) := by
  constructor
  · intro blocked a b ha hb
    let k := (rank g).encode (a,b)
    by_cases present : k.val<n
    · let i : Fin n := ⟨k.val,present⟩
      have eq : i.castLE g.fits=k := Fin.ext rfl
      exact ⟨i,(congrArg (rank g).decode eq).trans ((rank g).decode_encode _)⟩
    · let i : Fin (r*c-n) := ⟨k.val-n,by have bound := k.isLt; omega⟩
      have eq : padRank i=k := Fin.ext (by change n+(k.val-n)=k.val; omega)
      have both := blocked i
      rw [eq,(rank g).decode_encode] at both
      exact (both ⟨ha,hb⟩).elim
  · intro total z both
    obtain ⟨v,same⟩ := total _ _ both.1 both.2
    have eq := congrArg (rank g).encode same
    change (rank g).encode ((rank g).decode (v.castLE g.fits))=
      (rank g).encode ((rank g).decode (padRank z)) at eq
    rw [(rank g).encode_decode,(rank g).encode_decode] at eq
    have val := congrArg Fin.val eq
    change v.val=n+z.val at val
    have bound := v.isLt
    omega

theorem guards_valid {n r c : Nat} (g : Rectangle n r c) (w : Word n r c) :
    evaluate .cnf (guards g) w=true ↔
      (∀ i,(state w).input i=true ↔ (state w).rows ((placement g).address i).1=true ∧
        (state w).cols ((placement g).address i).2=true) ∧
      (∀ a b,(state w).rows a=true → (state w).cols b=true → ∃ i,(placement g).address i=(a,b)) := by
  rw [guards,GuardedPrograms.evaluate_append,Bool.and_eq_true,← padding_iff]
  apply and_congr
  · simp only [evaluate,List.all_flatMap,List.all_eq_true,List.mem_finRange,true_implies]
    exact forall_congr' (fun i => by
      simpa only [evaluate,List.all_eq_true] using filled_valid g w i)
  · simp only [evaluate,List.all_map,List.all_eq_true,Function.comp_def,List.mem_finRange,true_implies]
    exact forall_congr' (fun i => by
      simpa only [evaluate,List.all_cons,List.all_nil,Bool.and_true] using padded_valid g w i)

theorem guard_clauses {n r c : Nat} (g : Rectangle n r c) : (guards g).length=3*n+(r*c-n) := by
  simp [guards,filled,List.length_flatMap,List.map_const',List.sum_replicate_nat,Nat.mul_comm]

theorem guard_occurrences {n r c : Nat} (g : Rectangle n r c) :
    ((guards g).map List.length).sum=7*n+2*(r*c-n) := by
  change ClauseCosts.cost id (guards g)=_
  rw [guards,ClauseCosts.append,ClauseCosts.flatMap]
  simp [ClauseCosts.cost,filled,padded,List.map_map,Function.comp_def,List.map_const',List.sum_replicate_nat,Nat.mul_comm]

theorem guard_width {n r c : Nat} (g : Rectangle n r c) : ClauseCosts.width (guards g)=if n=0 then
    (if r*c=0 then 0 else 2) else 3 := by
  have widths : ((guards g).map List.length)=List.flatten (List.replicate n [2,2,3]) ++
      List.replicate (r*c-n) 2 := by
    simp [guards,filled,padded,List.map_flatMap,List.flatMap_def,List.map_map,Function.comp_def,List.map_const']
  rw [ClauseCosts.width,widths]
  have tail (k : Nat) : (List.replicate k 2).foldr max 0=if k=0 then 0 else 2 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ,ih]; split <;> decide
  have head (k : Nat) : (List.flatten (List.replicate k [2,2,3])).foldr max 0=if k=0 then 0 else 3 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ,ih]; split <;> decide
  rw [List.foldr_append,ClauseCosts.foldr_max,head,tail]
  by_cases h : n=0
  · subst n; simp
  · by_cases z : r*c-n=0 <;> simp [h,z]

end NPFormal.OneHotProductRows
