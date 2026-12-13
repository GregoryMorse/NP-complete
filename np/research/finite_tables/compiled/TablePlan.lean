import TableStar
import NPFormal.CSP.TableEndpoints
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace ClauseTables
open NPFormal FiniteDomainTables FirstTrueStar

open LocalTupleClauses

def small (p : CNF) (c : Nat) := (clauses p).filter (fun r => r.length≤c)
def large (p : CNF) (c : Nat) := (clauses p).filter (fun r => c<r.length)
abbrev Idx (p : CNF) (c : Nat) := Fin (large p c).length
abbrev row (p : CNF) (c : Nat) (i : Idx p c) := (large p c).get i
abbrev width (p : CNF) (c : Nat) (i : Idx p c) := (row p c i).length

theorem wide (p : CNF) (c : Nat) (i : Idx p c) : c<width p c i :=
  of_decide_eq_true (List.mem_filter.mp (List.get_mem (large p c) i)).2

theorem split_sat (p : CNF) (c : Nat) (x : Fin p.n → Bool) :
    p.Satisfied x ↔ (∀ r∈small p c,hot r x) ∧ ∀ i,hot (row p c i) x := by
  apply ((PalomarBridge.satisfied_iff_all (output p) x).symm.trans (satisfied p x)).symm.trans
  change ((clauses p).all fun r => r.any fun l => l.eval x)=true ↔ _
  simp only [List.all_eq_true,List.any_eq_true]
  constructor
  · intro h
    exact ⟨fun _ a => h _ (List.mem_filter.mp a).1,
      fun i => h _ (List.mem_filter.mp (List.get_mem (large p c) i)).1⟩
  · rintro ⟨a,b⟩ r seen
    by_cases h : r.length≤c
    · exact a r (List.mem_filter.mpr ⟨seen,decide_eq_true h⟩)
    · have inLarge : r∈large p c := List.mem_filter.mpr ⟨seen,decide_eq_true (Nat.lt_of_not_ge h)⟩
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp inLarge
      exact b i

structure Plan (p : CNF) (c : Nat) where
  free : Nat
  copies : Idx p c → Nat
  pos : ∀ i,0<copies i

namespace Plan
variable {p : CNF} {c : Nat} (a : Plan p c)

abbrev base := p.n+a.free
abbrev total := a.base+(large p c).length
abbrev orig (i : Fin p.n) : Fin a.total := (i.castAdd a.free).castAdd _
abbrev center (i : Idx p c) : Fin a.total := i.natAdd a.base
abbrev size (i : Idx p c) := width p c i*a.copies i
abbrev labels := (i : Idx p c) → Fin (a.size i)

def dom : Fin a.total → List Nat :=
  Fin.addCases (motive:=fun _ => List Nat) (fun _ => [0,1]) (fun i => List.range (a.size i))

def block (i : Idx p c) :=
  (List.finRange (width p c i)).map (port a.orig (row p c i) (a.center i) (a.pos i))

def emit : Instance where
  n := a.total
  domain := a.dom
  domain_unique := Fin.addCases (motive:=fun i => (a.dom i).Nodup)
    (fun i => by simp [dom,Fin.addCases_left]) (fun i => by simp [dom,Fin.addCases_right,List.nodup_range])
  tables := (small p c).map (direct a.orig) ++ (List.finRange _).flatMap a.block

theorem arity (cap : 2≤c) : ∀ t∈a.emit.tables,t.scope.length≤c := by
  intro t seen
  rcases List.mem_append.mp seen with h|h
  · obtain ⟨r,s,rfl⟩ := List.mem_map.mp h
    change (direct a.orig r).scope.length≤c
    rw [(direct_shape _ _).1]
    exact of_decide_eq_true (List.mem_filter.mp s).2
  · obtain ⟨i,_,k⟩ := List.mem_flatMap.mp h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp k
    exact cap

theorem normal : HiddenTableLayout.Normalized a.emit := by
  intro t seen
  rcases List.mem_append.mp seen with h|h
  · obtain ⟨r,s,rfl⟩ := List.mem_map.mp h
    obtain ⟨l,_,nd,shape⟩ := direct_shape a.orig r
    have shape2 := fun y h => (shape y h).trans l.symm
    exact ⟨(unique_variables p r (List.mem_filter.mp s).1).map _
      (fun i j ne eq => ne (Fin.ext (congrArg (@Fin.val a.total) eq))),nd,shape2⟩
  · obtain ⟨i,_,k⟩ := List.mem_flatMap.mp h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp k
    obtain ⟨_,_,nd,shape⟩ := port_shape a.orig (row p c i) (a.center i) (a.pos i) j
    refine ⟨?_,nd,shape⟩
    have ne (v : Fin p.n) : a.orig v≠a.center i := by
      intro h
      have hh : v.val=p.n+a.free+i.val := congrArg Fin.val h
      omega
    change [a.orig ((row p c i).get j).index,a.center i].Nodup
    simp [ne]

def write (x : Fin a.base → Bool) (h : a.labels) : Fin a.total → Nat :=
  Fin.addCases (motive:=fun _ => Nat) (fun i => boolCode (x i)) (fun i => (h i).val)

theorem write_left (x : Fin a.base → Bool) (h : a.labels) (i : Fin a.base) :
    a.write x h (i.castAdd _)=boolCode (x i) := by simp [write]

theorem write_right (x : Fin a.base → Bool) (h : a.labels) (i : Idx p c) :
    a.write x h (a.center i)=(h i).val := by simp [write,center]

def values : WitnessEquiv ((Fin a.base → Bool) × a.labels) {z // InDomains a.emit z} where
  encode w := ⟨a.write w.1 w.2,by
    apply Fin.addCases
    · intro i
      change a.write _ _ _∈a.dom _
      rw [write_left]
      simp [dom,boolCode]
    · intro i
      change a.write _ _ (a.center i)∈a.dom (a.center i)
      rw [write_right]
      simp [dom,center]⟩
  decode w := (fun i => w.val (i.castAdd _)==1,fun i => ⟨w.val (a.center i),by
    have h : w.val (a.center i)∈a.dom (a.center i) := w.property _
    simpa [dom,center] using h⟩)
  decode_encode w := by
    apply Prod.ext
    · funext i
      simp only [write_left]
      cases w.1 i <;> rfl
    · funext i
      exact Fin.ext (a.write_right _ _ i)
  encode_decode w := by
    apply Subtype.ext
    funext j
    apply Fin.addCases (motive:=fun j => a.write _ _ j=w.val j) _ _ j
    · intro i
      have h : w.val (i.castAdd _)∈a.dom (i.castAdd _) := w.property _
      simp [dom] at h
      rw [write_left]
      rcases h with h|h <;> simp [h,boolCode]
    · intro i
      exact a.write_right _ _ i

end Plan

end ClauseTables
