import NPFormal.Witness
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.BooleanCircuitModel

inductive Gate where
  | constant (value : Bool)
  | neg (arg : Nat)
  | conj (args : List Nat)
  | disj (args : List Nat)
  | parity (a b : Nat)
  deriving DecidableEq

def Gate.arguments : Gate → List Nat
  | .constant _ => []
  | .neg a => [a]
  | .conj xs | .disj xs => xs
  | .parity a b => [a,b]

def Gate.value (read : Nat → Bool) : Gate → Bool
  | .constant b => b
  | .neg a => !(read a)
  | .conj xs => xs.all read
  | .disj xs => xs.any read
  | .parity a b => read a != read b

theorem Gate.value_congr (g : Gate) (f h : Nat → Bool)
    (same : ∀ i ∈ g.arguments,f i = h i) : g.value f = g.value h := by
  cases g with
  | constant b => rfl
  | neg a => simp [Gate.value,same a (by simp [Gate.arguments])]
  | conj xs =>
    apply Bool.eq_iff_iff.mpr
    simp only [Gate.value,List.all_eq_true]
    exact ⟨fun h₀ i found => (same i found).symm.trans (h₀ i found),
      fun h₀ i found => (same i found).trans (h₀ i found)⟩
  | disj xs =>
    apply Bool.eq_iff_iff.mpr
    simp only [Gate.value,List.any_eq_true]
    exact ⟨fun ⟨i,found,h₀⟩ => ⟨i,found,(same i found).symm.trans h₀⟩,
      fun ⟨i,found,h₀⟩ => ⟨i,found,(same i found).trans h₀⟩⟩
  | parity a b => simp [Gate.value,same a (by simp [Gate.arguments]),same b (by simp [Gate.arguments])]

def read (nodes : List Bool) (i : Nat) : Bool := nodes[i]?.getD false

theorem read_before (first rest : List Bool) (i : Nat) (inside : i<first.length) :
    read (first++rest) i = read first i := by
  simp [read,List.getElem?_append_left,inside]

def Gate.scoped (g : Gate) (n : Nat) : Bool := g.arguments.all (fun i => decide (i < n))

theorem scoped_iff (g : Gate) (n : Nat) : g.scoped n = true ↔ ∀ i ∈ g.arguments,i<n := by
  simp [Gate.scoped,List.all_eq_true]

def wellFormed (n : Nat) : List Gate → Bool
  | [] => true
  | g::gs => g.scoped n && wellFormed (n+1) gs

def execute (values : List Bool) : List Gate → List Bool
  | [] => values
  | g::gs => execute (values ++ [g.value (read values)]) gs

theorem execute_length (values : List Bool) (gs : List Gate) :
    (execute values gs).length = values.length+gs.length := by
  induction gs generalizing values with
  | nil => simp [execute]
  | cons g gs ih => simp only [execute,ih,List.length_append,List.length_cons,List.length_nil]; omega

theorem execute_append (values : List Bool) (a b : List Gate) :
    execute values (a++b) = execute (execute values a) b := by
  induction a generalizing values with
  | nil => rfl
  | cons g gs ih => exact ih _

theorem well_formed_append (n : Nat) (a b : List Gate) :
    wellFormed n (a++b) = (wellFormed n a && wellFormed (n+a.length) b) := by
  induction a generalizing n with
  | nil => simp [wellFormed]
  | cons g gs ih =>
    simp only [List.cons_append,wellFormed,List.length_cons,ih,Bool.and_assoc]
    rw [show n+1+gs.length=n+(gs.length+1) by omega]

theorem bank_scoped (n m : Nat) (gs : List Gate) (wider : n≤m)
    (inside : ∀ g∈gs,g.scoped n=true) : wellFormed m gs=true := by
  induction gs generalizing m with
  | nil => rfl
  | cons g gs ih =>
    have bounds := (scoped_iff g n).mp (inside g (List.mem_cons_self))
    have head : g.scoped m=true := (scoped_iff g m).mpr (fun i h => Nat.lt_of_lt_of_le (bounds i h) wider)
    simp only [wellFormed,head,Bool.true_and]
    exact ih (m+1) (by omega) (fun g h => inside g (List.mem_cons_of_mem _ h))

theorem bank_values (values : List Bool) (gs : List Gate)
    (inside : ∀ g∈gs,g.scoped values.length=true) :
    execute values gs=values++gs.map (Gate.value (read values)) := by
  have aux (gs : List Gate) (prior : List Bool) (ok : ∀ g∈gs,g.scoped values.length=true) :
      execute (values++prior) gs=(values++prior)++gs.map (Gate.value (read values)) := by
    induction gs generalizing prior with
    | nil => simp [execute]
    | cons g gs ih =>
      have bounds := (scoped_iff g values.length).mp (ok g List.mem_cons_self)
      have equal := g.value_congr (read (values++prior)) (read values)
        (fun i h => read_before values prior i (bounds i h))
      simp only [execute,List.map_cons,equal]
      rw [List.append_assoc,ih (prior++[g.value (read values)]) (fun h hh => ok h (List.mem_cons_of_mem _ hh))]
      simp only [List.append_assoc,List.singleton_append]
  simpa only [List.append_nil] using aux gs [] inside

theorem bank_read (values : List Bool) (gs : List Gate)
    (inside : ∀ g∈gs,g.scoped values.length=true) (i : Fin gs.length) :
    read (execute values gs) (values.length+i.val) = (gs.get i).value (read values) := by
  rw [bank_values values gs inside,read,List.getElem?_append_right (by omega)]
  simp [List.getElem?_map,List.getElem?_eq_getElem i.isLt]

theorem execute_retains (values : List Bool) (gs : List Gate) (i : Nat) (inside : i<values.length) :
    read (execute values gs) i = read values i := by
  induction gs generalizing values with
  | nil => rfl
  | cons g gs ih =>
    rw [execute,ih _ (by simp; omega),read_before _ _ _ inside]

inductive Output where
  | constant (b : Bool)
  | node (i : Nat)
  deriving DecidableEq

def Output.scoped (out : Output) (n : Nat) : Bool :=
  match out with
  | .constant _ => true
  | .node i => decide (i<n)

def Output.value (out : Output) (nodes : List Bool) : Bool :=
  match out with
  | .constant b => b
  | .node i => read nodes i

structure Circuit where
  inputs : Nat
  gates : List Gate
  output : Output
  ordered : wellFormed inputs gates = true
  output_safe : output.scoped (inputs+gates.length) = true

def assignment {n : Nat} (w : Fin n → Bool) : List Bool := List.ofFn w

theorem read_assignment {n : Nat} (w : Fin n → Bool) (i : Fin n) : read (assignment w) i.val = w i := by
  have h : i.val < (List.ofFn w).length := by simp
  rw [read,assignment,List.getElem?_eq_getElem h]
  simp

def accepts (p : Circuit) (w : Fin p.inputs → Bool) : Bool :=
  p.output.value (execute (assignment w) p.gates)

def problem : Problem := ⟨Circuit,fun p => Fin p.inputs → Bool,fun p w => accepts p w = true⟩

def wires (gs : List Gate) : Nat := (gs.map fun g => g.arguments.length).sum

def fanIn (gs : List Gate) : Nat := (gs.map fun g => g.arguments.length).foldr max 0

end NPFormal.BooleanCircuitModel
