import PartitionDomains
import NPFormal.CSP.TableLabels
import NPFormal.ExactCover.IndexedExactCover
import NPFormal.CSP.VariableOneHot
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PartitionOneHotDomains
open CliquePartitionWords PartitionDomains FiniteDomainTables OneHotTables GadgetSubstitution

abbrev table (n k : Nat) : FiniteDomainTables.Instance :=
  ⟨n,fun i => List.range (labels k i),fun _ => List.nodup_range,[]⟩

abbrev fields (n k : Nat) := dimension (table n k)
abbrev Bits (n k : Nat) := Fin (fields n k) → Bool
abbrev DomainWord (n k : Nat) := {w : Word n // InDomains (table n k) w}

def lit {n k : Nat} (i : Fin n) (a : Nat) (h : a<labels k i) : Signed (Fin (fields n k)) :=
  TableLabels.literal (table n k) i a (List.mem_range.mpr h)

theorem read {n k : Nat} (w : DomainWord n k) (i : Fin n) (a : Nat) (h : a<labels k i) :
    (lit i a h).eval ((words (table n k)).encode w).val=(a==w.val i) :=
  OneHotTables.read_label (table n k) w i a (List.mem_range.mpr h)

def rows (n k : Nat) : List (List (Signed (Fin (fields n k)))) :=
  List.ofFn (fun i : Fin n => List.ofFn (fun j : Fin (lengths (table n k) i) =>
    ⟨position (table n k) i j,true⟩))

theorem rows_iff {n k : Nat} (w : Bits n k) :
    (rows n k).all (OneHotPrograms.good w)=true ↔ ∀ i : Fin n,
      PermutationMatrix.ExactlyOne (fun j => w (position (table n k) i j)) := by
  have localRule (i : Fin n) :
      OneHotPrograms.good w (List.ofFn (fun j : Fin (lengths (table n k) i) =>
        ⟨position (table n k) i j,true⟩))=true ↔
        PermutationMatrix.ExactlyOne (fun j => w (position (table n k) i j)) := by
    unfold OneHotPrograms.good
    rw [List.map_ofFn,decide_eq_true_eq]
    let b := fun j => w (position (table n k) i j)
    have tape : List.ofFn b=(List.finRange (lengths (table n k) i)).map b := by
      simp [List.finRange,List.map_ofFn,Function.comp_def]
    change (List.ofFn b).count true=1 ↔ PermutationMatrix.ExactlyOne b
    rw [tape,List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
    simpa [Function.comp_def] using IndexedExactCover.exact_column b
  simp only [rows,List.all_eq_true]
  constructor
  · intro h i
    exact (localRule i).mp (h _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  · intro h row hit
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hit
    exact (localRule i).mpr (h i)

/-- Positive labels can be checked using only their immediate predecessors. -/
theorem predecessor {n : Nat} (w : Word n) : Growth w ↔
    ∀ i : Fin n, w i=0 ∨ ∃ j : Fin n,j.val<i.val ∧ w j+1=w i := by
  constructor
  · intro grow i
    by_cases zero : w i=0
    · exact .inl zero
    · obtain ⟨j,prior,eq⟩ := grow i (w i-1) (by omega)
      exact .inr ⟨j,prior,by omega⟩
  · intro localRule
    apply (growth_stepwise w).mpr
    intro i
    rcases localRule i with zero|⟨j,prior,eq⟩
    · exact .inl zero
    · exact .inr ⟨j,prior,by omega⟩

end NPFormal.PartitionOneHotDomains
