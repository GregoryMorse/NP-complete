import GuardedUniqueness
import SelectorWalk
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PortSplice
open PortTraversal HamiltonianMatrix PermutationMatrix

def insert {V : Type} (via : V → Option V) : List V → List V
  | [] => []
  | v::rest => v :: ((via v).toList ++ insert via rest)

theorem mem_insert {V : Type} (via : V → Option V) (path : List V) (a : V) :
    a ∈ insert via path ↔ a ∈ path ∨ ∃ b ∈ path,via b=some a := by
  induction path with
  | nil => simp [insert]
  | cons h t ih =>
    simp only [insert,List.mem_cons,List.mem_append,ih,Option.mem_toList]
    constructor
    · rintro (rfl|added|old|⟨b,hb,hit⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨h,Or.inl rfl,added⟩
      · exact Or.inl (Or.inr old)
      · exact Or.inr ⟨b,Or.inr hb,hit⟩
    · rintro ((rfl|old)|⟨b,rfl|hb,hit⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl old))
      · exact Or.inr (Or.inl hit)
      · exact Or.inr (Or.inr (Or.inr ⟨b,hb,hit⟩))

theorem nodup_insert {V : Type} (via : V → Option V) (path : List V) (base : path.Nodup)
    (separate : ∀ a ∈ path,∀ b,via a=some b → b ∉ path)
    (unique : ∀ a ∈ path,∀ b ∈ path,∀ c,via a=some c → via b=some c → a=b) :
    (insert via path).Nodup := by
  induction path with
  | nil => exact List.nodup_nil
  | cons h t ih =>
    have old := List.nodup_cons.mp base
    have member (v : V) (hv : v ∈ t) : v ∈ h::t := List.mem_cons_of_mem _ hv
    have tail := ih old.2
      (fun a ha b hb hc => separate a (member _ ha) b hb (member _ hc))
      (fun a ha b hb c pa pb => unique a (member _ ha) b (member _ hb) c pa pb)
    have headOutside : h ∉ insert via t := by
      intro came
      rcases (mem_insert via t h).mp came with original|⟨a,ha,seen⟩
      · exact old.1 original
      · exact separate a (member _ ha) h seen (List.mem_cons_self ..)
    cases added : via h with
    | none => simpa [insert,added] using List.nodup_cons.mpr ⟨headOutside,tail⟩
    | some a =>
      have aOutside : a ∉ insert via t := by
        intro came
        rcases (mem_insert via t a).mp came with original|⟨b,hb,seen⟩
        · exact separate h (List.mem_cons_self ..) a added (member _ original)
        · exact old.1 (unique b (member _ hb) h (List.mem_cons_self ..) a seen added ▸ hb)
      have headDifferent : h≠a := by
        intro same
        exact separate h (List.mem_cons_self ..) a added (same ▸ List.mem_cons_self ..)
      simpa only [insert,added,Option.toList_some,List.cons_append,List.nil_append,List.nodup_cons,
        List.mem_cons,not_or] using And.intro (And.intro headDifferent headOutside) (And.intro aOutside tail)

abbrev Chain {V : Type} (arc : V → V → Prop) (close a : V) (path : List V) : Prop :=
  SelectorWalk.WalkBetween arc a path close

def link {V : Type} (arc : V → V → Prop) (via : V → Option V) (a b : V) : Prop :=
  match via a with
  | none => arc a b
  | some d => arc a d ∧ arc d b

theorem insert_chain {V : Type} (arc : V → V → Prop) (via : V → Option V) (close a : V)
    (rest : List V) (edges : Chain (link arc via) close a rest) :
    Chain arc close a ((via a).toList ++ insert via rest) := by
  induction rest generalizing a with
  | nil =>
    cases extra : via a <;> simpa [SelectorWalk.WalkBetween,link,insert,extra] using edges
  | cons b rest ih =>
    have tail := ih b edges.2
    have step := edges.1
    cases extra : via a <;> simp only [link,extra] at step
    · exact ⟨step,tail⟩
    · exact ⟨step.1,step.2,tail⟩

theorem insert_order {V : Type} (arc : V → V → Prop) (via : V → Option V) (root : V) (rest : List V)
    (base : (root::rest).Nodup)
    (edges : Chain (link arc via) root root rest)
    (separate : ∀ a ∈ root::rest,∀ b,via a=some b → b ∉ root::rest)
    (unique : ∀ a ∈ root::rest,∀ b ∈ root::rest,∀ c,via a=some c → via b=some c → a=b)
    (complete : ∀ x,x ∈ root::rest ∨ ∃ v ∈ root::rest,via v=some x) :
    let path := (via root).toList ++ insert via rest
    (root::path).Nodup ∧ (∀ x,x ∈ root::path) ∧ Chain arc root root path := by
  exact ⟨nodup_insert via _ base separate unique,
    fun x => (mem_insert via _ x).mpr (complete x),insert_chain arc via root root rest edges⟩

theorem order_length {n : Nat} (path : List (Fin n)) (unique : path.Nodup)
    (complete : ∀ v,v ∈ path) : path.length=n := by
  have small := unique.length_le_of_subset (l₂:=List.finRange n) (fun v _ => List.mem_finRange v)
  have big := (List.nodup_finRange n).length_le_of_subset (l₂:=path) (fun v _ => complete v)
  rw [List.length_finRange] at small big
  exact Nat.le_antisymm small big

/-- Convert a certified skeleton and its chosen detours to an ordinary rooted
permutation. The same constructor supports mandatory and optional detours. -/
def compile {n : Nat} (large : 2≤n) (adjacent : Fin n → Fin n → Bool)
    (via : Fin n → Option (Fin n)) (rest : List (Fin n))
    (base : (zero n large :: rest).Nodup)
    (edges : Chain (link (fun u v => adjacent u v=true) via) (zero n large) (zero n large) rest)
    (separate : ∀ a ∈ zero n large :: rest,∀ b,via a=some b → b ∉ zero n large :: rest)
    (unique : ∀ a ∈ zero n large :: rest,∀ b ∈ zero n large :: rest,∀ c,via a=some c → via b=some c → a=b)
    (complete : ∀ x,x ∈ zero n large :: rest ∨ ∃ v ∈ zero n large :: rest,via v=some x) :
    {p : Permutation n // Rooted large p.val ∧ Traversal adjacent p.val} := by
  let root := zero n large
  let inside := (via root).toList ++ insert via rest
  have output := insert_order (fun u v => adjacent u v=true) via root rest base edges separate unique complete
  have size := order_length (root::inside) output.1 output.2.1
  exact ⟨SelectorWalk.permutationOfWord (root::inside) size output.1 output.2.1,rfl,
    SelectorWalk.permutationOfWord_traversal adjacent root inside size output.1 output.2.1 output.2.2⟩

end NPFormal.PortSplice
