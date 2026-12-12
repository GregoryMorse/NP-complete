import SatDomination
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SatDomination
open FiniteRegions

def blockEdges : List (Fin 4 × Fin 4) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3)]

theorem block_edges : ∀ a b : Fin 4, (a,b) ∈ blockEdges ↔ a.val<b.val ∧ block a b=true := by
  decide

local instance {n : Nat} : BEq (Literal n) := ⟨fun a b => decide (a=b)⟩
local instance {n : Nat} : LawfulBEq (Literal n) where
  eq_of_beq := of_decide_eq_true
  rfl := decide_eq_true rfl

def literals (p : CNF) (j : Fin p.clauses.length) := (p.clauses.get j).eraseDups

def embedPair (p : CNF) (i : Fin p.n) (d : Fin 4 × Fin 4) : Vertex p × Vertex p :=
  (.inl (i,d.1),.inl (i,d.2))

def wire (p : CNF) (j : Fin p.clauses.length) (l : Literal p.n) : Vertex p × Vertex p :=
  (.inl (l.index,slot l.positive),.inr j)

def localEdges (p : CNF) := (List.finRange p.n).flatMap (fun i => blockEdges.map (embedPair p i))
def clauseEdges (p : CNF) := (List.finRange p.clauses.length).flatMap (fun j => (literals p j).map (wire p j))
def edges (p : CNF) := localEdges p ++ clauseEdges p

private theorem dedup {A : Type} [BEq A] [LawfulBEq A] (row : List A) : row.eraseDups.Nodup := by
  match row with
  | [] => simp
  | a::rest =>
    rw [List.eraseDups_cons,List.nodup_cons]
    refine ⟨?_,dedup (rest.filter fun b => !(b==a))⟩
    intro present
    simpa using (List.mem_filter.mp (List.mem_eraseDups.mp present)).2
termination_by row.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem canonical_pairs_unique (n : Nat) : (PermutationMatrix.pairs n).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    exact ((List.nodup_finRange n).filter _).map _ (fun b c ne eq => ne (congrArg Prod.snd eq))
  · apply (List.nodup_finRange n).imp
    intro a b different x inA y inB equal
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp inA
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp inB
    exact different (congrArg Prod.fst equal)

theorem slot_injective (a b : Bool) (same : slot a=slot b) : a=b := by
  cases a <;> cases b <;> simp [slot] at *

theorem edge_nodup (p : CNF) : (edges p).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨?_,?_,?_⟩
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro i _
      exact (by decide : blockEdges.Nodup).map _ (fun a b different eq => by
        have first := (Prod.mk.inj (Sum.inl.inj (congrArg Prod.fst eq))).2
        have second := (Prod.mk.inj (Sum.inl.inj (congrArg Prod.snd eq))).2
        exact different (Prod.ext first second))
    · apply (List.nodup_finRange p.n).imp
      intro i j different a left b right equal
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp left
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp right
      exact different (congrArg Prod.fst (Sum.inl.inj (congrArg Prod.fst equal)))
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro j _
      apply (dedup _).map
      intro a b different eq
      have same := Prod.mk.inj (Sum.inl.inj (congrArg Prod.fst eq))
      change a.index=b.index ∧ slot a.positive=slot b.positive at same
      cases a; cases b
      exact different (by cases same.1; cases slot_injective _ _ same.2; rfl)
    · apply (List.nodup_finRange p.clauses.length).imp
      intro i j different a left b right equal
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp left
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp right
      exact different (Sum.inr.inj (congrArg Prod.snd equal))
  · intro a left b right equal
    obtain ⟨i,_,l⟩ := List.mem_flatMap.mp left
    obtain ⟨j,_,r⟩ := List.mem_flatMap.mp right
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp l
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp r
    have impossible : (Sum.inl (i,s.2) : Vertex p) = .inr j :=
      congrArg (fun q : Vertex p × Vertex p => q.2) equal
    exact Sum.inl_ne_inr impossible

theorem local_member (p : CNF) (i j : Fin p.n) (a b : Fin 4) :
    ((.inl (i,a),.inl (j,b)) : Vertex p × Vertex p) ∈ localEdges p ↔
      i=j ∧ (a,b) ∈ blockEdges := by
  simp only [localEdges,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map,embedPair,
    Prod.mk.injEq,Sum.inl.injEq]
  constructor
  · rintro ⟨k,d,seen,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
    exact ⟨rfl,seen⟩
  · rintro ⟨rfl,seen⟩
    exact ⟨i,(a,b),seen,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

theorem wire_member (p : CNF) (i : Fin p.n) (d : Fin 4) (j : Fin p.clauses.length) :
    ((.inl (i,d),.inr j) : Vertex p × Vertex p) ∈ clauseEdges p ↔ attach p (i,d) j=true := by
  simp only [clauseEdges,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map,wire,
    Prod.mk.injEq,Sum.inl.injEq,Sum.inr.injEq,literals,List.mem_eraseDups,
    attach,List.any_eq_true,Bool.and_eq_true_iff,beq_iff_eq]
  constructor
  · rintro ⟨_,l,mem,h,rfl⟩
    exact ⟨l,mem,h⟩
  · intro h
    obtain ⟨l,mem,same⟩ := h
    exact ⟨j,l,mem,same,rfl⟩

theorem variable_label (p : CNF) (i : Fin p.n) (a : Fin 4) :
    ((codec p).encode (.inl (i,a))).val=i.val*4+a.val := rfl

theorem clause_label (p : CNF) (j : Fin p.clauses.length) :
    ((codec p).encode (.inr j)).val=p.n*4+j.val := rfl

theorem emitted_edge (p : CNF) (u v : Vertex p) :
    (u,v) ∈ edges p ↔
      ((codec p).encode u).val < ((codec p).encode v).val ∧ adjacent p u v=true := by
  rcases u with ⟨i,a⟩ | j <;> rcases v with ⟨k,b⟩ | l
  · have no : ((.inl (i,a),.inl (k,b)) : Vertex p × Vertex p) ∉ clauseEdges p := by
      simp [clauseEdges,wire]
    rw [edges,List.mem_append,or_iff_left no,local_member,block_edges]
    simp only [adjacent,Bool.and_eq_true_iff,beq_iff_eq,variable_label]
    constructor
    · rintro ⟨rfl,less,edge⟩
      exact ⟨by omega,rfl,edge⟩
    · rintro ⟨less,rfl,edge⟩
      exact ⟨rfl,by omega,edge⟩
  · have no : ((.inl (i,a),.inr l) : Vertex p × Vertex p) ∉ localEdges p := by
      simp [localEdges,embedPair]
    rw [edges,List.mem_append,or_iff_right no,wire_member]
    simp only [variable_label,clause_label,adjacent]
    have order : i.val*4+a.val<p.n*4+l.val := by omega
    simp [order]
  · simp only [edges,List.mem_append,localEdges,clauseEdges,List.mem_flatMap,List.mem_map,
      embedPair,wire,Prod.mk.injEq,Sum.inl_ne_inr,false_and,exists_false,or_false,
      variable_label,clause_label]
    have order : ¬p.n*4+j.val<k.val*4+b.val := by omega
    simp [order]
  · simp [edges,localEdges,clauseEdges,embedPair,wire,adjacent]

theorem edge_count (p : CNF) :
    (FiniteGraphCounts.edges (output p).graph.adjacent).length =
      5*p.n + ((List.finRange p.clauses.length).map (fun j => (literals p j).length)).sum := by
  let e := (codec p).product (codec p)
  let coded := (edges p).map e.encode
  have nodup : coded.Nodup := (edge_nodup p).map _ (fun x y ne eq => by
    exact ne (((e.decode_encode x).symm.trans (congrArg e.decode eq)).trans (e.decode_encode y)))
  have same : ∀ uv, uv ∈ coded ↔ uv ∈ FiniteGraphCounts.edges (output p).graph.adjacent := by
    intro uv
    rw [← e.encode_decode uv]
    generalize e.decode uv = ab
    obtain ⟨a,b⟩ := ab
    have image : e.encode (a,b) ∈ coded ↔ (a,b) ∈ edges p := by
      constructor
      · intro mem
        obtain ⟨x,seen,eq⟩ := List.mem_map.mp mem
        have back := ((e.decode_encode x).symm.trans (congrArg e.decode eq)).trans (e.decode_encode (a,b))
        rwa [← back]
      · intro mem
        exact List.mem_map_of_mem mem
    rw [image,emitted_edge]
    change _ ↔ (((codec p).encode a),((codec p).encode b)) ∈
      FiniteGraphCounts.edges (output p).graph.adjacent
    simp only [FiniteGraphCounts.edges,List.mem_filter,PermutationMatrix.mem_pairs]
    change _ ↔ _ ∧ adjacent p ((codec p).decode ((codec p).encode a))
      ((codec p).decode ((codec p).encode b)) = true
    rw [(codec p).decode_encode,(codec p).decode_encode]
  have graphNodup : (FiniteGraphCounts.edges (output p).graph.adjacent).Nodup :=
    (canonical_pairs_unique _).filter _
  have eq := ((List.perm_ext_iff_of_nodup nodup graphNodup).mpr same).length_eq
  rw [← eq]
  simp [coded,edges,localEdges,clauseEdges,blockEdges,List.length_flatMap,List.map_const',List.sum_replicate_nat,Nat.mul_comm]

end NPFormal.SatDomination
