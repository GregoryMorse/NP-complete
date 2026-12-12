import PortBaseWord
import PortLabels
import NPFormal.DirectedSplit
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PortNumbering
open PortGraph PortLabels PermutationMatrix

abbrev Width (ws : List Nat) (i : Fin ws.length) : Nat := ws.get i
abbrev Order (ws : List Nat) (m : Nat) := terminal ws m+1
abbrev Vertex (ws : List Nat) (m : Nat) := PortGraph.Vertex (Width ws) m

def number {ws : List Nat} {m : Nat} : Vertex ws m → Nat
  | .spine s => if s.val=0 then 0 else connectorStart ws m+(s.val-1)
  | .row j i => rowStart ws j.val+i.val
  | .clause c => clauseStart ws+c.val

theorem row_number {ws : List Nat} {m : Nat} (j : Fin ws.length) (i : Fin (rowSize (Width ws j))) :
    1≤number (m:=m) (.row j i : Vertex ws m) ∧ number (.row j i : Vertex ws m)<clauseStart ws := by
  exact ⟨by simp only [number,rowStart]; omega,row_before_clauses ws j i.isLt⟩

theorem clause_number (ws : List Nat) {m : Nat} (c : Fin m) :
    clauseStart ws≤number (.clause c : Vertex ws m) ∧
      number (.clause c : Vertex ws m)<connectorStart ws m := by
  have room := c.isLt
  simp only [number,connectorStart]
  omega

theorem spine_number (ws : List Nat) (m : Nat) (s : Fin (ws.length+1)) (h : s.val≠0) :
    connectorStart ws m≤number (.spine s : Vertex ws m) ∧
      number (.spine s : Vertex ws m)≤terminal ws m := by
  have room := s.isLt
  simp only [number,h,ite_false,terminal]
  omega

theorem clause_start_positive (ws : List Nat) : 0<clauseStart ws := by unfold clauseStart; omega

theorem root_zero (ws : List Nat) (m : Nat) : number (.spine 0 : Vertex ws m)=0 := rfl

theorem bounded {ws : List Nat} {m : Nat} (v : Vertex ws m) : number v<Order ws m := by
  have c := clause_start_positive ws
  have low : clauseStart ws≤terminal ws m := by unfold terminal connectorStart; omega
  cases v with
  | row j i =>
    have h := (row_number (m:=m) j i).2
    change number (.row j i : Vertex ws m)<terminal ws m+1
    omega
  | clause c =>
    have before := (clause_number ws c).2
    have fit : connectorStart ws m≤terminal ws m := by simp [terminal]
    change number (.clause c : Vertex ws m)<terminal ws m+1
    omega
  | spine k =>
    by_cases h : k.val=0
    · simp [number,h]
    · exact Nat.lt_succ_of_le (spine_number ws m k h).2

private theorem row_number_injective {ws : List Nat} {m : Nat} (j k : Fin ws.length)
    (a : Fin (rowSize (Width ws j))) (b : Fin (rowSize (Width ws k)))
    (same : rowStart ws j.val+a.val=rowStart ws k.val+b.val) :
    (PortGraph.Vertex.row j a : Vertex ws m)=.row k b := by
  have sameRow : j=k := by
    apply Fin.ext
    rcases Nat.lt_trichotomy j.val k.val with h|h|h
    · have h' := ordered_rows ws h a.isLt
      omega
    · exact h
    · have h' := ordered_rows ws h b.isLt
      omega
  subst k
  exact congrArg (PortGraph.Vertex.row j) (Fin.ext (by omega))

theorem number_injective {ws : List Nat} {m : Nat} {u v : Vertex ws m} (same : number u=number v) : u=v := by
  have cPositive := clause_start_positive ws
  have cBefore : clauseStart ws≤connectorStart ws m := by simp [connectorStart]
  cases u with
  | spine j =>
    cases v with
    | spine k =>
      apply congrArg PortGraph.Vertex.spine
      apply Fin.ext
      by_cases hj : j.val=0 <;> by_cases hk : k.val=0
      · exact hj.trans hk.symm
      · have lower := (spine_number ws m k hk).1
        rw [show number (.spine j : Vertex ws m)=0 by simp [number,hj]] at same
        omega
      · have lower := (spine_number ws m j hj).1
        rw [show number (.spine k : Vertex ws m)=0 by simp [number,hk]] at same
        omega
      · simp only [number,hj,hk,ite_false] at same
        omega
    | row k b =>
      have range := row_number (m:=m) k b
      by_cases hj : j.val=0
      · rw [show number (.spine j : Vertex ws m)=0 by simp [number,hj]] at same
        omega
      · have lower := (spine_number ws m j hj).1
        omega
    | clause k =>
      have range := clause_number ws k
      by_cases hj : j.val=0
      · rw [show number (.spine j : Vertex ws m)=0 by simp [number,hj]] at same
        omega
      · have lower := (spine_number ws m j hj).1
        omega
  | row j a =>
    cases v with
    | spine k =>
      have range := row_number (m:=m) j a
      by_cases hk : k.val=0
      · rw [show number (.spine k : Vertex ws m)=0 by simp [number,hk]] at same
        omega
      · have lower := (spine_number ws m k hk).1
        omega
    | row k b => exact row_number_injective j k a b same
    | clause k =>
      have h := row_number (m:=m) j a
      have g := clause_number ws k
      omega
  | clause j =>
    cases v with
    | spine k =>
      have range := clause_number ws j
      by_cases hk : k.val=0
      · rw [show number (.spine k : Vertex ws m)=0 by simp [number,hk]] at same
        omega
      · have lower := (spine_number ws m k hk).1
        omega
    | row k b =>
      have h := row_number (m:=m) k b
      have g := clause_number ws j
      omega
    | clause k =>
      exact congrArg PortGraph.Vertex.clause (Fin.ext (by simp only [number] at same; omega))

private theorem rowsFrom_length (ws : List Nat) (s : Nat) : (rowsFrom s ws).length=ws.length := by
  induction ws generalizing s with
  | nil => rfl
  | cons a rest ih => simp only [rowsFrom,List.length_cons,ih]

theorem number_covers (ws : List Nat) (m : Nat) (live : ws≠[]) (u : Fin (Order ws m)) :
    ∃ v : Vertex ws m,number v=u.val := by
  let x := u.val
  by_cases root : x=0
  · exact ⟨.spine 0,root.symm⟩
  · by_cases rowRegion : x<clauseStart ws
    · have belongs : x ∈ (rowsFrom 1 ws).flatten := by
        rw [rows_flatten,List.mem_range'_1]
        exact ⟨by omega,rowRegion⟩
      obtain ⟨row,inRows,xInRow⟩ := List.mem_flatten.mp belongs
      obtain ⟨j,fit,seen⟩ := List.mem_iff_getElem.mp inRows
      have fit' : j<ws.length := rowsFrom_length ws 1 ▸ fit
      have named := row_at 1 ws j fit'
      rw [List.getElem?_eq_getElem fit,seen,Option.some.injEq] at named
      rw [named,List.mem_range'] at xInRow
      obtain ⟨i,inside,atLabel⟩ := xInRow
      refine ⟨.row ⟨j,fit'⟩ ⟨i,inside⟩,?_⟩
      simpa only [number,rowStart,Nat.one_mul] using atLabel.symm
    · by_cases clauseRegion : x<connectorStart ws m
      · have fit : x-clauseStart ws<m := by unfold connectorStart at clauseRegion; omega
        exact ⟨.clause ⟨x-clauseStart ws,fit⟩,by simp only [number]; omega⟩
      · have liveRows : 0<ws.length := List.length_pos_iff.mpr live
        have fits : x-connectorStart ws m+1<ws.length+1 := by
          have h : x<terminal ws m+1 := u.isLt
          unfold terminal at h
          omega
        refine ⟨.spine ⟨x-connectorStart ws m+1,fits⟩,?_⟩
        simp only [number,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel]
        omega

def vertexEnumeration (ws : List Nat) (m : Nat) : Enumeration (Vertex ws m) where
  values := baseWord (fun _ => true) ++ (List.finRange m).map PortGraph.Vertex.clause
  nodup := by
    change (baseWord (fun _ : Fin ws.length => true) ++ _).Pairwise (· ≠ ·)
    rw [List.pairwise_append]
    refine ⟨base_nodup _,(List.nodup_finRange _).map _ (fun _ _ h e => h (PortGraph.Vertex.clause.inj e)),?_⟩
    intro a base b listed same
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp listed
    exact (base_contains _ _).mp base c same
  complete v := by
    cases v with
    | row j i => exact List.mem_append_left _ ((base_contains _ _).mpr (fun c h => by cases h))
    | spine s => exact List.mem_append_left _ ((base_contains _ _).mpr (fun c h => by cases h))
    | clause c => exact List.mem_append_right _ (List.mem_map.mpr ⟨c,List.mem_finRange _,rfl⟩)

def decode (ws : List Nat) (m : Nat) (live : ws≠[]) (i : Fin (Order ws m)) :
    {v : Vertex ws m // number v=i.val} :=
  let hit := select (vertexEnumeration ws m) (fun v => number v==i.val) (by
    obtain ⟨v,h⟩ := number_covers ws m live i
    exact ⟨v,beq_iff_eq.mpr h⟩)
  ⟨hit.val,eq_of_beq hit.property⟩

def labelsEquiv (ws : List Nat) (m : Nat) (live : ws≠[]) : WitnessEquiv (Vertex ws m) (Fin (Order ws m)) where
  encode v := ⟨number v,bounded v⟩
  decode i := (decode ws m live i).val
  decode_encode v := number_injective (decode ws m live ⟨number v,bounded v⟩).property
  encode_decode i := Fin.ext (decode ws m live i).property

theorem encode_root (ws : List Nat) (m : Nat) (live : ws≠[]) :
    (labelsEquiv ws m live).encode (.spine 0)=⟨0,by unfold Order; omega⟩ := rfl

def numbered {ws : List Nat} {m : Nat} (live : ws≠[]) (t : Tape (Width ws) m) (mandatory : Bool) :
    Fin (Order ws m) → Fin (Order ws m) → Bool :=
  fun u v => decide (Arc t mandatory ((labelsEquiv ws m live).decode u) ((labelsEquiv ws m live).decode v))

theorem numbered_iff {ws : List Nat} {m : Nat} (live : ws≠[]) (t : Tape (Width ws) m) (mandatory : Bool)
    (u v : Vertex ws m) :
    numbered live t mandatory ((labelsEquiv ws m live).encode u) ((labelsEquiv ws m live).encode v)=true ↔
      Arc t mandatory u v := by
  simp only [numbered,decide_eq_true_eq,(labelsEquiv ws m live).decode_encode]

end NPFormal.PortNumbering
