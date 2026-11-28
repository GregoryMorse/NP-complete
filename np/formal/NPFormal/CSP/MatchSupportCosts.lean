import NPFormal.CSP.MatchSupportPrograms
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.MatchSupportCosts
open GadgetSubstitution FunctionalBlocks GuardedPrograms

def cap (widthThree : Bool) (d : Nat) : Nat := if widthThree then min 3 d else d

def split (widthThree : Bool) (d : Nat) : Nat := if widthThree then d-3 else 0

theorem cap_mono (widthThree : Bool) {d e : Nat} (le : d≤e) :
    cap widthThree d≤cap widthThree e := by
  cases widthThree
  · exact le
  · exact Nat.le_min.mpr ⟨Nat.min_le_left _ _,Nat.le_trans (Nat.min_le_right _ _) le⟩

theorem prepend_lengths {n m N : Nat} (p : Program n m) (s : Script m N) :
    (rows (prepend p s)).map List.length=
      (Program.rows p).map List.length++(rows s).map List.length := by
  induction s with
  | pure q =>
    change (Program.rows (Program.concat p q)).map List.length=_
    induction q with
    | nil => simp [Program.concat,Program.rows,rows]
    | snoc q cell ih =>
      simp [Program.concat,Program.rows,rows,GuardedPrograms.frame_lengths,ih,List.append_assoc]
  | block source cell ih =>
    simp [prepend,rows,GuardedPrograms.frame_lengths,ih,List.append_assoc]
  | constrain source assertions ih =>
    simp [prepend,rows,List.map_append,ih,List.append_assoc]

theorem prepend_width {n m N : Nat} (p : Program n m) (s : Script m N) :
    ClauseCosts.width (rows (prepend p s))=
      max (ClauseCosts.width (Program.rows p)) (ClauseCosts.width (rows s)) := by
  unfold ClauseCosts.width
  rw [prepend_lengths,List.foldr_append]
  exact ClauseCosts.foldr_max _ _

theorem clause_group_width {n : Nat} (widthThree : Bool) (forms : Formula (Fin n)) :
    ClauseCosts.width (rows (TableScript.compile widthThree (forms.map TableScript.Job.clause)).script)=
      ((forms.map List.length).map (cap widthThree)).foldr Nat.max 0 := by
  match forms with
  | [] => rw [List.map_nil,TableScript.compile]; rfl
  | row::tail =>
    let first := PrefixClauses.emit widthThree row
    let next := tail.map (List.map (Program.liftLiteral (program first.script)))
    have recurse := clause_group_width widthThree next
    have lifted :
        (tail.map TableScript.Job.clause).map (TableScript.lift (program first.script))=
          next.map TableScript.Job.clause := by
      simp [next,TableScript.lift,List.map_map,Function.comp_def]
    rw [List.map_cons,TableScript.compile]
    change ClauseCosts.width (rows (concat first.script
      (TableScript.compile widthThree ((tail.map TableScript.Job.clause).map
        (TableScript.lift (program first.script)))).script))=_
    rw [lifted,concat_width,recurse,PrefixClauses.emit_width]
    simp [cap,next,List.map_map,Function.comp_def]
termination_by forms.length
decreasing_by simp_all [next]

theorem gate_shape {n : Nat} (widthThree : Bool) (mismatch : List (Signed (Fin n))) :
    let d := mismatch.length
    let h := split widthThree (d+1)
    let g := MatchSupportPrograms.gate widthThree mismatch
    LoweredBlocks.extras widthThree (MultiInputOr.raw mismatch)=1+h ∧
      g.rows.length=d+1+3*h ∧ (g.rows.map List.length).sum=3*d+1+6*h ∧
      ClauseCosts.width g.rows=cap widthThree (d+1) := by
  dsimp only
  have size := MultiInputOr.lower_cost widthThree mismatch
  dsimp only at size
  have arithmetic : split widthThree (mismatch.length+1)=
      (if widthThree then mismatch.length-2 else 0) := by
    cases widthThree <;> simp [split,Nat.add_sub_assoc]
  rw [← arithmetic] at size
  have copies := LoweredBlocks.counts widthThree (MultiInputOr.raw mismatch)
  have width :
      ClauseCosts.width (MatchSupportPrograms.gate widthThree mismatch).rows=
        (((mismatch.length+1)::List.replicate mismatch.length 2).map (cap widthThree)).foldr Nat.max 0 := by
    unfold MatchSupportPrograms.gate ClauseCosts.width
    rw [copies.2]
    change ClauseCosts.width (rows (TableScript.compile widthThree
      ((MultiInputOr.rawRows mismatch).map TableScript.Job.clause)).script)=_
    rw [clause_group_width]
    change (((MultiInputOr.rawRows mismatch).map List.length).map _).foldr _ _=_
    rw [MultiInputOr.raw_lengths]
  refine ⟨?_,copies.1.trans size.2.1,(congrArg List.sum copies.2).trans size.2.2,?_⟩
  · change (MultiInputOr.lower widthThree mismatch).dimension-n=_
    omega
  · rw [width,List.map_cons,List.foldr_cons]
    apply Nat.max_eq_left
    match mismatch with
    | [] => simp
    | first::rest =>
      have head : cap widthThree 2≤cap widthThree ((first::rest).length+1) := cap_mono _ (by simp)
      have all (q : Nat) :
          ((List.replicate q 2).map (cap widthThree)).foldr Nat.max 0≤
            cap widthThree ((first::rest).length+1) := by
        induction q with
        | zero => simp
        | succ q ih =>
          simp only [List.replicate_succ,List.map_cons,List.foldr_cons]
          exact Nat.max_le.mpr ⟨head,ih⟩
      exact all _

theorem flags_length {n : Nat} (widthThree : Bool) (mismatches : Formula (Fin n)) :
    (MatchSupportPrograms.collect widthThree mismatches).flags.length=mismatches.length := by
  match mismatches with
  | [] => rw [MatchSupportPrograms.collect]; rfl
  | row::tail =>
    let first := Program.snoc (.nil n) (MatchSupportPrograms.gate widthThree row)
    let next := MatchSupportPrograms.lift first tail
    have known := flags_length widthThree next
    rw [MatchSupportPrograms.collect]
    change (MatchSupportPrograms.collect widthThree next).flags.length+1=tail.length+1
    rw [known]
    simp [next,MatchSupportPrograms.lift]
termination_by mismatches.length
decreasing_by simp_all [next,MatchSupportPrograms.lift]

theorem collect_shape {n : Nat} (widthThree : Bool) (d : Nat)
    (mismatches : Formula (Fin n)) (same : ∀ row∈mismatches,row.length=d) :
    let g := MatchSupportPrograms.collect widthThree mismatches
    let q := mismatches.length
    let s := split widthThree (d+1)
    g.dimension=n+q*(1+s) ∧ (Program.rows g.program).length=q*(d+1+3*s) ∧
      ((Program.rows g.program).map List.length).sum=q*(3*d+1+6*s) ∧
      ClauseCosts.width (Program.rows g.program)=if mismatches.isEmpty then 0 else cap widthThree (d+1) := by
  match mismatches with
  | [] => rw [MatchSupportPrograms.collect]; simp [Program.rows,ClauseCosts.width]
  | row::tail =>
    let first := Program.snoc (.nil n) (MatchSupportPrograms.gate widthThree row)
    let next := MatchSupportPrograms.lift first tail
    let g := MatchSupportPrograms.collect widthThree next
    have valid (z : List (Signed (Fin (n+LoweredBlocks.extras widthThree (MultiInputOr.raw row)))))
        (inside : z∈next) : z.length=d := by
      obtain ⟨src,hit,rfl⟩ := List.mem_map.mp inside
      simpa using same src (List.mem_cons_of_mem _ hit)
    have sizes := collect_shape widthThree d next valid
    let s := split widthThree (d+1)
    have top := gate_shape widthThree row
    dsimp only at top
    rw [same row List.mem_cons_self] at top
    have base : (Program.rows first)= (MatchSupportPrograms.gate widthThree row).rows := by rfl
    have length : next.length=tail.length := by simp [next,MatchSupportPrograms.lift]
    rw [MatchSupportPrograms.collect]
    dsimp only at sizes
    change g.dimension=_ ∧ _ ∧ _ ∧ _
    have widths : ClauseCosts.width (Program.rows (Program.concat first g.program))=
        max (ClauseCosts.width (Program.rows first)) (ClauseCosts.width (Program.rows g.program)) :=
      prepend_width first (.pure g.program)
    have costs := prepend_parameters first (.pure g.program)
    refine ⟨?_,?_,?_,?_⟩
    · rw [sizes.1,length,top.1]
      simp [Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    · have metric : (Program.rows (Program.concat first g.program)).length=
          (Program.rows first).length+(Program.rows g.program).length :=
        costs.1.trans (congrArg (fun c => c+(Program.rows g.program).length) (Program.parameters first).1.symm)
      rw [metric,base,top.2.1,sizes.2.1,length]
      simp [Nat.add_mul,Nat.add_comm]
    · have metric : ((Program.rows (Program.concat first g.program)).map List.length).sum=
          ((Program.rows first).map List.length).sum+((Program.rows g.program).map List.length).sum :=
        costs.2.trans (congrArg (fun c => c+((Program.rows g.program).map List.length).sum)
          (Program.parameters first).2.symm)
      rw [metric,base,top.2.2.1,sizes.2.2.1,length]
      simp [Nat.add_mul,Nat.add_comm]
    · rw [widths,base,top.2.2.2,sizes.2.2.2]
      cases next <;> simp
termination_by mismatches.length
decreasing_by simp_all [next,MatchSupportPrograms.lift]

theorem parameters {n : Nat} (widthThree : Bool) (d : Nat) (mismatches : Formula (Fin n))
    (same : ∀ row∈mismatches,row.length=d) :
    let out := MatchSupportPrograms.emit widthThree mismatches
    let q := mismatches.length
    let s := split widthThree (d+1)
    let t := split widthThree q
    out.dimension=n+q*(1+s)+t ∧ (rows out.script).length=q*(d+1+3*s)+1+3*t ∧
      ((rows out.script).map List.length).sum=q*(3*d+1+6*s)+q+6*t ∧
      ClauseCosts.width (rows out.script)=if mismatches.isEmpty then 0 else cap widthThree (max (d+1) q) := by
  let g := MatchSupportPrograms.collect widthThree mismatches
  let tail := PrefixClauses.emit widthThree g.flags
  have total := collect_shape widthThree d mismatches same
  have last := PrefixClauses.emit_parameters widthThree g.flags
  have measured := PrefixClauses.emit_width widthThree g.flags
  change ClauseCosts.width (rows tail.script)=cap widthThree g.flags.length at measured
  have length : g.flags.length=mismatches.length := flags_length widthThree mismatches
  have more : PrefixClauses.extras widthThree g.flags=split widthThree mismatches.length := by
    simp [PrefixClauses.extras,split,length]
  have counts := prepend_parameters g.program tail.script
  change tail.dimension=_ ∧ (rows (prepend g.program tail.script)).length=_ ∧
    ((rows (prepend g.program tail.script)).map List.length).sum=_ ∧
    ClauseCosts.width (rows (prepend g.program tail.script))=_
  rcases total with ⟨base,clauseCount,occurrenceCount,maxWidth⟩
  refine ⟨?_,?_,?_,?_⟩
  · rw [last.1,more,base]
  · rw [counts.1,← (Program.parameters g.program).1,clauseCount,last.2.1,more]
    omega
  · rw [counts.2,← (Program.parameters g.program).2,occurrenceCount,last.2.2,more,length]
    omega
  · rw [prepend_width,maxWidth,measured,length]
    by_cases empty : mismatches.isEmpty=true
    · simp [List.isEmpty_iff.mp empty,cap]
    · simp only [empty,ite_false]
      by_cases moreRows : d+1≤mismatches.length
      · exact (Nat.max_eq_right (cap_mono _ moreRows)).trans
          (congrArg (cap widthThree) (Nat.max_eq_right moreRows)).symm
      · have major : mismatches.length≤d+1 := by omega
        exact (Nat.max_eq_left (cap_mono _ major)).trans
          (congrArg (cap widthThree) (Nat.max_eq_left major)).symm

end NPFormal.MatchSupportCosts
