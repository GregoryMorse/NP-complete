import FreePair
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PairedCover.Small
open ClauseFrontier Blocks MaxSatBridge
variable {n : Nat}

/-- Lexicographic order, with coordinate zero changing slowest. -/
def assignments : (k : Nat) → List (Fin k → Bool)
  | 0 => [fun _ => false]
  | k+1 => (assignments k).map (fun a => Fin.cases false a) ++
           (assignments k).map (fun a => Fin.cases true a)

theorem enumerated (a : Fin n → Bool) : a∈assignments n := by
  induction n with
  | zero =>
    exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ k ih =>
    let b := fun i : Fin k => a i.succ
    have eq : Fin.cases (a 0) b=a := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [b]
    rw [assignments,List.mem_append]
    cases h : a 0
    · exact Or.inl (List.mem_map.mpr ⟨b,ih b,by rw [h] at eq; exact eq⟩)
    · exact Or.inr (List.mem_map.mpr ⟨b,ih b,by rw [h] at eq; exact eq⟩)

theorem count (n : Nat) : (assignments n).length=2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [assignments,ih,Nat.pow_succ,Nat.mul_two]

def eval (t : Tape n) (a : Fin n → Bool) := t.all (hit a)
def table (t : Tape n) := (assignments n).map (eval t)

theorem truth (t : Tape n) (a : Fin n → Bool) :
    eval t a=true ↔ (⟨n,t⟩ : CNF).Satisfied a :=
  List.all_eq_true.trans (all_hits ⟨n,t⟩ a).symm

def guarded (t : Tape n) :=
  (List.finRange n).all (fun i => t.any (fun r => below r (pair i)))

/-- It is enough to check encoded assignments when each pair is
enforced by a subtest. Every successful selection must then be encoded. -/
theorem faithful (t : Tape n) (guard : guarded t=true) (w : Word n) :
    accepts t w ↔ ∃ a,eval t a=true ∧ encode a=w := by
  constructor
  · intro ok
    let empty : CNF := ⟨n,[]⟩
    have none : rows empty=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro r hr
      obtain ⟨_,h,_⟩ := (LocalTupleClauses.normalized_member empty r).mp ((reduce_spec _).1 hr)
      cases h
    have h : accepts (raw empty) w := by
      refine ⟨ok.1,?_⟩
      intro s hs
      unfold raw at hs
      rw [none,List.nil_append] at hs
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
      obtain ⟨r,hr,sub⟩ := List.any_eq_true.mp (List.all_eq_true.mp guard i (List.mem_finRange _))
      obtain ⟨l,hl,on⟩ := ok.2 r hr
      exact ⟨l,(below_iff _ _).mp sub hl,on⟩
    have back : encode (decode w)=w := rigid empty w h
    exact ⟨decode w,List.all_eq_true.mpr ((on_word _ _).mp (by rw [back]; exact ok)),back⟩
  · rintro ⟨a,h,rfl⟩
    exact (on_word _ _).mpr (List.all_eq_true.mp h)

theorem realizes (p : CNF) (t : Tape p.n) (guard : guarded t=true)
    (same : table t=table p.clauses) (w : Word p.n) :
    accepts (supports p) w ↔ accepts t w := by
  rw [faithful _ guard,selected_iff]
  apply exists_congr
  intro a
  have eq := List.map_inj_left.mp same a (enumerated _)
  rw [eq]
  exact and_congr_left (fun _ => (all_hits p a).trans List.all_eq_true.symm)

structure Valid (t : Tape n) (bits : List Bool) : Prop where
  guards : guarded t=true
  truthTable : table t=bits
  simple : ∀ r∈t,r.Nodup
  optimum : Optimal t

def word (n k : Nat) : Word n := fun i => k.testBit i.val
def hits (w : Word n) (r : Row n) := r.any (read w)
def ok (t : Tape n) (w : Word n) := decide (chosen w≤n) && t.all (hits w)

theorem ok_iff (t : Tape n) (w : Word n) : ok t w=true ↔ accepts t w := by
  simp only [ok,hits,accepts,meets,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true,List.any_eq_true]

/-- A repair may drop any slots. Only the designated member can be added. -/
def fixes (t : Tape n) (w : Word n) (l : Literal n) (v : Word n) :=
  ok t v && (List.finRange (n+n)).all (fun i => !(v i) || w i || (i == label l))

def certifies (t : Tape n) (r : Row n) (cert : Nat × List Nat) :=
  let w := word n cert.1
  !(hits w r) && decide (chosen w ≤ n) &&
  t.all (fun s => hits w s || decide (s=r)) &&
  r.all (fun l => cert.2.any (fun k => fixes t w l (word n k)))

theorem failure {t : Tape n} {r : Row n} {cert : Nat × List Nat}
    (pass : certifies t r cert=true) : Failure t r (word n cert.1) := by
  simp only [certifies,Bool.and_eq_true_iff,Bool.not_eq_true',decide_eq_true_eq,
    List.all_eq_true,Bool.or_eq_true,List.any_eq_true] at pass
  obtain ⟨⟨⟨miss,budget⟩,others⟩,repairs⟩ := pass
  refine ⟨budget,?_,fun s hs ne => List.any_eq_true.mp ((others s hs).resolve_right ne),?_⟩
  · intro yes
    exact Bool.eq_false_iff.mp miss (List.any_eq_true.mpr yes)
  intro l hl
  obtain ⟨k,_,h⟩ := repairs l hl
  obtain ⟨valid,sub⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨_,(ok_iff _ _).mp valid,?_⟩
  intro a on
  have pick := List.all_eq_true.mp sub (label a) (List.mem_finRange _)
  unfold read at on ⊢
  simp only [on,Bool.not_true,Bool.false_or,Bool.or_eq_true,beq_iff_eq] at pick
  exact pick.imp_right (label_inj a l)

def distinct (a b : Row n) : Prop := below a b=false ∧ below b a=false
instance : DecidableRel (@distinct n) := fun a b => by unfold distinct; infer_instance

theorem repaired (t : Tape n) (bits : List Bool) (cs : List (Nat × List Nat))
    (guard : guarded t=true) (tab : table t=bits)
    (clean : ∀ r∈t,r.Nodup) (antichain : t.Pairwise distinct)
    (check : t.all (fun r => cs.any (certifies t r))=true) : Valid t bits := by
  refine ⟨guard,tab,clean,?_⟩
  have apartRows : t.Pairwise apart := by
    refine antichain.imp ?_
    intro r s h
    exact ⟨fun f => Bool.eq_false_iff.mp h.1 ((below_iff r s).mpr f),
           fun f => Bool.eq_false_iff.mp h.2 ((below_iff s r).mpr f)⟩
  have fs : ∀ r∈t,∃ w,Failure t r w := by
    intro r hr
    obtain ⟨_,_,pass⟩ := List.any_eq_true.mp (List.all_eq_true.mp check _ hr)
    exact ⟨_,failure pass⟩
  intro ys same
  have h := repair_minimum t ys clean apartRows fs (fun w => (same w).symm)
  exact ⟨h.count,h.mass,h.widest⟩

def isolatedAt (t : Tape n) (a : Fin n → Bool) :=
  eval t a && (List.finRange n).all (fun i => !(eval t (ClauseFrontier.flip a i))) &&
    (List.finRange n).all (fun i =>
      (assignments n).any (fun b => eval t b && b i) &&
      (assignments n).any (fun b => eval t b && !(b i)))

theorem isolated (t : Tape n) (bits : List Bool) (a : Fin n → Bool)
    (guard : guarded t=true) (tab : table t=bits) (clean : ∀ r∈t,r.Nodup)
    (check : isolatedAt t a=true)
    (sizes : 0<n ∧ t.length=2*n ∧ ClauseFrontier.occurrences t=4*n ∧ width t=2) : Valid t bits := by
  let p : CNF := ⟨n,t⟩
  simp only [isolatedAt,Bool.and_eq_true_iff,List.all_eq_true,List.any_eq_true,
    Bool.not_eq_true'] at check
  obtain ⟨⟨yes,iso⟩,flex⟩ := check
  have live : p.Satisfied a := (truth _ _).mp yes
  have fixed (i : Fin p.n) : ¬p.Satisfied (ClauseFrontier.flip a i) := by
    intro h
    exact Bool.eq_false_iff.mp (iso i (List.mem_finRange _)) ((truth t _).mpr h)
  have both : Flexible p := by
    rintro ⟨i,s⟩
    obtain ⟨⟨b,_,h,b1⟩,⟨c,_,g,c0⟩⟩ := flex i (List.mem_finRange i)
    cases s
    · exact ⟨b,(truth t b).mp h,congrArg Bool.not b1⟩
    · exact ⟨c,(truth t c).mp g,c0⟩
  refine ⟨guard,tab,clean,?_⟩
  intro ys same
  obtain ⟨count,cost,widest⟩ := isolated_bound p a live fixed both ys
    (fun w => (realizes p t guard rfl w).trans (same w).symm)
  obtain ⟨pos,num,inc,wide⟩ := sizes
  rw [num,inc,wide]
  exact ⟨count,cost,widest pos⟩

/-- An equivalence on all selections gives witness semantics for both
orientations of the incidence matrix and allows arbitrary replacement. -/
structure Certified (p : CNF) (t : Tape p.n) : Prop where
  same : ∀ w,accepts (supports p) w ↔ accepts t w
  simple : ∀ r∈t,r.Nodup
  optimum : Optimal t

theorem certified (p : CNF) (t : Tape p.n) (h : Valid t (table p.clauses)) :
    Certified p t :=
  ⟨realizes p t h.guards h.truthTable,h.simple,h.optimum⟩

theorem subsystems {p q : CNF} {l : Tape p.n} {r : Tape q.n}
    (a : Certified p l) (b : Certified q r)
    {x : Fin p.n → Bool} {y : Fin q.n → Bool} (hx : p.Satisfied x) (hy : q.Satisfied y) :
    Certified (formula p q) (combine l r) := by
  have leftT := replace_tight (tight p) (other:=l) (fun w => (a.same w).symm)
  have rightT := replace_tight (tight q) (other:=r) (fun w => (b.same w).symm)
  have pointL := (a.same _).mp ((selected_iff p _).mpr ⟨_,hx,rfl⟩)
  have pointR := (b.same _).mp ((selected_iff q _).mpr ⟨_,hy,rfl⟩)
  refine ⟨?_,?_,optimal_product leftT rightT pointL pointR a.optimum b.optimum⟩
  · intro w
    change Word (p.n+q.n) at w
    rw [←glued w]
    apply (Blocks.product p q _ _).trans
    apply Iff.trans _ (upper leftT rightT _ _).symm
    exact and_congr (a.same _) (b.same _)
  · intro s hs
    rcases List.mem_append.mp hs with h | h
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
      refine (a.simple t ht).map _ ?_
      rintro ⟨i,u⟩ ⟨j,v⟩ ne eq
      apply ne
      have idx := congrArg (fun z => z.index.val) eq
      have sign := congrArg Literal.positive eq
      exact congr (congrArg Literal.mk (Fin.ext idx : i=j)) (show u=v from sign)
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
      refine (b.simple t ht).map _ ?_
      rintro ⟨i,u⟩ ⟨j,v⟩ ne eq
      apply ne
      have idx := congrArg (fun z => z.index.val) eq
      have sign := congrArg Literal.positive eq
      exact congr (congrArg Literal.mk (Fin.ext (Nat.add_left_cancel idx) : i=j)) (show u=v from sign)

theorem rejected (p : CNF) (no : ∀ a,¬p.Satisfied a) : Certified p [[]] := by
  have neg (w : Word p.n) : ¬accepts (supports p) w := by
    intro h
    obtain ⟨a,ok,_⟩ := (selected_iff p w).mp h
    exact no a ok
  obtain ⟨eq,best⟩ := FreePair.impossible _ neg
  refine ⟨eq,by simp,?_⟩
  intro ys same
  have h := best ys (fun w => (eq w).trans (same w).symm)
  exact ⟨h.count,h.mass,h.widest⟩

end NPFormal.PairedCover.Small
