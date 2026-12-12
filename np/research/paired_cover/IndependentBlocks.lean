import CycleMinimum
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PairedCover.Blocks
open ClauseFrontier FiniteRegions
variable {n m : Nat}

abbrev Word (n : Nat) := Fin (n+n) → Bool
def left (m : Nat) (l : Literal n) : Literal (n+m) := ⟨l.index.castAdd m,l.positive⟩
def right (n : Nat) (l : Literal m) : Literal (n+m) := ⟨l.index.natAdd n,l.positive⟩

def join (x : Word n) (y : Word m) : Word (n+m) :=
  Fin.addCases
    (Fin.addCases (fun i => read x ⟨i,false⟩) (fun j => read y ⟨j,false⟩))
    (Fin.addCases (fun i => read x ⟨i,true⟩) (fun j => read y ⟨j,true⟩))

theorem join_left (x : Word n) (y : Word m) (l : Literal n) :
    read (join x y) (left m l)=read x l := by
  rcases l with ⟨i,b⟩
  cases b <;> simp only [join,read,label,left,Bool.false_eq_true,ite_true,ite_false,
    Fin.addCases_left,Fin.addCases_right]

theorem join_right (x : Word n) (y : Word m) (l : Literal m) :
    read (join x y) (right n l)=read y l := by
  rcases l with ⟨i,b⟩
  cases b <;> simp only [join,read,label,right,Bool.false_eq_true,ite_true,ite_false,
    Fin.addCases_left,Fin.addCases_right]

def restrict (f : Literal n → Literal m) (w : Word m) : Word n :=
  Fin.addCases (fun i => read w (f ⟨i,false⟩)) (fun i => read w (f ⟨i,true⟩))

theorem read_restrict (f : Literal n → Literal m) (w : Word m) (l : Literal n) :
    read (restrict f w) l=read w (f l) := by
  rcases l with ⟨i,b⟩
  cases b <;> simp only [restrict,read,label,Bool.false_eq_true,ite_true,ite_false,
    Fin.addCases_left,Fin.addCases_right]

theorem glued (w : Word (n+m)) : join (restrict (left m) w) (restrict (right n) w)=w := by
  apply ext_read
  rintro ⟨i,b⟩
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact (join_left _ _ ⟨j,b⟩).trans (read_restrict _ _ _)
  · exact (join_right _ _ ⟨j,b⟩).trans (read_restrict _ _ _)

theorem weight (x : Word n) (y : Word m) : chosen (join x y)=chosen x+chosen y := by
  have eq {k : Nat} (w : Word k) : chosen w=(List.ofFn (localSum w)).sum := by
    rw [chosen_split,mass,List.finRange,List.map_ofFn]
    rfl
  have l (i : Fin n) : localSum (join x y) (i.castAdd m)=localSum x i := by
    change indicator (read _ (left m ⟨i,false⟩))+indicator (read _ (left m ⟨i,true⟩))=_
    rw [join_left,join_left]
    rfl
  have r (i : Fin m) : localSum (join x y) (i.natAdd n)=localSum y i := by
    change indicator (read _ (right n ⟨i,false⟩))+indicator (read _ (right n ⟨i,true⟩))=_
    rw [join_right,join_right]
    rfl
  rw [eq,eq,eq,List.ofFn_add,List.sum_append]
  change (List.ofFn (fun i : Fin n => localSum (join x y) (i.castAdd m))).sum+
    (List.ofFn (fun j : Fin m => localSum (join x y) (j.natAdd n))).sum=_
  rw [funext l,funext r]

def firstCount (n : Nat) {m : Nat} (q : Row (n+m)) : Nat :=
  q.countP (fun l => decide (l.index.val<n))

def penalty (n : Nat) {m : Nat} (q : Row (n+m)) : Nat :=
  min (firstCount n q) (q.length-firstCount n q)

def loss (n : Nat) {m : Nat} (zs : Tape (n+m)) := (zs.map (penalty n)).sum

/-- Count the two parts of every mixed test. -/
theorem partition (q : Row (n+m)) :
    ∃ a : Row n, ∃ b : Row m, a.length+b.length=q.length ∧ firstCount n q=a.length ∧
      ∀ x y,meets (join x y) q ↔ meets x a ∨ meets y b := by
  induction q with
  | nil => exact ⟨[],[],rfl,rfl,by simp [meets]⟩
  | cons l q ih =>
    obtain ⟨a,b,cost,num,eq⟩ := ih
    unfold firstCount at num
    rcases l with ⟨i,s⟩
    have step {k : Nat} (z : Word k) (t : Literal k) (r : Row k) :
        meets z (t::r) ↔ read z t=true ∨ meets z r := by
      simp only [meets,List.mem_cons,or_and_right,exists_or,exists_eq_left]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · refine ⟨⟨j,s⟩::a,b,by simp only [List.length_cons]; omega,?_,?_⟩
      · simp [firstCount,j.isLt,num]
      intro x y
      rw [step,eq,step,or_assoc]
      exact or_congr (iff_of_eq (congrArg (·=true) (join_left x y ⟨j,s⟩))) Iff.rfl
    · refine ⟨a,⟨j,s⟩::b,by simp only [List.length_cons]; omega,?_,?_⟩
      · simp [firstCount,num]
      intro x y
      rw [step,eq,step,or_left_comm]
      exact or_congr Iff.rfl (or_congr (iff_of_eq (congrArg (·=true) (join_right x y ⟨j,s⟩))) Iff.rfl)

def holds (xs : Tape n) (x : Word n) := ∀ a∈xs,meets x a
def combine (xs : Tape n) (ys : Tape m) : Tape (n+m) :=
  xs.map (List.map (left m)) ++ ys.map (List.map (right n))

theorem mapped {k : Nat} (f : Literal n → Literal k) (w : Word k) (x : Word n)
    (eq : ∀ l,read w (f l)=read x l) (a : Row n) :
    meets w (a.map f) ↔ meets x a := by
  constructor
  · rintro ⟨l,h,on⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact ⟨j,hj,(eq _).symm.trans on⟩
  · rintro ⟨l,h,on⟩
    exact ⟨_,List.mem_map_of_mem h,(eq _).trans on⟩

theorem combined (xs : Tape n) (ys : Tape m) (x : Word n) (y : Word m) :
    holds (combine xs ys) (join x y) ↔ holds xs x ∧ holds ys y := by
  simp only [holds,combine,List.forall_mem_append,List.forall_mem_map,
    mapped _ _ _ (join_left x y),mapped _ _ _ (join_right x y)]

/-- A component cannot surrender any of its budget, even to a neighboring
component which would benefit from extra selections. -/
def Tight (xs : Tape n) := ∀ x,accepts xs x → chosen x=n

theorem tight (p : CNF) : Tight (supports p) := by
  intro x ok
  obtain ⟨a,_,rfl⟩ := (selected_iff p x).mp ok
  exact count_encode a

theorem need {xs : Tape n} (rigid : Tight xs) {x : Word n} (h : holds xs x) : n≤chosen x := by
  by_cases small : chosen x≤n
  · exact Nat.le_of_eq (rigid _ ⟨small,h⟩).symm
  · omega

theorem upper {xs : Tape n} {ys : Tape m} (a : Tight xs) (b : Tight ys)
    (x : Word n) (y : Word m) :
    accepts (combine xs ys) (join x y) ↔ accepts xs x ∧ accepts ys y := by
  change chosen (join x y) ≤ n+m ∧ holds _ _ ↔ _
  rw [combined,weight]
  constructor
  · rintro ⟨total,l,r⟩
    have nx := need a l
    have ny := need b r
    exact ⟨⟨by omega,l⟩,⟨by omega,r⟩⟩
  · rintro ⟨l,r⟩
    exact ⟨Nat.add_le_add l.1 r.1,l.2,r.2⟩

theorem combined_tight {xs : Tape n} {ys : Tape m} (a : Tight xs) (b : Tight ys) :
    Tight (combine xs ys) := by
  intro w
  rw [←glued w,upper a b,weight]
  rintro ⟨l,r⟩
  rw [a _ l,b _ r]

theorem price (xs : Tape n) (ys : Tape m) :
    (combine xs ys).length=xs.length+ys.length ∧
    ClauseFrontier.occurrences (combine xs ys)=ClauseFrontier.occurrences xs+ClauseFrontier.occurrences ys ∧
    width (combine xs ys)=max (width xs) (width ys) ∧
    ∀ c,charge c (combine xs ys)=charge c xs+charge c ys := by
  have fold (u v : List Nat) : (u++v).foldr max 0=max (u.foldr max 0) (v.foldr max 0) := by
    induction u with
    | nil => simp
    | cons h t ih => simp only [List.cons_append,List.foldr_cons,ih]; omega
  simp [combine,ClauseFrontier.occurrences,width,charge,Function.comp_def,fold]

structure Within (xs : Tape n) (ys : Tape m) (zs : Tape (n+m)) : Prop where
  widest : max (width xs) (width ys) ≤ width zs
  gap : ClauseFrontier.occurrences xs+ClauseFrontier.occurrences ys+loss n zs ≤ ClauseFrontier.occurrences zs
  bill : ∀ c : Nat → Nat, (∀ a b,a≤b → c a≤c b) → charge c xs+charge c ys ≤ charge c zs

variable {xs : Tape n} {ys : Tape m} {zs : Tape (n+m)}

theorem Within.smaller (h : Within xs ys zs) : Smaller (combine xs ys) zs := by
  have bounds (c : Nat → Nat) (mon : ∀ a b,a≤b → c a≤c b) :
      charge c (combine xs ys) ≤ charge c zs := by
    rw [(price xs ys).2.2.2 c]
    exact h.bill c mon
  have units {k : Nat} (t : Tape k) : charge (fun _ => 1) t=t.length := by
    induction t with
    | nil => rfl
    | cons r rs ih =>
      change 1+charge (fun _ => 1) rs=rs.length+1
      rw [ih,Nat.add_comm]
  refine ⟨?_,bounds id (fun _ _ h => h),?_,bounds⟩
  · rw [←units,←units zs]
    exact bounds _ (fun _ _ _ => Nat.le_refl _)
  · rw [(price xs ys).2.2.1]
    exact h.widest

theorem Within.step (h : Within xs ys zs) (q : Row (n+m)) (a : Row n) (b : Row m)
    (len : a.length+b.length=q.length) (num : firstCount n q=a.length) :
    Within xs ys (q::zs) ∧ Within (a::xs) ys (q::zs) ∧ Within xs (b::ys) (q::zs) := by
  have lo := h.widest
  have bill := h.bill
  simp only [width] at lo
  have gap := h.gap
  simp only [ClauseFrontier.occurrences,loss] at gap
  have cut : penalty n q=min a.length b.length := by unfold penalty; omega
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  all_goals first
    | (intro c mon
       have h0 := bill c mon
       have h1 := mon a.length q.length (by omega)
       have h2 := mon b.length q.length (by omega)
       simp only [charge,List.map_cons,List.sum_cons] at h0 ⊢
       omega)
    | (simp only [ClauseFrontier.occurrences,loss,List.map_cons,List.sum_cons,cut]; omega)
    | (simp only [width,List.map_cons,List.foldr_cons]; omega)

/-- Fix one solution on each side. Each test is hit by at least one of
them. It can survive in at most one projection, even for mixed tests. -/
theorem slices (u : Word n) (v : Word m) (ok : holds zs (join u v)) :
    ∃ a : Tape n, ∃ b : Tape m, Within a b zs ∧
      (∀ x,holds zs (join x v) ↔ holds a x) ∧
      (∀ y,holds zs (join u y) ↔ holds b y) := by
  induction zs with
  | nil => exact ⟨[],[],⟨Nat.le_refl _,Nat.le_refl _,fun _ _ => Nat.le_refl _⟩,
      by simp [holds],by simp [holds]⟩
  | cons q qs ih =>
    obtain ⟨l,r,len,num,eq⟩ := partition (n:=n) (m:=m) q
    obtain ⟨a,b,cost,f,g⟩ := ih (fun s hs => ok s (List.mem_cons_of_mem _ hs))
    have valid := (eq u v).mp (ok q List.mem_cons_self)
    obtain ⟨neither,toLeft,toRight⟩ := cost.step q l r len num
    have cons {k : Nat} (s : Row k) (t : Tape k) (x : Word k) :
        holds (s::t) x ↔ meets x s ∧ holds t x := List.forall_mem_cons
    by_cases hit : meets u l
    · by_cases hit' : meets v r
      · exact ⟨a,b,neither,by simp [cons,eq,hit',f],by simp [cons,eq,hit,g]⟩
      · exact ⟨l::a,b,toLeft,by simp [cons,eq,hit',f],by simp [cons,eq,hit,g]⟩
    · have hit' := valid.resolve_left hit
      exact ⟨a,r::b,toRight,by simp [cons,eq,hit',f],by simp [cons,eq,hit,g]⟩

/-- All arbitrary equivalent competitors are weakly dominated by
separate systems. The budget constraint is global on the competitor. -/
theorem lower (a : Tight xs) (b : Tight ys)
    {u : Word n} {v : Word m} (hu : accepts xs u) (hv : accepts ys v)
    (same : ∀ x y,accepts zs (join x y) ↔ accepts xs x ∧ accepts ys y) :
    ∃ l : Tape n, ∃ r : Tape m,
      (∀ x, accepts l x ↔ accepts xs x) ∧ (∀ y, accepts r y ↔ accepts ys y) ∧
      Smaller (combine l r) zs ∧
      ClauseFrontier.occurrences l+ClauseFrontier.occurrences r+loss n zs ≤ ClauseFrontier.occurrences zs := by
  obtain ⟨l,r,cost,f,g⟩ := slices u v ((same u v).mpr ⟨hu,hv⟩).2
  refine ⟨l,r,?_,?_,cost.smaller,cost.gap⟩
  · intro x
    have h := same x v
    change chosen (join x v) ≤ n+m ∧ holds zs (join x v) ↔ _ at h
    rw [weight,b v hv,Nat.add_le_add_iff_right,f] at h
    exact h.trans ⟨And.left,fun hx => ⟨hx,hv⟩⟩
  · intro y
    have h := same u y
    change chosen (join u y) ≤ n+m ∧ holds zs (join u y) ↔ _ at h
    rw [weight,a u hu,Nat.add_le_add_iff_left,g] at h
    exact h.trans ⟨And.right,fun hy => ⟨hu,hy⟩⟩

theorem replace_tight (h : Tight xs) {other : Tape n}
    (eq : ∀ x,accepts other x ↔ accepts xs x) : Tight other :=
  fun x ok => h x ((eq x).mp ok)

/-- Reassemble the projections. This formulation compares the predicates
on every selection, even if a competitor uses no visible blocks. -/
theorem separate (a : Tight xs) (b : Tight ys)
    {u : Word n} {v : Word m} (hu : accepts xs u) (hv : accepts ys v)
    (same : ∀ w,accepts zs w ↔ accepts (combine xs ys) w) :
    ∃ l : Tape n, ∃ r : Tape m,
      (∀ x, accepts l x ↔ accepts xs x) ∧ (∀ y, accepts r y ↔ accepts ys y) ∧
      (∀ w,accepts (combine l r) w ↔ accepts zs w) ∧ Smaller (combine l r) zs ∧
      ClauseFrontier.occurrences (combine l r)+loss n zs ≤ ClauseFrontier.occurrences zs := by
  obtain ⟨l,r,el,er,better,gap⟩ :=
    lower a b hu hv (zs:=zs) (fun x y => (same _).trans (upper a b x y))
  refine ⟨l,r,el,er,?_,better,by rw [(price l r).2.1]; exact gap⟩
  intro w
  rw [same,←glued w,upper (replace_tight a el) (replace_tight b er),upper a b,el,er]

/-- Every incidence-minimal competitor is itself separated. More
generally each mixed row costs at least its smaller part in excess. -/
theorem no_mixing (a : Tight xs) (b : Tight ys)
    {u : Word n} {v : Word m} (hu : accepts xs u) (hv : accepts ys v)
    (same : ∀ w,accepts zs w ↔ accepts (combine xs ys) w)
    (optimal : ∀ t, (∀ w,accepts t w ↔ accepts zs w) →
      ClauseFrontier.occurrences zs ≤ ClauseFrontier.occurrences t) :
    ∀ q∈zs, firstCount n q=0 ∨ firstCount n q=q.length := by
  obtain ⟨l,r,_,_,eq,_,gap⟩ := separate a b hu hv same
  have best := optimal _ eq
  have zero : loss n zs=0 := by omega
  intro q hq
  have small : penalty n q ≤ loss n zs := by
    obtain ⟨s,t,rfl⟩ := List.append_of_mem hq
    simp only [loss,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
    omega
  have le : firstCount n q ≤ q.length := by
    rw [firstCount,List.countP_eq_length_filter]
    exact List.length_filter_le _ _
  unfold penalty at small
  omega

/-- Attained coordinatewise optima lift to a product of satisfiable
components. The two minimality hypotheses quantify over all rewiring. -/
def Optimal (t : Tape n) : Prop :=
  ∀ s, (∀ x,accepts s x ↔ accepts t x) →
    t.length≤s.length ∧ ClauseFrontier.occurrences t≤ClauseFrontier.occurrences s ∧ width t≤width s

theorem optimal_product (a : Tight xs) (b : Tight ys)
    {u : Word n} {v : Word m} (hu : accepts xs u) (hv : accepts ys v)
    (minL : Optimal xs) (minR : Optimal ys) : Optimal (combine xs ys) := by
  intro t same
  obtain ⟨l,r,el,er,_,cost,_⟩ := separate a b hu hv same
  obtain ⟨n1,i1,w1⟩ := minL _ el
  obtain ⟨n2,i2,w2⟩ := minR _ er
  obtain ⟨num,inc,wid,_⟩ := cost
  obtain ⟨n3,i3,w3,_⟩ := price xs ys
  obtain ⟨n4,i4,w4,_⟩ := price l r
  omega

theorem cycle_optimal (large : 2≤n) : Optimal (supports (Cycle.ring n)) := by
  obtain ⟨num,inc,wid,bound⟩ := Cycle.minimum large
  intro t same
  rw [num,inc,wid]
  exact bound _ (fun x => (same x).symm)

theorem cycle_product (ln : 2≤n) (lm : 2≤m) :
    let t := combine (supports (Cycle.ring n)) (supports (Cycle.ring m))
    Optimal t ∧ t.length=2*(n+m) ∧ ClauseFrontier.occurrences t=4*(n+m) ∧ width t=2 := by
  have point (k : Nat) := (selected_iff (Cycle.ring k) _).mpr
    ⟨_,Cycle.constants false,rfl⟩
  refine ⟨optimal_product (tight _) (tight _) (point n) (point m) (cycle_optimal ln) (cycle_optimal lm),?_⟩
  obtain ⟨num,inc,wid,_⟩ := price (supports (Cycle.ring n)) (supports (Cycle.ring m))
  obtain ⟨n1,i1,w1,_⟩ := Cycle.minimum ln
  obtain ⟨n2,i2,w2,_⟩ := Cycle.minimum lm
  simp only [num,inc,wid,n1,i1,w1,n2,i2,w2,Nat.max_self,Nat.mul_add, and_self]

/-- Concatenation of CNFs on disjoint variables. Each variable retains
its two labelled literal coordinates in the coverage representation. -/
def formula (p q : CNF) : CNF := ⟨p.n+q.n,combine p.clauses q.clauses⟩

theorem encoded (x : Fin n → Bool) (y : Fin m → Bool) :
    encode (Fin.addCases x y) = join (encode x) (encode y) := by
  apply ext_read
  rintro ⟨i,b⟩
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · apply Eq.trans _ (join_left _ _ ⟨j,b⟩).symm
    rw [read_encode,read_encode]
    simp only [Literal.eval,Fin.addCases_left]
  · apply Eq.trans _ (join_right _ _ ⟨j,b⟩).symm
    rw [read_encode,read_encode]
    simp only [Literal.eval,Fin.addCases_right]

theorem formula_spec (p q : CNF) (a : Fin p.n → Bool) (b : Fin q.n → Bool) :
    (formula p q).Satisfied (Fin.addCases a b) ↔ p.Satisfied a ∧ q.Satisfied b := by
  have on (t : CNF) (w : Fin t.n → Bool) : t.Satisfied w ↔ holds t.clauses (encode w) := by
    refine (MaxSatBridge.all_hits t w).trans ?_
    simp only [holds,meets,read_encode,MaxSatBridge.hit,List.any_eq_true]
  apply (on (formula p q) (Fin.addCases a b)).trans
  change holds (combine p.clauses q.clauses) (encode (Fin.addCases a b)) ↔ _
  rw [encoded,combined,←on,←on]

theorem product (p q : CNF) (x : Word p.n) (y : Word q.n) :
    accepts (supports (formula p q)) (join x y) ↔
      accepts (supports p) x ∧ accepts (supports q) y := by
  apply (selected_iff (formula p q) (join x y)).trans
  rw [selected_iff p,selected_iff q]
  constructor
  · rintro ⟨w,ok,eq⟩
    let a := fun i : Fin p.n => w (i.castAdd q.n)
    let b := fun i : Fin q.n => w (i.natAdd p.n)
    have restore : w=Fin.addCases a b := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp only [a,b,Fin.addCases_left,Fin.addCases_right]
    rw [restore] at ok eq
    obtain ⟨ha,hb⟩ := (formula_spec p q a b).mp ok
    have e := (encoded a b).symm.trans eq
    refine ⟨⟨a,ha,ext_read ?_⟩,⟨b,hb,ext_read ?_⟩⟩
    · intro l
      rw [←join_left _ (encode b) l,e,join_left]
    · intro l
      rw [←join_right (encode a) _ l,e,join_right]
  · rintro ⟨⟨a,u,rfl⟩,⟨b,v,rfl⟩⟩
    exact ⟨_,(formula_spec p q a b).mpr ⟨u,v⟩,encoded a b⟩

theorem transfer (p q : CNF) (w : Word (p.n+q.n)) :
    accepts (supports (formula p q)) w ↔ accepts (combine (supports p) (supports q)) w := by
  rw [←glued w]
  exact (product p q _ _).trans (upper (tight p) (tight q) _ _).symm

theorem sat_lower (p q : CNF) {a : Fin p.n → Bool} {b : Fin q.n → Bool}
    (ha : p.Satisfied a) (hb : q.Satisfied b) (t : Tape (p.n+q.n))
    (same : ∀ w,accepts (supports (formula p q)) w ↔ accepts t w) :
    ∃ l : Tape p.n, ∃ r : Tape q.n,
      (∀ x, accepts l x ↔ accepts (supports p) x) ∧ (∀ y, accepts r y ↔ accepts (supports q) y) ∧
      Smaller (combine l r) t ∧
      ClauseFrontier.occurrences l+ClauseFrontier.occurrences r+loss p.n t ≤ ClauseFrontier.occurrences t :=
  lower (tight p) (tight q) ((selected_iff _ _).mpr ⟨_,ha,rfl⟩)
    ((selected_iff _ _).mpr ⟨_,hb,rfl⟩) (fun x y => (same _).symm.trans (product p q x y))

end NPFormal.PairedCover.Blocks
