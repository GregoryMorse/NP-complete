import TileProjection
import NPFormal.Numeric.SelectedSums
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace CoverTiles

variable {n : Nat}
theorem small (xs : List (Fin n)) (nd : xs.Nodup) : xs.length≤n := by
  simpa using nd.length_le_of_subset (l₂:=List.finRange n) (fun i _ => List.mem_finRange i)

theorem exhaust {a b c d : Fin n} (nd : [a,b,c,d].Nodup) (bound : n≤4) (i : Fin n) :
    i=a ∨ i=b ∨ i=c ∨ i=d := by
  by_cases seen : i∈[a,b,c,d]
  · simpa using seen
  have := small _ (List.nodup_cons.mpr ⟨seen,nd⟩)
  simp at this
  omega

theorem calcFour {a b c d : Fin n} (nd : [a,b,c,d].Nodup) (bound : n≤4) (w col : Mask n) :
    count w col=(if col a then bit (w a) else 0)+((if col b then bit (w b) else 0)+
      ((if col c then bit (w c) else 0)+(if col d then bit (w d) else 0))) := by
  have eq := (List.perm_ext_iff_of_nodup (List.nodup_finRange n) nd).mpr (fun i =>
    ⟨fun _ => by simpa using exhaust nd bound i,fun _ => List.mem_finRange i⟩)
  simpa only [count,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] using
    NPFormal.SelectedSums.permutation_mass (eq.map (fun i => if col i then bit (w i) else 0))

theorem second (f : Fin n → Bool) (x : Fin n) (split : ∃ i j,i≠j ∧ f i=true ∧ f j=true) :
    ∃ i,i≠x ∧ f i=true := by
  obtain ⟨i,j,h,hi,hj⟩ := split
  by_cases eq : j=x
  · subst j
    exact ⟨i,h,hi⟩
  exact ⟨j,eq,hj⟩

namespace Projection
variable (s : Projection n)
theorem fourth {a b c : Fin n} (ha : s.p a=A) (hb : s.p b=B) (hc : s.p c=C) :
    ∃ d,[a,b,c,d].Nodup ∧ (s.p d).1=true := by
  obtain ⟨d,h,e⟩ := second (fun i => (s.p i).1) a (s.split Prod.fst (by simp))
  refine ⟨d,?_,e⟩
  have bd : b≠d := fun u => by subst d; rw [hb] at e; contradiction
  have cd : c≠d := fun u => by subst d; rw [hc] at e; contradiction
  simp [bd,cd,Ne.symm h,show a≠b from fun u => by subst b; rw [ha] at hb; contradiction,
    show a≠c from fun u => by subst c; rw [ha] at hc; contradiction,
    show b≠c from fun u => by subst c; rw [hb] at hc; contradiction]

theorem triple {a b c d : Fin n} (ha : s.p a=A) (hb : s.p b=B) (hc : s.p c=C)
    (hd : (s.p d).1=true) (nd : [a,b,c,d].Nodup) (bound : n≤4) : s.p d=F := by
  obtain ⟨i,ne,e⟩ := second (fun i => (s.p i).2.1) b (s.split (fun t => t.2.1) (by simp))
  obtain ⟨j,nj,f⟩ := second (fun j => (s.p j).2.2) c (s.split (fun t => t.2.2) (by simp))
  refine Prod.ext hd (Prod.ext ?_ ?_)
  · rcases exhaust nd bound i with rfl|rfl|rfl|rfl
    · rw [ha] at e; contradiction
    · contradiction
    · rw [hc] at e; contradiction
    · exact e
  · rcases exhaust nd bound j with rfl|rfl|rfl|rfl
    · rw [ha] at f; contradiction
    · rw [hb] at f; contradiction
    · contradiction
    · exact f

theorem fork {a b c d : Fin n} (ha : s.p a=AB) (hb : s.p b=B) (hc : s.p c=C)
    (hd : s.p d=AC) : [a,b,c,d].Nodup := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,and_true]
  simp only [not_or]
  repeat' first | decide | constructor | (intro u; have := congrArg s.p u; simp [ha,hb,hc,hd,AB,B,C,AC] at this)

include s in
theorem decisionRows : 4≤n := by
  obtain ⟨⟨b,hb⟩,⟨c,hc⟩⟩ := s.needed
  by_cases h : ∃ a,s.p a=A
  · obtain ⟨a,ha⟩ := h
    obtain ⟨d,nd,_⟩ := s.fourth ha hb hc
    exact small _ nd
  obtain ⟨_,⟨a,ha⟩,⟨d,hd⟩⟩ := s.missing h
  exact small _ (s.fork ha hb hc hd)

def unique := ∀ x w v,s.ok x w → s.ok x v → w=v

def pure (a b c : Fin n) (x : W) : Mask n := fun i =>
  if i=a then x.1 else if i=b then x.2.1 else if i=c then x.2.2 else false

theorem noPure (a b c : Fin n)
    (h : ∀ t,t≠s.bad → t≠F → s.ok t (pure a b c t)) : False := by
  have force (x y z : W) (u : square x y z s.bad)
      (x1 : x≠s.bad) (x2 : x≠F) (y1 : y≠s.bad) (y2 : y≠F) (z1 : z≠s.bad) (z2 : z≠F) : False := by
    refine (s.truth s.bad).mp ⟨pure a b c s.bad,
      s.linear _ _ _ _ _ _ _ _ (h x x1 x2) (h y y1 y2) (h z z1 z2) u ?_⟩ rfl
    intro i
    unfold pure
    split
    · exact u.1
    split
    · exact u.2.1
    split
    · exact u.2.2
    rfl
  rcases s.order with e|e|e|e
  · apply force A B AB <;> try rw [e]
    all_goals simp [square,weighs,bit,A,B,C,AB,AC,F,O]
  · apply force O AB B <;> try rw [e]
    all_goals simp [square,weighs,bit,A,B,C,AB,AC,F,O]
  · apply force A B O <;> try rw [e]
    all_goals simp [square,weighs,bit,A,B,C,AB,AC,F,O]
  · apply force AB AC A <;> try rw [e]
    all_goals simp [square,weighs,bit,A,B,C,AB,AC,F,O]

theorem noStar {a b c d : Fin n} (ha : s.p a=A) (hb : s.p b=B) (hc : s.p c=C)
    (hd : s.p d=F) (nd : [a,b,c,d].Nodup) (bound : n≤4) : False := by
  apply s.noPure a b c
  intro t h ne
  obtain ⟨w,ok⟩ := (s.truth t).mpr h
  have sel := s.marks t w ok
  simp only [covers,calcFour nd bound,ha,hb,hc,hd,A,B,C,F,Bool.false_eq_true,↓reduceIte,Nat.zero_add] at sel
  have off : w d=false := by
    cases e : w d
    · rfl
    obtain ⟨x,y,z⟩ := t
    cases x <;> cases y <;> cases z <;> simp [e,bit,F] at sel ne <;> omega
  have same (u v : Bool) (eq : bit u=bit v) : u=v := by cases u <;> cases v <;> simp_all [bit]
  simp only [off,bit,Nat.add_zero,Bool.false_eq_true,↓reduceIte] at sel
  have eq : w=pure a b c t := by
    simp at nd
    funext i
    rcases exhaust (a:=a) (b:=b) (c:=c) (d:=d) (by simpa using nd) bound i with rfl|rfl|rfl|rfl
    · exact (same _ _ sel.1).trans (by simp [pure])
    · exact (same _ _ sel.2.1).trans (by simp [pure,Ne.symm nd.1.1])
    · exact (same _ _ sel.2.2).trans (by simp [pure,Ne.symm nd.1.2.1,Ne.symm nd.2.1.1])
    · simp [pure,off,Ne.symm nd.1.2.2,Ne.symm nd.2.1.2,Ne.symm nd.2.2]
  rw [← eq]
  exact ok

theorem noFork {a b c d : Fin n} (ha : s.p a=AB) (hb : s.p b=B) (hc : s.p c=C)
    (hd : s.p d=AC) (bad : s.bad=A) (bound : n≤4) (uniq : s.unique) : False := by
  have nd := s.fork ha hb hc hd
  have lift (t : W) (x y z u : Bool) (diff : t≠A) (last : t≠F)
      (shape : bit x+bit u=bit t.1 ∧ bit x+bit y=bit t.2.1 ∧ bit z+bit u=bit t.2.2) :
      ∃ w,s.ok t w ∧ w a=x ∧ w b=y ∧ w c=z ∧ w d=u := by
    obtain ⟨w,ok⟩ := (s.truth t).mpr (by rw [bad]; exact diff)
    refine ⟨w,ok,?_⟩
    have q := s.marks t w ok
    simp only [covers,calcFour nd bound,ha,hb,hc,hd,AB,B,C,AC,Bool.false_eq_true,↓reduceIte,
      Nat.zero_add,Nat.add_zero] at q
    have inj (v k : Bool) (eq : bit v=bit k) : v=k := by cases v <;> cases k <;> simp [bit] at *
    have pos (v : Bool) : bit v≤1 := by cases v <;> decide
    have small : bit t.1=0 ∨ bit t.2.1=0 ∨ bit t.2.2=0 := by
      obtain ⟨i,j,k⟩ := t
      cases i <;> cases j <;> cases k <;> simp [F,bit] at *
    have := pos t.2.1
    have := pos t.2.2
    have := pos t.1
    exact ⟨inj _ _ (by omega),inj _ _ (by omega),inj _ _ (by omega),inj _ _ (by omega)⟩
  obtain ⟨o,ho,oa,ob,oc,od⟩ := lift O false false false false (by decide) (by decide) (by decide)
  obtain ⟨x,hx,xa,xb,xc,xd⟩ := lift AB true false false false (by decide) (by decide) (by decide)
  obtain ⟨y,hy,ya,yb,yc,yd⟩ := lift C false false true false (by decide) (by decide) (by decide)
  obtain ⟨z,hz,za,zb,zc,zd⟩ := lift AC false false false true (by decide) (by decide) (by decide)
  obtain ⟨u,hu,ua,ub,uc,ud⟩ := lift B false true false false (by decide) (by decide) (by decide)
  have f : s.ok F (fun i => x i || y i) := by
    refine s.linear _ _ _ _ _ _ _ _ hx hy ho (by simp [square,weighs,bit,F,AB,C,O]) ?_
    intro i
    rcases exhaust nd bound i with rfl|rfl|rfl|rfl <;>
      simp [weighs,bit,xa,xb,xc,xd,ya,yb,yc,yd,oa,ob,oc,od]
  have g : s.ok F (fun i => z i || u i) := by
    refine s.linear _ _ _ _ _ _ _ _ hz hu ho (by simp [square,weighs,bit,F,AC,B,O]) ?_
    intro i
    rcases exhaust nd bound i with rfl|rfl|rfl|rfl <;>
      simp [weighs,bit,za,zb,zc,zd,ua,ub,uc,ud,oa,ob,oc,od]
  have eq := congrFun (uniq _ _ _ f g) a
  simp [xa,za,ua] at eq

theorem exactRows (uniq : s.unique) : 5≤n := by
  by_cases bound : n≤4
  · obtain ⟨⟨b,hb⟩,⟨c,hc⟩⟩ := s.needed
    by_cases h : ∃ a,s.p a=A
    · obtain ⟨a,ha⟩ := h
      obtain ⟨d,nd,hx⟩ := s.fourth ha hb hc
      exact (s.noStar ha hb hc (s.triple ha hb hc hx nd bound) nd bound).elim
    obtain ⟨bad,⟨a,ha⟩,⟨d,hd⟩⟩ := s.missing h
    exact (s.noFork ha hb hc hd bad bound uniq).elim
  omega

end Projection
end CoverTiles
