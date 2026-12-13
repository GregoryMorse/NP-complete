import TileElements
import NPFormal.GraphMap.PermutationRanks
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace CoverTiles

open NPFormal PermutationRanks

namespace Projection
variable {n : Nat} (s : Projection n)

def uniform (k : Nat) := ∀ t,t≠s.bad → ∃ xs : List (Mask n),
  xs.Nodup ∧ xs.length=k ∧ ∀ w,w∈xs ↔ s.ok t w

theorem two {k : Nat} (h : s.uniform k) (gt : 2≤k) (t : W) (ne : t≠s.bad) :
    ∃ a b,s.ok t a ∧ s.ok t b ∧ a≠b := by
  obtain ⟨xs,nd,len,mem⟩ := h t ne
  match xs with
  | [] | [_] => simp at len; omega
  | a::b::_ => exact ⟨a,b,(mem _).mp (by simp),(mem _).mp (by simp),
      fun eq => (List.nodup_cons.mp nd).1 (by simp [eq])⟩

theorem spare (a b c d : Fin n) (nd : [a,b,c,d].Nodup) (bound : n≤5)
    (x y : Mask n) (ne : x≠y)
    (same : ∀ i∈[a,b,c,d],x i=y i) :
    ∃ j,x j≠y j ∧ ∀ i,i≠j → x i=y i := by
  have move : ∃ j,x j≠y j := by
    apply Classical.byContradiction
    intro no
    exact ne (funext fun i => Classical.byContradiction fun h => no ⟨i,h⟩)
  obtain ⟨j,h⟩ := move
  refine ⟨j,h,?_⟩
  intro i diff
  by_cases mem : i∈[a,b,c,d]
  · exact same i mem
  have full : [i,j,a,b,c,d].Nodup := List.nodup_cons.mpr
    ⟨fun u => (List.mem_cons.mp u).elim diff mem,
    List.nodup_cons.mpr ⟨fun m => h (same j m),nd⟩⟩
  have := small _ full
  simp at this
  omega

theorem sparsePair {k : Nat} (h : s.uniform k) (gt : 2≤k) (bound : n≤5) :
    ∃ t x y j,s.ok t x ∧ s.ok t y ∧ x j≠y j ∧ ∀ i,i≠j → x i=y i := by
  obtain ⟨a,d,ne,ha,hd⟩ := s.split Prod.fst (by simp)
  change (s.p a).1=true at ha
  change (s.p d).1=true at hd
  obtain ⟨⟨b,hb⟩,⟨c,hc⟩⟩ := s.needed
  have ab : a≠b := by intro e; subst b; rw [hb] at ha; contradiction
  have ac : a≠c := by intro e; subst c; rw [hc] at ha; contradiction
  have db : d≠b := by intro e; subst b; rw [hb] at hd; contradiction
  have dc : d≠c := by intro e; subst c; rw [hc] at hd; contradiction
  have bc : b≠c := by intro e; subst c; rw [hc] at hb; contradiction
  have nd : [a,d,b,c].Nodup := by simp [ne,ab,ac,db,dc,bc]
  have atB (x : Mask n) (ok : s.ok B x) : x a=false ∧ x d=false ∧ x c=false ∧
      ∃ i,s.p i=B ∧ x i=true := by
    obtain ⟨u,v,w⟩ := s.marks _ _ ok
    obtain ⟨i,hi,xi⟩ := countWitness _ _ v
    exact ⟨Bool.eq_false_iff.mpr (fun e => by have := countZero _ _ u a e; simp [ha] at this),
      Bool.eq_false_iff.mpr (fun e => by have := countZero _ _ u d e; simp [hd] at this),
      Bool.eq_false_iff.mpr (fun e => by have := countZero _ _ w c e; simp [hc,C] at this),
      i,Prod.ext (countZero _ _ u i xi) (Prod.ext hi (countZero _ _ w i xi)),xi⟩
  obtain ⟨x,y,hx,hy,xy⟩ := s.two h gt B (by rcases s.order with e|e|e|e <;> rw [e] <;> decide)
  obtain ⟨xa,xd,xc,i,hi,xi⟩ := atB x hx
  obtain ⟨ya,yd,yc,j,hj,yj⟩ := atB y hy
  by_cases eq : x b=y b
  · obtain ⟨r,q⟩ := spare _ _ _ _ nd bound x y xy (by simp [xa,xd,xc,ya,yd,yc,eq])
    exact ⟨B,x,y,r,hx,hy,q⟩
  have more : ∃ r,s.p r=B ∧ b≠r := by
    by_cases v : b=i
    · exact ⟨j,hj,fun u => eq (by subst i; subst j; rw [xi,yj])⟩
    exact ⟨i,hi,v⟩
  obtain ⟨r,hr,br⟩ := more
  have ar : a≠r := by intro e; subst r; rw [hr] at ha; contradiction
  have dr : d≠r := by intro e; subst r; rw [hr] at hd; contradiction
  have nd' : [a,d,b,r].Nodup := by simp [ne,ab,ar,db,dr,br]
  obtain ⟨u,v,hu,hv,uv⟩ := s.two h gt C (by rcases s.order with e|e|e|e <;> rw [e] <;> decide)
  have off (w : Mask n) (ok : s.ok C w) : ∀ l∈[a,d,b,r],w l=false := by
    obtain ⟨h1,h2,_⟩ := s.marks _ _ ok
    intro l mem
    apply Bool.eq_false_iff.mpr
    intro hl
    have := countZero _ _ h1 l hl
    have := countZero _ _ h2 l hl
    simp at mem
    rcases mem with rfl|rfl|rfl|rfl <;> simp [ha,hd,hb,hr,B] at *
  obtain ⟨l,q⟩ := spare _ _ _ _ nd' bound u v uv
    (fun m mem => (off u hu m mem).trans (off v hv m mem).symm)
  exact ⟨C,u,v,l,hu,hv,q⟩

def changed (w : Mask n) (j : Fin n) (v : Bool) : Mask n := fun i => if i=j then v else w i

theorem detach {t : W} {x y : Mask n} {j : Fin n} (hx : s.ok t x) (hy : s.ok t y)
    (diff : x j≠y j) (same : ∀ i,i≠j → x i=y i) :
    ∀ u w,s.ok u w → ∀ v,s.ok u (changed w j v) := by
  intro u w ok v
  by_cases eq : w j=v
  · have id : changed w j v=w := by funext l; simp [changed,← eq]; intro a; rw [a]
    rw [id]; exact ok
  have sq : square u t t u := by simp [square,weighs,Nat.add_comm]
  by_cases a : w j=x j
  · refine s.linear _ _ _ _ _ _ _ _ ok hy hx sq ?_
    intro i
    by_cases h : i=j
    · subst i
      simp only [changed,↓reduceIte]
      cases u1 : w j <;> cases u2 : x j <;> cases u3 : y j <;> cases v <;>
        simp [u1,u2,u3,weighs,bit] at *
    simp [changed,h,weighs,same _ h,Nat.add_comm]
  refine s.linear _ _ _ _ _ _ _ _ ok hx hy sq ?_
  intro i
  by_cases h : i=j
  · subst i
    simp only [changed,↓reduceIte]
    cases u1 : w j <;> cases u2 : x j <;> cases u3 : y j <;> cases v <;>
      simp [u1,u2,u3,weighs,bit] at *
  simp [changed,h,weighs,same _ h,Nat.add_comm]

variable {m : Nat}
def takeOut (j : Fin (m+1)) (w : Mask (m+1)) : Mask m :=
  fun i => w ((skip j).encode i).val

def putBack (j : Fin (m+1)) (w : Mask m) : Mask (m+1) :=
  fun i => if h : i=j then false else w ((skip j).decode ⟨i,h⟩)

theorem back (j : Fin (m+1)) (w : Mask m) : takeOut j (putBack j w)=w := by
  funext i
  simp [takeOut,putBack,((skip j).encode i).property,(skip j).decode_encode]

theorem taken (j : Fin (m+1)) (w : Mask (m+1)) : putBack j (takeOut j w)=changed w j false := by
  funext i
  by_cases h : i=j
  · simp [putBack,changed,h]
  simp [putBack,changed,h,takeOut,(skip j).encode_decode]

theorem removeCount (j : Fin (m+1)) (w : Mask m) (col : Mask (m+1)) :
    count (putBack j w) col=count w (takeOut j col) := by
  let f := fun i => ((skip j).encode i).val
  have nd : (j::(List.finRange m).map f).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,(List.nodup_finRange m).map _ ?_⟩
    · intro h
      obtain ⟨i,_,hi⟩ := List.mem_map.mp h
      exact ((skip j).encode i).property hi
    · intro a b ne h
      exact ne ((skip j).encode_injective (Subtype.ext h))
  have perm := (List.perm_ext_iff_of_nodup (List.nodup_finRange _) nd).mpr (fun i =>
    ⟨fun _ => by
      by_cases h : i=j
      · simp [h]
      exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨(skip j).decode ⟨i,h⟩,List.mem_finRange _,
        congrArg Subtype.val ((skip j).encode_decode _)⟩)),fun _ => List.mem_finRange i⟩)
  have mass := SelectedSums.permutation_mass (perm.map (fun i => if col i then bit (putBack j w i) else 0))
  have atF (i : Fin m) : putBack j w (f i)=w i := congrFun (back j w) i
  have off : putBack j w j=false := by simp [putBack]
  simp [List.map_map,Function.comp_def,off,atF,show bit false=0 from rfl] at mass
  exact mass

variable (q : Projection (m+1)) (j : Fin (m+1))
def free := ∀ u w,q.ok u w → ∀ v,q.ok u (changed w j v)

theorem empty (h : q.free j) : q.p j=O := by
  obtain ⟨w,ok⟩ := (q.truth B).mpr (by rcases q.order with e|e|e|e <;> rw [e] <;> decide)
  obtain ⟨a,_,c⟩ := q.marks _ _ (h B w ok true)
  obtain ⟨v,hv⟩ := (q.truth C).mpr (by rcases q.order with e|e|e|e <;> rw [e] <;> decide)
  have b := (q.marks _ _ (h C v hv true)).2.1
  exact Prod.ext (countZero _ _ a j (by simp [changed]))
    (Prod.ext (countZero _ _ b j (by simp [changed])) (countZero _ _ c j (by simp [changed])))

def trim (h : q.free j) : Projection m where
  bad := q.bad
  order := q.order
  p i := q.p ((skip j).encode i).val
  split := by
    intro g mem
    have off : g (q.p j)=false := by
      rw [q.empty j h]
      simp at mem
      rcases mem with rfl|rfl|rfl <;> rfl
    obtain ⟨a,b,ne,ha,hb⟩ := q.split g mem
    let x : {i // i≠j} := ⟨a,by intro e; subst a; rw [off] at ha; contradiction⟩
    let y : {i // i≠j} := ⟨b,by intro e; subst b; rw [off] at hb; contradiction⟩
    refine ⟨(skip j).decode x,(skip j).decode y,?_,?_,?_⟩
    · intro eq
      have := congrArg (skip j).encode eq
      rw [(skip j).encode_decode,(skip j).encode_decode] at this
      exact ne (congrArg Subtype.val this)
    · rw [(skip j).encode_decode]; exact ha
    · rw [(skip j).encode_decode]; exact hb
  ok t w := q.ok t (putBack j w)
  marks := by
    intro t w ok
    have a := q.marks t _ ok
    simp only [covers,removeCount] at a
    exact a
  truth := by
    intro t
    constructor
    · rintro ⟨w,ok⟩; exact (q.truth t).mp ⟨_,ok⟩
    intro neq
    obtain ⟨w,ok⟩ := (q.truth t).mpr neq
    exact ⟨takeOut j w,by rw [taken]; exact h _ _ ok false⟩
  linear := by
    intro x y z u a b c d first second third square weights
    refine q.linear _ _ _ _ _ _ _ _ first second third square ?_
    intro i
    unfold putBack
    split
    · rfl
    exact weights _

theorem oneB (bound : n≤4) (x y : Mask n) (hx : s.ok B x) (hy : s.ok B y) : x=y := by
  obtain ⟨a,d,ne,ha,hd⟩ := s.split Prod.fst (by simp)
  change (s.p a).1=true at ha
  change (s.p d).1=true at hd
  obtain ⟨⟨b,hb⟩,⟨c,hc⟩⟩ := s.needed
  have ab : a≠b := by intro e; subst b; rw [hb] at ha; contradiction
  have ac : a≠c := by intro e; subst c; rw [hc] at ha; contradiction
  have db : d≠b := by intro e; subst b; rw [hb] at hd; contradiction
  have dc : d≠c := by intro e; subst c; rw [hc] at hd; contradiction
  have bc : b≠c := by intro e; subst c; rw [hc] at hb; contradiction
  have nd : [a,d,b,c].Nodup := by simp [ne,ab,ac,db,dc,bc]
  have force (w : Mask n) (ok : s.ok B w) : w a=false ∧ w d=false ∧ w b=true ∧ w c=false := by
    obtain ⟨u,v,z⟩ := s.marks _ _ ok
    have e : w a=false := Bool.eq_false_iff.mpr (fun f => by have := countZero _ _ u a f; simp [ha] at this)
    have f : w d=false := Bool.eq_false_iff.mpr (fun f => by have := countZero _ _ u d f; simp [hd] at this)
    have g : w c=false := Bool.eq_false_iff.mpr (fun f => by have := countZero _ _ z c f; simp [hc,C] at this)
    exact ⟨e,f,by simpa [calcFour nd bound,e,f,g,hb,bit,B] using v,g⟩
  obtain ⟨u,v,l,r⟩ := force _ hx
  obtain ⟨u',v',l',r'⟩ := force _ hy
  funext i
  rcases exhaust nd bound i with rfl|rfl|rfl|rfl <;> simp_all

theorem atMostTwo {k : Nat} (h : q.free j) (u : q.uniform k) (bound : m≤4) : k≤2 := by
  have ne : B≠q.bad := by rcases q.order with e|e|e|e <;> rw [e] <;> decide
  obtain ⟨w,ok⟩ := (q.truth B).mpr ne
  obtain ⟨xs,nd,len,mem⟩ := u B ne
  have good (x : Mask (m+1)) (hx : q.ok B x) : (q.trim j h).ok B (takeOut j x) := by
    change q.ok B (putBack j (takeOut j x))
    rw [taken]
    exact h _ _ hx _
  rw [← len]
  apply nd.length_le_of_subset (l₂:=[changed w j false,changed w j true])
  intro x hx
  have eq := (q.trim j h).oneB bound _ _ (good x ((mem _).mp hx)) (good w ok)
  have f := congrArg (putBack j) eq
  rw [taken,taken] at f
  have g : x=changed w j (x j) := by
    funext i
    by_cases same : i=j
    · simp [changed,same]
    simpa [changed,same] using congrFun f i
  cases b : x j <;> rw [b] at g <;> simp [g]

theorem strictRows {k : Nat} (u : s.uniform k) (gt : 2≤k) : 6≤n := by
  by_cases bound : n≤5
  · obtain ⟨t,x,y,j,hx,hy,diff,same⟩ := s.sparsePair u gt bound
    cases n with
    | zero => exact Fin.elim0 j
    | succ m =>
      have h := s.detach hx hy diff same
      have small := s.atMostTwo j h u (by omega)
      have uniq : (s.trim j h).unique := by
        intro a b c hb hc
        have b' : s.ok a (putBack j b) := hb
        have c' : s.ok a (putBack j c) := hc
        obtain ⟨xs,nd,len,mem⟩ := u _ ((s.truth _).mp ⟨_,b'⟩)
        let d := changed (putBack j b) j true
        have sep (w : Mask m) : putBack j w≠d := by
          intro eq
          have := congrFun eq j
          simp [d,changed,putBack] at this
        apply Classical.byContradiction
        intro neq
        have be : putBack j b≠putBack j c := by
          intro e
          have := congrArg (takeOut j) e
          rw [back,back] at this
          contradiction
        have tr : [putBack j b,putBack j c,d].Nodup := by simp [sep,be]
        have sub : [putBack j b,putBack j c,d] ⊆ xs := by
          intro i hi
          apply (mem _).mpr
          simp at hi
          rcases hi with rfl|rfl|rfl
          · exact b'
          · exact c'
          · exact h _ _ b' true
        have lt := tr.length_le_of_subset sub
        simp at lt; omega
      have := (s.trim j h).exactRows uniq
      omega
  omega

/-- With no extra elements, extend every empty-demand tiling in one
way and exhibit an additional full-demand tiling outside this image. -/
theorem strictExtra {k : Nat} (u : s.uniform k) (only : ∀ t w,covers s.p t w → s.ok t w) : False := by
  obtain ⟨⟨b,hb⟩,⟨c,hc⟩⟩ := s.needed
  obtain ⟨bad,⟨a,ha⟩,⟨d,hd⟩⟩ := s.missing (s.noAll only)
  have nd := s.fork ha hb hc hd
  simp at nd
  obtain ⟨xs,ndx,len,mx⟩ := u O (by rw [bad]; decide)
  obtain ⟨ys,_,len',my⟩ := u F (by rw [bad]; decide)
  let f (w : Mask n) : Mask n := fun i => single a i || (single c i || w i)
  have off (w : Mask n) (h : w∈xs) : w a=false ∧ w c=false := by
    obtain ⟨x,_,z⟩ := s.marks _ _ ((mx w).mp h)
    exact ⟨Bool.eq_false_iff.mpr (fun e => by have := countZero _ _ x a e; simp [ha,AB] at this),
      Bool.eq_false_iff.mpr (fun e => by have := countZero _ _ z c e; simp [hc,C] at this)⟩
  have inside (w : Mask n) (h : w∈xs) : f w∈ys := by
    obtain ⟨e,g⟩ := off w h
    have q := join s.p C O c w hc g (s.marks _ _ ((mx w).mp h)) C (by simp [square,weighs,bit,C,O])
    exact (my _).mpr (only _ _ (join s.p AB C a _ ha (by simp [single,nd.1.2.1,e]) q F
      (by simp [square,weighs,bit,AB,C,F,O])))
  have ndm : (xs.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ ndx
    intro w v hw hv ne eq
    apply ne
    funext i
    by_cases h : i=a
    · subst i; exact (off w hw).1.trans (off v hv).1.symm
    by_cases g : i=c
    · subst i; exact (off w hw).2.trans (off v hv).2.symm
    simpa [f,single,h,g,show (i==a)=false from by simpa using h,show (i==c)=false from by simpa using g] using congrFun eq i
  let y : Mask n := fun i => single b i || single d i
  have hy : y∈ys := (my _).mpr (only _ _ (join s.p B AC b (single d) hb (by simp [single,nd.2.1.2])
    (by simp [covers,singleCount,hd]) F (by simp [square,weighs,bit,B,AC,F,O])))
  have more : (y::xs.map f).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,ndm⟩
    intro h
    obtain ⟨w,_,eq⟩ := List.mem_map.mp h
    have := congrFun eq a
    simp [f,y,single,nd.1.1,nd.1.2.2] at this
  have sub : y::xs.map f ⊆ ys := by
    intro w mem
    rcases List.mem_cons.mp mem with rfl|e
    · exact hy
    obtain ⟨v,h,rfl⟩ := List.mem_map.mp e
    exact inside v h
  have := more.length_le_of_subset sub
  simp [len,len'] at this
  omega

end Projection
end CoverTiles
