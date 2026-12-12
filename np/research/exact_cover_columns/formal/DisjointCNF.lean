import NPFormal.FiniteCNF
import NPFormal.PrivateLayout

/- Conjoin CNFs on contiguous disjoint intervals of variables. -/

namespace NPFormal.DisjointCNF

open GadgetSubstitution

abbrev Models {n : Nat} (rows : Formula (Fin n)) :=
  {w : Fin n → Bool // evaluate .cnf rows w = true}

def rename {V W : Type} (f : V → W) (rows : Formula V) : Formula W :=
  substitute (fun i => ⟨f i, true⟩) rows

theorem rename_eval {V W : Type} (f : V → W) (rows : Formula V) (w : W → Bool) :
    evaluate .cnf (rename f rows) w = evaluate .cnf rows (fun i => w (f i)) := by
  rw [rename, evaluate_substitute]
  rfl

def join {n m : Nat} (a : Formula (Fin n)) (b : Formula (Fin m)) : Formula (Fin (n+m)) :=
  rename (Fin.castAdd m) a ++ rename (Fin.natAdd n) b

theorem join_eval {n m : Nat} (a : Formula (Fin n)) (b : Formula (Fin m))
    (w : Fin (n+m) → Bool) :
    evaluate .cnf (join a b) w =
      (evaluate .cnf a (fun i => w (i.castAdd m)) &&
        evaluate .cnf b (fun j => w (j.natAdd n))) := by
  have appendEval (p q : Formula (Fin (n+m))) :
      evaluate .cnf (p ++ q) w = (evaluate .cnf p w && evaluate .cnf q w) := by
    simp only [evaluate, List.all_append]
  rw [join, appendEval, rename_eval, rename_eval]

theorem join_lengths {n m : Nat} (a : Formula (Fin n)) (b : Formula (Fin m)) :
    (join a b).map List.length = a.map List.length ++ b.map List.length := by
  have renameLengths {V W : Type} (f : V → W) (rows : Formula V) :
      (rename f rows).map List.length = rows.map List.length :=
    (substitution_sizes _ _).2
  simp [join, List.map_append, renameLengths]

def witnessJoin {n m : Nat} (a : Formula (Fin n)) (b : Formula (Fin m)) :
    WitnessEquiv (Models a × Models b) (Models (join a b)) where
  encode p := ⟨(PrivateLayout.join n m Bool).encode (p.1.val, p.2.val), by
    change evaluate .cnf (join a b) (Fin.addCases p.1.val p.2.val) = true
    rw [join_eval]
    have left : (fun i => Fin.addCases p.1.val p.2.val (Fin.castAdd m i)) = p.1.val := by
      funext i
      simp
    have right : (fun i => Fin.addCases p.1.val p.2.val (Fin.natAdd n i)) = p.2.val := by
      funext i
      simp
    rw [left, right, p.1.property, p.2.property]
    rfl⟩
  decode w :=
    have accepted := w.property
    have sides : evaluate .cnf a (fun i => w.val (i.castAdd m)) = true ∧
        evaluate .cnf b (fun i => w.val (i.natAdd n)) = true := by
      simpa only [join_eval, Bool.and_eq_true_iff] using accepted
    (⟨fun i => w.val (i.castAdd m), sides.1⟩, ⟨fun i => w.val (i.natAdd n), sides.2⟩)
  decode_encode p := by
    have inverse := (PrivateLayout.join n m Bool).decode_encode (p.1.val, p.2.val)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst inverse)) (Subtype.ext (congrArg Prod.snd inverse))
  encode_decode w := Subtype.ext ((PrivateLayout.join n m Bool).encode_decode w.val)

theorem encode_left {n m : Nat} (a : Formula (Fin n)) (b : Formula (Fin m))
    (p : Models a × Models b) (i : Fin n) : ((witnessJoin a b).encode p).val (i.castAdd m) = p.1.val i := by
  exact Fin.addCases_left (motive := fun _ : Fin (n+m) => Bool) i

theorem encode_right {n m : Nat} (a : Formula (Fin n)) (b : Formula (Fin m))
    (p : Models a × Models b) (i : Fin m) : ((witnessJoin a b).encode p).val (i.natAdd n) = p.2.val i := by
  exact Fin.addCases_right (motive := fun _ : Fin (n+m) => Bool) i

end NPFormal.DisjointCNF
