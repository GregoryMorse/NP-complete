import NPFormal.CSP.SequentialSlots
import NPFormal.CSP.TableEndpoints
import NPFormal.FinitePairCounts
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.OneHotTables
open FiniteDomainTables SequentialSlots PermutationMatrix GadgetSubstitution

def label {n : Nat} (i : Fin n) (j : Fin n) : Bool := j==i

theorem label_one {n : Nat} (i : Fin n) : ExactlyOne (label i) :=
  ⟨⟨i,by simp [label]⟩,fun a b x y => (beq_iff_eq.mp x).trans (beq_iff_eq.mp y).symm⟩

def selected {n : Nat} (w : Fin n → Bool) (one : ExactlyOne w) : Fin n :=
  (select (finEnumeration n) w one.1).val

theorem selected_true {n : Nat} (w : Fin n → Bool) (one : ExactlyOne w) :
    w (selected w one)=true := (select (finEnumeration n) w one.1).property

theorem bit_iff {n : Nat} (w : Fin n → Bool) (one : ExactlyOne w) (i : Fin n) :
    w i=true ↔ i=selected w one :=
  ⟨fun yes => one.2 i _ yes (selected_true w one),fun same => same.symm ▸ selected_true w one⟩

def oneHot (n : Nat) : WitnessEquiv (Fin n) {w : Fin n → Bool // ExactlyOne w} where
  encode i := ⟨label i,label_one i⟩
  decode w := selected w.val w.property
  decode_encode i := beq_iff_eq.mp (selected_true (label i) (label_one i))
  encode_decode w := by
    apply Subtype.ext
    funext i
    change label (selected w.val w.property) i=w.val i
    apply Bool.eq_iff_iff.mpr
    rw [label,beq_iff_eq,bit_iff w.val w.property]

abbrev lengths (p : Instance) (i : Fin p.n) : Nat := (p.domain i).length

def dimension (p : Instance) : Nat := size p.n (lengths p)

def position (p : Instance) (i : Fin p.n) (j : Fin (lengths p i)) : Fin (dimension p) :=
  index p.n (lengths p) i j

def view (p : Instance) := {w : Fin (dimension p) → Bool //
  ∀ i,ExactlyOne (fun j => w (position p i j))}

def indexWords (p : Instance) :
    WitnessEquiv ((i : Fin p.n) → Fin (lengths p i)) (view p) where
  encode c :=
    let payload := fun i => ((oneHot (lengths p i)).encode (c i)).val
    ⟨(assignments Bool p.n (lengths p)).encode payload,fun i => by
      have equals : (fun j => (assignments Bool p.n (lengths p)).encode payload (position p i j))=
          payload i := funext (read_encode Bool p.n (lengths p) payload i)
      rw [equals]
      exact label_one (c i)⟩
  decode w i := (oneHot (lengths p i)).decode ⟨fun j => w.val (position p i j),w.property i⟩
  decode_encode c := by
    funext i
    let payload := fun i => ((oneHot (lengths p i)).encode (c i)).val
    have path : (fun j => (assignments Bool p.n (lengths p)).encode payload (position p i j))=
        payload i := funext (read_encode Bool p.n (lengths p) payload i)
    let localWord : {w : Fin (lengths p i) → Bool // ExactlyOne w} :=
      ⟨fun j => (assignments Bool p.n (lengths p)).encode payload (position p i j),by
        rw [path]; exact label_one (c i)⟩
    have equal : localWord=(oneHot (lengths p i)).encode (c i) := Subtype.ext path
    change (oneHot (lengths p i)).decode localWord=c i
    rw [equal,(oneHot (lengths p i)).decode_encode]
  encode_decode w := by
    apply Subtype.ext
    let e := assignments Bool p.n (lengths p)
    have equal : (fun i => ((oneHot (lengths p i)).encode
        ((oneHot (lengths p i)).decode ⟨fun j => w.val (position p i j),w.property i⟩)).val)=e.decode w.val := by
      funext i j
      exact (congrFun (congrArg Subtype.val ((oneHot (lengths p i)).encode_decode
        ⟨fun j => w.val (position p i j),w.property i⟩)) j).trans
        (read_decode Bool p.n (lengths p) w.val i j).symm
    change e.encode _ = w.val
    rw [equal]
    exact e.encode_decode w.val

def words (p : Instance) : WitnessEquiv {w // InDomains p w} (view p) :=
  (labelCodes p).trans (indexWords p)

def indexLabel (p : Instance) (i : Fin p.n) (value : Nat) (present : value∈p.domain i) :
    Fin (lengths p i) := ⟨(p.domain i).idxOf value,List.idxOf_lt_length_of_mem present⟩

theorem read_label (p : Instance) (w : {w // InDomains p w}) (i : Fin p.n)
    (value : Nat) (present : value∈p.domain i) :
    ((words p).encode w).val (position p i (indexLabel p i value present))=(value==w.val i) := by
  let indices : (i : Fin p.n) → Fin (lengths p i) := (labelCodes p).encode w
  let assigned : (i : Fin p.n) → Fin (lengths p i) → Bool := fun i => label (indices i)
  change (assignments Bool p.n (lengths p)).encode assigned (position p i (indexLabel p i value present))=_
  have aligned := read_encode Bool p.n (lengths p) assigned i (indexLabel p i value present)
  change (assignments Bool p.n (lengths p)).encode assigned (position p i (indexLabel p i value present))=_
    at aligned
  rw [aligned]
  change (indexLabel p i value present == indices i)=(value==w.val i)
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro same
    have a : (p.domain i).get (indexLabel p i value present)=value :=
      List.getElem_idxOf (indexLabel p i value present).isLt
    have b : (p.domain i).get (indices i)=w.val i := List.getElem_idxOf (indices i).isLt
    exact a.symm.trans ((congrArg (p.domain i).get same).trans b)
  · intro same
    apply Fin.ext
    change (p.domain i).idxOf value=(p.domain i).idxOf (w.val i)
    rw [same]

def domainRows (p : Instance) (i : Fin p.n) : Formula (Fin (dimension p)) :=
  oneRows (lengths p i) (position p i)

def baseRows (p : Instance) : Formula (Fin (dimension p)) :=
  (List.finRange p.n).flatMap (domainRows p)

theorem base_valid (p : Instance) (w : Fin (dimension p) → Bool) :
    evaluate .cnf (baseRows p) w=true ↔ ∀ i,ExactlyOne (fun j => w (position p i j)) := by
  have grouped : evaluate .cnf (baseRows p) w=true ↔ ∀ i,evaluate .cnf (domainRows p i) w=true := by
    simp only [baseRows,evaluate,List.all_flatMap,List.all_eq_true,List.mem_finRange,true_implies]
  rw [grouped]
  exact forall_congr' (fun i => oneRows_semantics (lengths p i) (position p i) w)

theorem domain_cost (p : Instance) (i : Fin p.n) :
    (domainRows p i).length=1+(lengths p i)*(lengths p i-1)/2 ∧
    ((domainRows p i).map List.length).sum=lengths p i+(lengths p i)*(lengths p i-1) := by
  simp only [domainRows,oneRows,List.length_cons,List.length_map,List.length_finRange,
    FinitePairCounts.pairs_length,List.map_cons,List.map_map,Function.comp_def,List.length_cons,
    List.length_nil,List.sum_cons,List.map_const',List.sum_replicate_nat,FinitePairCounts.pairs_double]
  have h := FinitePairCounts.pairs_double (lengths p i)
  omega

end NPFormal.OneHotTables
