module

@[expose] public section

namespace ZC
/-- A machine is a table of rows `(code on 0, code on 1)`, start state 0, and a
beep state. A transition code is `0` (undefined: the machine halts) or
`1 + w + 2*d + 4*q'`: write `w`, move right if `d = 1` and left if `d = 0`, then go to
state `q'`. A state past the end of the table also halts. -/
structure TM where
  table : List (Nat × Nat)
  beep  : Nat
/-- Configuration: state, tape (`true` = 1), head position. -/
structure Conf where
  q    : Nat
  tape : Int → Bool
  head : Int
/-- One step; `none` means the machine has halted. -/
def TM.step (M : TM) (c : Conf) : Option Conf :=
  match M.table[c.q]? with
  | none => none
  | some (c0, c1) =>
    let code := if c.tape c.head then c1 else c0
    if code = 0 then none
    else
      let x := code - 1
      some { q := x / 4
             tape := fun i => if i = c.head then decide (x % 2 = 1) else c.tape i
             head := if (x / 2) % 2 = 1 then c.head + 1 else c.head - 1 }
/-- Configuration after `k` steps from the blank tape (`none` once halted). -/
def TM.conf (M : TM) : Nat → Option Conf
  | 0 => some ⟨0, fun _ => false, 0⟩
  | k + 1 => (M.conf k).bind M.step
/-- The machine halts: some step from the blank tape finds no transition. -/
def Halts (M : TM) : Prop := ∃ k, M.conf k = none
/-- The machine is in its beep state at only finitely many times. -/
def Quasihalts (M : TM) : Prop :=
  ∃ N, ∀ k, N ≤ k → ∀ c, M.conf k = some c → c.q ≠ M.beep
/-- Beep transition instead of beep state: the machine is in state `q` reading `b` (about to run that
instruction) at only finitely many times. -/
def QuasihaltsAt (M : TM) (q : Nat) (b : Bool) : Prop :=
  ∃ N, ∀ k, N ≤ k → ∀ c, M.conf k = some c → ¬ (c.q = q ∧ c.tape c.head = b)
/-- `p` is prime (core Lean has no `Nat.Prime`). -/
def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d < p → 2 ≤ d → p % d ≠ 0
/-- There are infinitely many Mersenne primes `2 ^ p - 1`. -/
def MersennePrimes : Prop := ∀ n, ∃ p, n ≤ p ∧ IsPrime (2 ^ p - 1)
/-- Decimal digits of `x`, least significant first (`[]` for `0`), with fuel `f`. -/
def digitsF : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, x => if x = 0 then [] else x % 10 :: digitsF f (x / 10)
/-- Decimal digits of `x`, least significant first (fuel `x` suffices, as `x / 10 < x`). -/
def digits (x : Nat) : List Nat := digitsF x x
/-- The number with decimal digits `ds`, least significant first. -/
def ofDigits : List Nat → Nat
  | [] => 0
  | d :: ds => d + 10 * ofDigits ds
/-- One reverse-and-add step: `x + rev x`. -/
def revAdd (x : Nat) : Nat := x + ofDigits (digits x).reverse
/-- `x` after `n` reverse-and-add steps. -/
def revAddIter : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => revAddIter n (revAdd x)
/-- 196 is a Lychrel number: no number on its reverse-and-add trajectory (196 itself included)
is a palindrome. -/
def Lychrel196 : Prop := ∀ n, digits (revAddIter n 196) ≠ (digits (revAddIter n 196)).reverse
/-- `n` is a perfect square. -/
def IsSquare (n : Nat) : Prop := ∃ r, r * r = n
/-- No perfect cuboid exists: no positive integers `a, b, c` make the face diagonals
`a² + b²`, `a² + c²`, `b² + c²` and the space diagonal `a² + b² + c²` all perfect squares. -/
def NoPerfectCuboid : Prop :=
  ∀ a b c, 0 < a → 0 < b → 0 < c →
    ¬ (IsSquare (a * a + b * b) ∧ IsSquare (a * a + c * c) ∧ IsSquare (b * b + c * c) ∧
      IsSquare (a * a + b * b + c * c))
/-- `0^k + 1^k + ⋯ + (m - 1)^k` (for `k ≥ 1` the sum `1^k + ⋯ + (m - 1)^k`). -/
def powSum : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, k => powSum m k + m ^ k
/-- The Erdős–Moser conjecture, for exponents `k ≥ 2`: `1^k + 2^k + ⋯ + (m - 1)^k = m^k` has no
solution (the only solution with `k ≥ 1` is `1 + 2 = 3`). -/
def ErdosMoser : Prop :=
  ∀ m k, 0 < m → 2 ≤ k → powSum m k ≠ m ^ k
/-- The Erdős–Straus conjecture: for every `n ≥ 2`, `4 / n = 1 / x + 1 / y + 1 / z` for some
positive integers `x, y, z` (with the denominators cleared). -/
def ErdosStraus : Prop :=
  ∀ n, 2 ≤ n → ∃ x y z, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = n * (y * z + x * z + x * y)
/-- The agreement of two `±1` rows (`true` / `false` for the two signs): the number of equal
entries minus the number of different ones, i.e. their dot product. -/
def agree : List Bool → List Bool → Int
  | a :: s, b :: t => (if a = b then 1 else -1) + agree s t
  | _, _ => 0
/-- An `n × n` Hadamard matrix, given by its rows: pairwise orthogonal `±1` rows. -/
def IsHadamard (n : Nat) (M : List (List Bool)) : Prop :=
  M.length = n ∧ (∀ r ∈ M, r.length = n) ∧ M.Pairwise fun r s => agree r s = 0
/-- The Hadamard conjecture: every order `4k` (`k ≥ 1`) has a Hadamard matrix. -/
def Hadamard : Prop := ∀ k, ∃ M, IsHadamard (4 * (k + 1)) M
/-- Beal's conjecture: `A^x + B^y = C^z` with `x, y, z ≥ 3` forces a common factor of `A` and `B`
(and then of `C`). `A, B ≥ 2`: with `A = 1` or `B = 1` the equation `1 + B^y = C^z` has no
solution with `y, z ≥ 3` (Mihăilescu's theorem, not used here), so this is the conjecture. -/
def Beal : Prop :=
  ∀ A B C x y z, 2 ≤ A → 2 ≤ B → 3 ≤ x → 3 ≤ y → 3 ≤ z → A ^ x + B ^ y = C ^ z → Nat.gcd A B ≠ 1
/-- A tree on the vertices `0, …, n - 1`, as a parent array: every vertex `i ≥ 1` is joined to its
parent `p i < i`. Every tree on `n` vertices is one of these after renumbering its vertices (in
breadth-first order from any root, say). -/
def IsTree (n : Nat) (p : Nat → Nat) : Prop := ∀ i, 0 < i → i < n → p i < i
/-- A graceful labeling `L` of that tree: distinct labels `L i < n`, and distinct edge labels
`|L i - L (p i)|` over its `n - 1` edges `{i, p i}`. -/
def IsGraceful (n : Nat) (p L : Nat → Nat) : Prop :=
  (∀ i, i < n → L i < n) ∧ (∀ i j, i < n → j < n → L i = L j → i = j) ∧
  ∀ i j, 0 < i → i < n → 0 < j → j < n →
    max (L i) (L (p i)) - min (L i) (L (p i)) = max (L j) (L (p j)) - min (L j) (L (p j)) → i = j
/-- The graceful tree conjecture (Ringel–Kotzig): every tree has a graceful labeling. -/
def Graceful : Prop := ∀ n p, IsTree n p → ∃ L, IsGraceful n p L
instance (p : Nat) : Decidable (IsPrime p) :=
  inferInstanceAs (Decidable (2 ≤ p ∧ ∀ d, d < p → 2 ≤ d → p % d ≠ 0))
/-- The primes below `n`, in increasing order. -/
def primesBelow (n : Nat) : List Nat := (List.range n).filter fun p => decide (IsPrime p)
/-- `|a - b|`. -/
def absDiff (a b : Nat) : Nat := a - b + (b - a)
/-- The absolute differences of consecutive entries. -/
def diffs : List Nat → List Nat
  | a :: b :: t => absDiff b a :: diffs (b :: t)
  | _ => []
/-- The `k`-th difference row of `l` (row `0` is `l`). -/
def diffRow (l : List Nat) : Nat → List Nat
  | 0 => l
  | k + 1 => diffs (diffRow l k)
/-- Gilbreath's conjecture: every difference row of the primes after the first starts with `1`.
Row `k` of the primes below `n` is the start of row `k` of all the primes. -/
def Gilbreath : Prop :=
  ∀ n k, 1 ≤ k → k < (primesBelow n).length → (diffRow (primesBelow n) k).head? = some 1
/-- The binomial coefficient `C(n, k)`, by Pascal's rule (core Lean has no `Nat.choose`). -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)
/-- Singmaster's conjecture: the number of times a value `a ≥ 2` occurs in Pascal's triangle is
bounded. Some `B` bounds every list of distinct positions `(n, k)`, `k ≤ n`, that hold `a`. -/
def Singmaster : Prop :=
  ∃ B, ∀ a, 2 ≤ a → ∀ S : List (Nat × Nat), S.Nodup →
    (∀ p ∈ S, p.2 ≤ p.1 ∧ choose p.1 p.2 = a) → S.length ≤ B
/-- The state `k` steps from the blank tape (`none` once halted). -/
def TM.stateAt (M : TM) (k : Nat) : Option Nat := (M.conf k).map (·.q)
/-- The number of times strictly between `i` and `j` at which the machine is in its beep state. -/
def TM.beepsBetween (M : TM) (i j : Nat) : Nat :=
  ((List.range (j - i - 1)).filter fun t => M.stateAt (i + 1 + t) == some M.beep).length
/-- BBBB: a machine with a beep state and a boop state outputs, at each boop, the number of beeps
since the previous boop. It pseudoquasihalts iff some output recurs forever: arbitrarily late
there are consecutive boops with exactly `v` beeps between them. -/
def Pseudoquasihalts (M : TM) (boop : Nat) : Prop :=
  ∃ v, ∀ N, ∃ i j, N ≤ i ∧ i < j ∧ M.stateAt i = some boop ∧ M.stateAt j = some boop ∧
    (∀ k, i < k → k < j → M.stateAt k ≠ some boop) ∧ M.beepsBetween i j = v
/-- The instruction about to run `k` steps from the blank tape: its state and the symbol read
(`none` once halted). -/
def TM.instrAt (M : TM) (k : Nat) : Option (Nat × Bool) := (M.conf k).map fun c => (c.q, c.tape c.head)
/-- BBBB with a beep transition and a boop transition, each an instruction `(state, symbol read)`:
at each boop the machine outputs the number of beeps since the previous boop, and it
pseudoquasihalts iff some output recurs forever. -/
def PseudoquasihaltsAt (M : TM) (beep boop : Nat × Bool) : Prop :=
  ∃ v, ∀ N, ∃ i j, N ≤ i ∧ i < j ∧ M.instrAt i = some boop ∧ M.instrAt j = some boop ∧
    (∀ k, i < k → k < j → M.instrAt k ≠ some boop) ∧
    ((List.range (j - i - 1)).filter fun t => M.instrAt (i + 1 + t) == some beep).length = v
open Classical in
/-- The radical of `n`: the product of the distinct primes dividing it. -/
noncomputable def rad (n : Nat) : Nat :=
  ((List.range (n + 1)).map fun p => if IsPrime p ∧ n % p = 0 then p else 1).foldl (· * ·) 1
/-- The abc conjecture: for every `ε = 1 / n` only finitely many coprime `a + b = c` have
`c > rad(abc)^(1 + ε)`, that is `c^n > rad(abc)^(n + 1)`; only finitely many, as a bound on `c`. -/
def ABC : Prop :=
  ∀ n, 1 ≤ n → ∃ C, ∀ a b, 1 ≤ a → 1 ≤ b → Nat.gcd a b = 1 →
    rad (a * b * (a + b)) ^ (n + 1) < (a + b) ^ n → a + b ≤ C
/-- There are infinitely many twin primes. -/
def TwinPrimes : Prop := ∀ n, ∃ p, n ≤ p ∧ IsPrime p ∧ IsPrime (p + 2)
/-- The Collatz map: `v / 2` for even `v`, `3 v + 1` for odd `v`. -/
def collatzStep (v : Nat) : Nat := if v % 2 = 0 then v / 2 else 3 * v + 1
/-- The Collatz conjecture: iterating the map from any positive integer reaches 1
(`Nat.repeat f k v` is `f` applied `k` times to `v`). -/
def Collatz : Prop := ∀ n, 1 ≤ n → ∃ k, Nat.repeat collatzStep k n = 1
def mersenneMachineRows0 : List (Nat × Nat) := [(8,35),(30,8),(23,15),(19,16),(24,20),(26,4),(29,26),(11,30),(0,39),(41,49),(77,0),(73,49),(53,50),(60,54),(61,67),(59,62),(71,68),(48,72),(77,74),(8,82),(88,82),(35,88)]
/-- `machines/mersenne_native.txt` (22 states, beep state 10, SHA-256 of the
standard text 27d040128694474b8138c9e973889d9ca69db40fdd3b90ea355d699cd0c9d0af). Row q is (code on 0, code on 1). -/
def mersenneMachineTable : List (Nat × Nat) :=
  mersenneMachineRows0
/-- mersenne_native as a machine with its designated beep state. -/
def mersenneMachine : TM := ⟨mersenneMachineTable, 10⟩
def lychrelMachineRows0 : List (Nat × Nat) := [(536,48),(535,198),(557,206),(211,216),(0,216),(219,224),(247,252),(256,191),(312,196),(360,226),(376,522),(259,188),(287,256),(388,310),(488,314),(492,318),(504,322),(512,326),(516,330),(528,334),(532,338),(264,342),(268,346),(272,350),(276,358),(364,406),(367,372),(280,376),(379,548),(383,144),(284,387),(391,396)]
def lychrelMachineRows1 : List (Nat × Nat) := [(1,518),(47,398),(403,406),(411,416),(292,418),(296,422),(425,432),(435,440),(287,444),(447,452),(447,444),(455,460),(463,468),(463,460),(300,543),(304,36),(308,236),(5,6),(241,242),(9,10),(80,20),(15,51),(481,24),(23,24),(517,38),(487,492),(237,235),(237,242),(479,202),(493,28),(27,28),(544,176)]
def lychrelMachineRows2 : List (Nat × Nat) := [(68,28),(92,0),(96,0),(100,0),(112,0),(124,0),(52,0),(148,172),(152,0),(120,0),(168,0),(176,0),(36,0),(40,66),(355,62),(355,512),(355,70),(355,74),(355,78),(355,82),(355,86),(355,90),(355,94),(355,58),(97,356),(44,201),(103,104),(111,506),(514,514),(56,403),(188,432),(506,124)]
def lychrelMachineRows3 : List (Nat × Nat) := [(60,116),(518,522),(526,530),(133,134),(3,4),(137,138),(538,144),(143,144),(149,146),(543,146),(548,552),(155,156),(554,160),(159,160),(163,164),(192,168),(167,475),(180,184),(175,176),(196,180),(179,507),(105,106),(197,470),(24,562),(37,0),(64,364),(48,557),(41,0),(125,126),(72,32),(469,198),(76,32)]
def lychrelMachineRows4 : List (Nat × Nat) := [(84,470),(129,230),(497,504),(116,497),(88,498),(15,474),(134,0),(547,120),(562,160),(431,0),(146,0),(480,10),(201,54)]
/-- `machines/lychrel196_native.txt` (141 states, no beep state, SHA-256 of the
standard text bd8869a792b9584d3d3163bc20373f3f300acc7b60f1af72853e16e7f5ababdf). Row q is (code on 0, code on 1). -/
def lychrelMachineTable : List (Nat × Nat) :=
  lychrelMachineRows0 ++
  lychrelMachineRows1 ++
  lychrelMachineRows2 ++
  lychrelMachineRows3 ++
  lychrelMachineRows4
/-- lychrel196_native as a machine (its beep field is unused). -/
def lychrelMachine : TM := ⟨lychrelMachineTable, 141⟩
def cuboidMachineRows0 : List (Nat × Nat) := [(187,135),(189,54),(384,190),(309,414),(207,22),(0,0),(0,210),(0,214),(0,222),(0,226),(0,230),(0,130),(207,240),(9,242),(245,314),(251,255),(83,259),(123,208),(261,266),(121,260),(276,272),(301,282),(0,292),(411,294),(0,299),(0,408),(305,310),(316,320),(324,437),(326,93),(330,336),(337,336)]
def cuboidMachineRows1 : List (Nat × Nat) := [(207,342),(347,136),(349,438),(353,358),(364,364),(367,367),(372,372),(375,375),(380,380),(347,347),(384,384),(387,387),(392,392),(395,395),(148,80),(5,10),(105,26),(105,398),(305,402),(405,52),(309,30),(207,434),(105,34),(305,38),(207,42),(309,326),(305,46),(51,52),(57,194),(0,58),(189,63),(63,63)]
def cuboidMachineRows2 : List (Nat × Nat) := [(0,51),(415,420),(73,74),(271,84),(0,432),(0,88),(1,2),(0,92),(0,324),(294,94),(0,104),(340,302),(187,306),(309,106),(411,116),(112,100),(424,282),(73,234),(0,122),(127,128),(129,428),(189,198),(172,172),(431,142),(436,142),(141,142),(152,152),(156,156),(160,160),(164,164),(168,168),(176,176)]
def cuboidMachineRows3 : List (Nat × Nat) := [(180,180),(184,184),(64,64),(13,14),(17,18),(53,4),(0,112),(71,202),(79,288),(119,120),(335,263),(67,280),(52,218),(137,138)]
/-- `machines/perfectcuboid_native.txt` (110 states, no beep state, SHA-256 of the
standard text b4ec1fd86c104441148eccdf0e7af6fe3ea406650d4a970719606498aa5167ec). Row q is (code on 0, code on 1). -/
def cuboidMachineTable : List (Nat × Nat) :=
  cuboidMachineRows0 ++
  cuboidMachineRows1 ++
  cuboidMachineRows2 ++
  cuboidMachineRows3
/-- perfectcuboid_native as a machine (its beep field is unused). -/
def cuboidMachine : TM := ⟨cuboidMachineTable, 110⟩
def erdosMoserMachineRows0 : List (Nat × Nat) := [(220,230),(223,228),(19,234),(239,244),(213,248),(251,240),(255,260),(263,268),(271,264),(274,280),(145,282),(15,286),(290,294),(297,302),(57,230),(307,312),(313,318),(324,378),(327,188),(331,334),(337,344),(347,352),(355,92),(331,358),(139,144),(362,368),(111,362),(151,290),(113,369),(331,117),(375,215),(99,384)]
def erdosMoserMachineRows1 : List (Nat × Nat) := [(383,384),(387,136),(99,124),(391,100),(396,42),(399,113),(403,408),(411,416),(155,418),(421,426),(431,404),(435,399),(439,408),(443,184),(448,76),(179,450),(453,458),(343,462),(465,470),(445,474),(0,478),(481,57),(16,148),(485,8),(7,8),(9,7),(41,10),(72,24),(15,27),(19,31),(294,24),(490,28)]
def erdosMoserMachineRows2 : List (Nat × Nat) := [(27,28),(76,36),(31,32),(35,280),(54,66),(39,40),(69,488),(45,46),(361,214),(49,50),(53,248),(53,54),(317,64),(63,64),(79,40),(65,66),(32,152),(334,76),(95,96),(77,78),(493,200),(83,84),(183,338),(490,490),(230,92),(371,244),(105,106),(103,104),(117,91),(123,368),(205,70),(131,136)]
def erdosMoserMachineRows3 : List (Nat × Nat) := [(466,136),(2,144),(500,156),(426,175),(188,172),(155,159),(454,160),(159,160),(161,162),(165,501),(165,166),(70,172),(450,179),(179,75),(146,184),(176,206),(189,190),(162,194),(197,194),(201,198),(166,202),(197,232),(209,308),(205,210),(139,52),(1,453),(46,494),(85,86),(51,52),(125,126)]
/-- `machines/erdosmoser_native.txt` (126 states, no beep state, SHA-256 of the
standard text 3a1ca2baa5d53087d298a1ac4be015bc8bc7403c8891525973c6109349d69404). Row q is (code on 0, code on 1). -/
def erdosMoserMachineTable : List (Nat × Nat) :=
  erdosMoserMachineRows0 ++
  erdosMoserMachineRows1 ++
  erdosMoserMachineRows2 ++
  erdosMoserMachineRows3
/-- erdosmoser_native as a machine (its beep field is unused). -/
def erdosMoserMachine : TM := ⟨erdosMoserMachineTable, 126⟩
def erdosStrausMachineRows0 : List (Nat × Nat) := [(327,532),(329,334),(25,340),(343,348),(21,18),(349,354),(357,362),(367,372),(375,379),(41,383),(122,386),(706,390),(395,399),(403,88),(41,408),(409,414),(350,154),(75,92),(420,76),(423,493),(425,430),(71,56),(103,72),(433,440),(443,446),(702,96),(374,66),(113,104),(128,450),(42,314),(154,42),(455,328)]
def erdosStrausMachineRows1 : List (Nat × Nat) := [(141,460),(463,468),(469,526),(474,480),(481,480),(173,486),(65,418),(489,494),(499,504),(505,512),(515,520),(179,522),(193,424),(189,536),(539,536),(541,276),(545,550),(505,556),(197,560),(561,566),(571,576),(725,579),(0,583),(0,587),(0,591),(0,596),(599,603),(605,610),(454,398),(733,614),(619,624),(627,632)]
def erdosStrausMachineRows2 : List (Nat × Nat) := [(17,297),(503,572),(269,635),(269,610),(639,644),(647,596),(651,506),(571,656),(301,660),(661,666),(241,672),(486,308),(675,680),(102,682),(117,542),(687,692),(205,588),(314,128),(339,6),(5,6),(11,15),(257,16),(15,16),(88,22),(191,696),(699,26),(25,26),(149,32),(32,32),(56,213),(589,589),(213,213)]
def erdosStrausMachineRows3 : List (Nat × Nat) := [(45,42),(399,46),(55,245),(245,245),(55,60),(59,413),(704,62),(61,62),(699,80),(430,525),(707,82),(81,82),(109,110),(95,97),(310,598),(97,98),(113,114),(656,132),(131,135),(694,136),(135,136),(531,138),(211,142),(147,148),(303,580),(153,302),(504,158),(157,158),(537,164),(163,164),(281,282),(168,722)]
def erdosStrausMachineRows4 : List (Nat × Nat) := [(589,172),(171,172),(711,174),(137,138),(3,183),(187,188),(149,188),(715,720),(619,194),(193,194),(560,172),(203,204),(475,206),(205,206),(264,292),(287,15),(479,219),(287,223),(324,227),(729,232),(279,280),(445,215),(235,235),(603,238),(237,238),(721,246),(199,264),(509,255),(341,256),(255,256),(267,267),(299,268)]
def erdosStrausMachineRows5 : List (Nat × Nat) := [(276,190),(297,280),(287,166),(287,288),(291,661),(639,294),(293,294),(217,706),(709,308),(307,308),(313,310),(442,320),(319,320),(138,333),(31,168),(106,434),(92,242),(309,180),(187,324),(642,319),(249,250),(37,38),(33,34),(49,50)]
/-- `machines/erdosstraus_native.txt` (184 states, no beep state, SHA-256 of the
standard text 29562a78e19211ce3c2e4aa6ea4567839deed99a8830eeb8c0918a23b1b986a2). Row q is (code on 0, code on 1). -/
def erdosStrausMachineTable : List (Nat × Nat) :=
  erdosStrausMachineRows0 ++
  erdosStrausMachineRows1 ++
  erdosStrausMachineRows2 ++
  erdosStrausMachineRows3 ++
  erdosStrausMachineRows4 ++
  erdosStrausMachineRows5
/-- erdosstraus_native as a machine (its beep field is unused). -/
def erdosStrausMachine : TM := ⟨erdosStrausMachineTable, 184⟩
def hadamardMachineRows0 : List (Nat × Nat) := [(271,460),(341,346),(203,350),(27,32),(436,356),(359,364),(267,372),(195,376),(371,256),(379,56),(383,380),(575,388),(39,392),(311,396),(399,404),(408,484),(105,420),(409,414),(299,424),(349,428),(407,432),(431,436),(437,444),(151,448),(451,456),(559,464),(218,468),(626,128),(251,472),(107,112),(115,120),(618,124)]
def hadamardMachineRows1 : List (Nat × Nat) := [(475,438),(271,479),(487,492),(493,498),(503,508),(142,4),(167,512),(148,172),(515,520),(519,528),(333,524),(179,479),(487,180),(528,276),(260,338),(532,234),(536,20),(537,542),(35,78),(213,548),(313,314),(313,0),(549,554),(449,560),(233,564),(530,256),(190,168),(565,570),(381,576),(229,580),(583,228),(39,36)]
def hadamardMachineRows2 : List (Nat × Nat) := [(192,368),(585,590),(327,652),(184,328),(596,596),(600,600),(604,604),(607,611),(289,492),(613,618),(301,624),(17,210),(625,630),(209,636),(584,658),(331,332),(331,331),(639,272),(639,644),(185,185),(645,646),(51,6),(5,6),(9,10),(31,23),(345,260),(23,24),(414,414),(27,28),(31,32),(43,44),(515,48)]
def hadamardMachineRows3 : List (Nat × Nat) := [(43,51),(51,52),(60,60),(589,260),(59,60),(67,68),(435,70),(69,70),(83,92),(96,92),(100,92),(83,84),(87,88),(129,130),(75,80),(95,96),(120,104),(99,100),(95,124),(99,128),(626,124),(618,128),(135,90),(175,175),(139,139),(309,64),(63,64),(155,142),(141,142),(421,148),(147,148),(171,172)]
def hadamardMachineRows4 : List (Nat × Nat) := [(152,156),(163,164),(655,656),(188,565),(196,230),(492,435),(11,198),(197,198),(542,301),(567,218),(217,218),(223,224),(227,559),(115,238),(237,238),(243,244),(247,575),(88,248),(27,262),(261,262),(280,280),(284,284),(288,288),(289,287),(287,287),(75,294),(293,294),(633,533),(55,306),(305,306),(533,302),(77,664)]
def hadamardMachineRows5 : List (Nat × Nat) := [(667,668),(237,334),(15,16),(159,160),(205,206),(319,320),(323,324)]
/-- `machines/hadamard_native.txt` (167 states, no beep state, SHA-256 of the
standard text 838fb68b083923312f811b12c2afc8090f936d9b2a4550700926d193b26a4a34). Row q is (code on 0, code on 1). -/
def hadamardMachineTable : List (Nat × Nat) :=
  hadamardMachineRows0 ++
  hadamardMachineRows1 ++
  hadamardMachineRows2 ++
  hadamardMachineRows3 ++
  hadamardMachineRows4 ++
  hadamardMachineRows5
/-- hadamard_native as a machine (its beep field is unused). -/
def hadamardMachine : TM := ⟨hadamardMachineTable, 167⟩
def bealMachineRows0 : List (Nat × Nat) := [(432,347),(435,440),(444,308),(447,212),(452,329),(311,312),(53,456),(458,86),(461,462),(41,38),(465,466),(51,470),(233,476),(477,478),(105,102),(481,482),(487,492),(493,494),(497,502),(85,508),(511,516),(517,322),(523,528),(567,174),(403,530),(61,58),(111,534),(117,540),(543,548),(550,554),(445,445),(371,371)]
def bealMachineRows1 : List (Nat × Nat) := [(177,182),(557,182),(293,0),(293,562),(567,304),(458,570),(575,579),(157,582),(255,644),(587,591),(593,598),(97,94),(129,130),(133,602),(189,186),(93,606),(571,612),(597,614),(441,618),(441,442),(623,628),(411,632),(411,636),(241,636),(863,228),(791,640),(646,228),(623,652),(654,646),(658,662),(666,196),(655,168)]
def bealMachineRows2 : List (Nat × Nat) := [(671,278),(283,674),(261,266),(679,684),(17,685),(258,690),(285,696),(698,8),(702,142),(706,142),(706,212),(11,148),(0,24),(376,712),(715,720),(582,722),(86,726),(277,732),(733,734),(737,738),(343,742),(349,4),(747,752),(754,272),(757,762),(361,358),(765,766),(372,68),(771,776),(643,780),(781,786),(795,800)]
def bealMachineRows3 : List (Nat × Nat) := [(391,802),(451,808),(811,816),(817,822),(827,404),(596,808),(827,220),(181,596),(567,672),(587,792),(197,830),(256,260),(833,8),(7,8),(15,206),(20,126),(24,396),(27,461),(0,150),(37,34),(45,42),(839,46),(0,67),(57,54),(29,62),(841,68),(67,68),(847,70),(507,74),(73,74),(79,83),(658,84)]
def bealMachineRows4 : List (Nat × Nat) := [(83,84),(851,784),(190,92),(91,92),(435,262),(851,106),(102,115),(538,116),(115,116),(0,118),(121,328),(329,138),(141,304),(762,156),(425,196),(157,155),(155,155),(397,318),(593,167),(167,167),(169,416),(353,198),(185,353),(639,174),(195,196),(201,198),(201,206),(825,240),(211,215),(215,216),(223,195),(163,164)]
def bealMachineRows5 : List (Nat × Nat) := [(853,376),(245,234),(239,686),(260,242),(74,250),(245,246),(386,249),(598,420),(835,262),(857,272),(271,272),(277,290),(357,265),(502,271),(334,286),(317,289),(0,298),(316,316),(701,316),(315,316),(555,318),(147,322),(327,737),(555,330),(337,334),(859,338),(697,348),(347,348),(0,350),(696,568),(353,354),(0,366)]
def bealMachineRows6 : List (Nat × Nat) := [(557,372),(371,372),(375,376),(30,377),(864,843),(862,424),(666,384),(383,384),(385,386),(411,383),(502,396),(395,396),(99,398),(397,398),(129,408),(431,864),(304,284),(0,52),(69,853),(0,28),(91,112),(377,178),(273,344),(105,232)]
/-- `machines/beal_native.txt` (216 states, no beep state, SHA-256 of the
standard text 604a3aa49f0d780b3fea33dd8552e57dbb90d7ce29aa46d982a0014750a2bfac). Row q is (code on 0, code on 1). -/
def bealMachineTable : List (Nat × Nat) :=
  bealMachineRows0 ++
  bealMachineRows1 ++
  bealMachineRows2 ++
  bealMachineRows3 ++
  bealMachineRows4 ++
  bealMachineRows5 ++
  bealMachineRows6
/-- beal_native as a machine (its beep field is unused). -/
def bealMachine : TM := ⟨bealMachineTable, 216⟩
def gracefulMachineRows0 : List (Nat × Nat) := [(731,758),(733,738),(741,748),(264,776),(192,780),(6,244),(497,752),(247,784),(754,792),(1,800),(252,764),(767,770),(259,788),(259,676),(51,52),(159,795),(803,808),(519,812),(813,818),(163,824),(87,87),(288,828),(64,832),(835,840),(835,844),(80,848),(142,852),(853,858),(863,520),(275,864),(865,866),(979,872)]
def gracefulMachineRows1 : List (Nat × Nat) := [(135,136),(1059,880),(337,884),(885,886),(889,890),(893,900),(901,908),(84,36),(72,68),(1067,912),(332,916),(356,920),(1131,924),(1215,928),(384,932),(23,936),(55,940),(945,946),(951,952),(954,212),(1464,960),(219,220),(395,396),(225,222),(961,962),(747,968),(971,974),(875,980),(983,984),(36,988),(15,992),(0,708)]
def gracefulMachineRows2 : List (Nat × Nat) := [(441,32),(19,712),(723,728),(993,998),(1003,44),(1007,1004),(279,307),(107,1012),(1015,1020),(103,1024),(491,492),(461,1032),(1015,1036),(665,1040),(0,1044),(0,1048),(327,328),(1051,1056),(176,876),(131,132),(953,1062),(1071,1068),(343,368),(355,356),(32,1076),(769,1080),(367,368),(269,1084),(525,1088),(1091,1096),(895,1100),(576,1104)]
def gracefulMachineRows3 : List (Nat × Nat) := [(899,1108),(203,204),(1111,1112),(403,404),(411,412),(420,1116),(407,408),(953,946),(43,1120),(1123,1126),(1135,1132),(427,221),(1139,824),(1141,1142),(529,1148),(79,1152),(109,1156),(465,1160),(46,448),(1161,1162),(1165,1166),(575,1172),(91,1176),(483,484),(0,1180),(907,1184),(973,1028),(1186,358),(1190,248),(1193,1198),(1203,1208),(493,1212)]
def gracefulMachineRows4 : List (Nat × Nat) := [(1219,1222),(944,116),(1227,1231),(369,32),(1233,1238),(581,1244),(167,1248),(1125,1252),(437,1256),(183,1260),(1221,1264),(0,1268),(73,1272),(973,1276),(1279,1284),(1255,1288),(619,1292),(1293,1294),(1337,1300),(195,1304),(0,1308),(633,1312),(1487,634),(0,1316),(0,1320),(1321,1326),(621,1332),(1213,1342),(1335,1338),(1341,1348),(601,602),(0,1352)]
def gracefulMachineRows5 : List (Nat × Nat) := [(0,1356),(0,1360),(0,1364),(0,1368),(323,324),(0,1372),(1373,1374),(1377,1382),(255,56),(0,1388),(0,1392),(0,1396),(0,1400),(0,1404),(0,1408),(0,1412),(1194,268),(35,1416),(121,1420),(0,1424),(255,1428),(263,1432),(172,28),(1187,6),(5,6),(420,232),(11,12),(27,747),(37,38),(275,2),(100,27),(63,358)]
def gracefulMachineRows6 : List (Nat × Nat) := [(45,46),(23,23),(24,24),(51,51),(39,39),(55,55),(63,63),(15,20),(441,72),(67,68),(67,67),(447,74),(73,74),(435,436),(103,104),(95,95),(449,92),(107,107),(222,100),(95,96),(1435,1436),(1135,110),(109,110),(119,120),(131,122),(331,332),(335,336),(139,140),(127,127),(145,142),(931,146),(476,388)]
def gracefulMachineRows7 : List (Nat × Nat) := [(151,152),(296,488),(155,156),(171,172),(899,908),(191,192),(183,184),(187,188),(175,176),(196,180),(167,168),(108,524),(959,198),(215,216),(539,338),(391,392),(743,226),(1378,1378),(127,490),(233,234),(100,240),(59,60),(251,1193),(256,1440),(119,270),(269,270),(279,280),(0,1444),(291,327),(0,288),(291,292),(1447,1448)]
def gracefulMachineRows8 : List (Nat × Nat) := [(303,304),(307,308),(295,295),(315,316),(319,320),(659,660),(441,44),(311,311),(533,336),(337,338),(343,344),(0,1452),(359,360),(1455,1456),(372,1460),(375,380),(0,384),(375,376),(379,380),(375,208),(379,412),(207,208),(399,400),(945,954),(179,542),(421,422),(427,428),(71,1468),(545,436),(1155,438),(455,456),(451,452)]
def gracefulMachineRows9 : List (Nat × Nat) := [(443,444),(1471,1472),(437,462),(903,466),(475,476),(0,492),(471,471),(1475,1476),(3,494),(0,498),(551,502),(501,502),(108,508),(507,508),(511,507),(472,512),(1479,554),(513,514),(369,523),(523,523),(471,530),(529,530),(539,544),(1233,1322),(625,1234),(568,572),(555,556),(559,560),(563,564),(567,568),(580,552),(561,548)]
def gracefulMachineRows10 : List (Nat × Nat) := [(571,572),(575,576),(535,536),(1483,582),(591,592),(603,608),(599,600),(611,612),(46,600),(587,588),(579,614),(613,614),(1345,1177),(631,586),(625,626),(185,186),(1177,622),(643,644),(513,652),(655,656),(312,312),(639,640),(647,648),(581,666),(591,670),(669,670),(683,684),(687,688),(691,692),(715,716),(699,700),(703,704)]
def gracefulMachineRows11 : List (Nat × Nat) := [(719,720),(727,716),(696,680),(865,422),(723,724),(727,728),(83,84),(15,16),(283,284),(299,300),(347,348),(363,364),(351,352),(415,416),(431,432),(459,460),(479,480),(115,116),(0,596),(0,664)]
/-- `machines/graceful_native.txt` (372 states, no beep state, SHA-256 of the
standard text cf2d35a10191edf496382f047cb22aeb2e7d5d2a3b25cbdff0babb870f040ffd). Row q is (code on 0, code on 1). -/
def gracefulMachineTable : List (Nat × Nat) :=
  gracefulMachineRows0 ++
  gracefulMachineRows1 ++
  gracefulMachineRows2 ++
  gracefulMachineRows3 ++
  gracefulMachineRows4 ++
  gracefulMachineRows5 ++
  gracefulMachineRows6 ++
  gracefulMachineRows7 ++
  gracefulMachineRows8 ++
  gracefulMachineRows9 ++
  gracefulMachineRows10 ++
  gracefulMachineRows11
/-- graceful_native as a machine (its beep field is unused). -/
def gracefulMachine : TM := ⟨gracefulMachineTable, 372⟩
def gilbreathMachineRows0 : List (Nat × Nat) := [(343,460),(347,352),(145,354),(145,150),(357,362),(365,370),(375,380),(383,388),(391,396),(397,404),(133,280),(105,282),(57,406),(409,414),(417,422),(427,431),(434,426),(437,442),(445,450),(421,456),(462,510),(466,466),(470,470),(474,474),(478,478),(482,274),(225,46),(485,226),(117,602),(298,114),(490,152),(494,108)]
def gilbreathMachineRows1 : List (Nat × Nat) := [(138,498),(353,502),(184,726),(183,477),(13,506),(513,658),(86,514),(517,522),(527,530),(535,540),(543,548),(551,556),(79,560),(563,184),(567,568),(305,666),(197,570),(197,106),(575,556),(579,584),(211,216),(587,216),(592,220),(595,592),(109,598),(485,606),(489,610),(615,618),(623,616),(125,624),(625,626),(631,258)]
def gilbreathMachineRows2 : List (Nat × Nat) := [(253,254),(635,632),(281,636),(639,644),(113,640),(43,44),(53,648),(649,650),(315,308),(655,296),(121,656),(14,662),(193,327),(322,662),(671,340),(277,672),(339,322),(695,676),(679,682),(685,690),(305,316),(694,4),(685,8),(7,8),(9,10),(21,18),(17,18),(559,22),(21,22),(7,28),(27,28),(697,32)]
def gilbreathMachineRows3 : List (Nat × Nat) := [(31,32),(403,36),(35,36),(405,392),(39,40),(49,50),(375,54),(347,700),(459,58),(459,704),(69,175),(63,63),(102,66),(73,708),(69,70),(431,74),(73,74),(79,80),(3,4),(86,207),(89,89),(94,94),(98,98),(141,141),(710,271),(713,230),(126,234),(82,625),(129,130),(497,134),(0,82),(9,0)]
def gilbreathMachineRows4 : List (Nat × Nat) := [(153,154),(529,158),(157,158),(175,518),(161,162),(171,168),(167,168),(709,172),(171,172),(279,36),(175,167),(179,27),(183,188),(717,184),(193,194),(203,36),(211,208),(207,240),(219,216),(224,224),(666,204),(591,464),(233,496),(723,484),(583,258),(244,244),(237,238),(248,248),(229,250),(264,264),(268,268),(275,276)]
def gilbreathMachineRows5 : List (Nat × Nat) := [(271,272),(303,304),(129,286),(300,300),(295,150),(665,310),(189,190),(320,320),(327,328),(331,332),(333,696),(18,334),(301,708),(65,680),(406,521),(455,31),(442,649),(45,46),(113,114),(101,102),(0,256),(289,290)]
/-- `machines/gilbreath_native.txt` (182 states, no beep state, SHA-256 of the
standard text 395584d39e638b3f49a45ff83a0ae6cbff5354f703cd629f8dcf3f7f128f0b16). Row q is (code on 0, code on 1). -/
def gilbreathMachineTable : List (Nat × Nat) :=
  gilbreathMachineRows0 ++
  gilbreathMachineRows1 ++
  gilbreathMachineRows2 ++
  gilbreathMachineRows3 ++
  gilbreathMachineRows4 ++
  gilbreathMachineRows5
/-- gilbreath_native as a machine (its beep field is unused). -/
def gilbreathMachine : TM := ⟨gilbreathMachineTable, 182⟩
def singmasterMachineRows0 : List (Nat × Nat) := [(232,52),(235,240),(243,248),(25,252),(255,260),(263,268),(244,272),(0,388),(273,280),(41,11),(442,290),(485,282),(51,152),(61,286),(291,364),(40,110),(341,294),(364,298),(301,229),(305,136),(311,40),(319,315),(259,272),(93,46),(323,328),(331,104),(335,340),(65,340),(345,342),(351,364),(355,148),(357,88)]
def singmasterMachineRows1 : List (Nat × Nat) := [(63,366),(365,372),(365,376),(378,148),(351,124),(147,40),(383,340),(227,388),(389,396),(397,402),(291,228),(405,410),(413,422),(51,418),(125,428),(194,430),(194,434),(437,442),(445,438),(451,456),(73,460),(463,336),(77,468),(159,380),(43,172),(92,274),(402,8),(7,8),(470,12),(11,12),(15,16),(474,20)]
def singmasterMachineRows2 : List (Nat × Nat) := [(84,20),(27,24),(23,24),(251,28),(33,34),(107,230),(3,54),(45,54),(53,60),(69,66),(177,70),(479,74),(483,78),(72,8),(91,87),(430,93),(103,46),(490,490),(37,104),(215,216),(112,207),(113,114),(427,114),(132,156),(88,124),(492,126),(120,60),(137,138),(136,136),(378,130),(224,142),(87,156)]
def singmasterMachineRows3 : List (Nat × Nat) := [(159,160),(161,162),(83,474),(165,126),(165,166),(173,178),(173,174),(383,178),(181,182),(479,484),(187,159),(189,190),(193,364),(201,202),(197,198),(151,202),(211,208),(207,208),(211,212),(219,216),(219,220),(390,174),(182,390),(135,224),(111,23),(97,98),(31,486)]
/-- `machines/singmaster_native.txt` (123 states, beep state 7, SHA-256 of the
standard text a6aa2b3c006ec5be61c7aafa5c7db869e6437c498d4cd1523fa87058042b3882). Row q is (code on 0, code on 1). -/
def singmasterMachineTable : List (Nat × Nat) :=
  singmasterMachineRows0 ++
  singmasterMachineRows1 ++
  singmasterMachineRows2 ++
  singmasterMachineRows3
/-- singmaster_native as a machine with its designated beep state. -/
def singmasterMachine : TM := ⟨singmasterMachineTable, 7⟩
def abcMachineRows0 : List (Nat × Nat) := [(587,705),(19,538),(0,56),(63,64),(587,568),(591,596),(599,604),(27,195),(605,870),(59,610),(615,640),(619,624),(627,632),(41,636),(643,296),(3,572),(645,650),(655,659),(661,666),(669,674),(85,274),(92,678),(683,628),(721,686),(691,696),(699,704),(711,300),(715,720),(32,879),(725,730),(733,738),(743,747)]
def abcMachineRows1 : List (Nat × Nat) := [(751,755),(759,763),(767,771),(773,1014),(779,784),(787,792),(795,800),(803,804),(369,806),(809,814),(469,476),(818,824),(827,832),(836,876),(839,844),(847,600),(851,856),(860,884),(864,888),(865,866),(892,278),(259,894),(899,904),(907,912),(915,719),(917,922),(925,930),(209,808),(935,528),(939,944),(947,252),(951,948)]
def abcMachineRows2 : List (Nat × Nat) := [(907,960),(961,966),(971,268),(461,976),(1297,978),(1311,210),(5,380),(981,136),(1154,986),(59,107),(956,108),(991,996),(321,992),(997,1002),(1005,1010),(1013,1018),(1021,1026),(175,1032),(1033,1038),(1043,1046),(343,1050),(425,1054),(351,1058),(1182,1063),(1065,1070),(363,1074),(361,458),(371,1078),(161,1064),(1081,1086),(695,284),(385,656)]
def abcMachineRows3 : List (Nat × Nat) := [(1331,386),(391,1092),(1095,396),(1099,1104),(703,404),(1107,1111),(763,1107),(445,1116),(429,1118),(427,1122),(341,418),(1125,436),(1131,432),(973,450),(1133,148),(1139,1142),(441,1146),(224,454),(365,379),(1217,1150),(1270,1158),(488,1164),(1167,172),(479,1171),(485,1171),(1174,60),(349,1179),(1186,544),(1190,970),(553,1194),(1198,998),(1001,1202)]
def abcMachineRows4 : List (Nat × Nat) := [(1207,1212),(517,1214),(1221,1226),(531,244),(443,532),(1229,1230),(5,6),(1235,496),(545,1022),(1239,1244),(1247,1252),(505,1256),(19,564),(497,1260),(493,1264),(559,1266),(1273,148),(1277,128),(200,24),(116,1284),(23,179),(722,192),(27,179),(33,34),(1339,38),(43,48),(204,52),(47,187),(538,92),(51,187),(55,56),(635,107)]
def abcMachineRows5 : List (Nat × Nat) := [(1270,516),(65,65),(659,3),(1033,1065),(1033,1033),(596,73),(767,655),(77,77),(1285,767),(165,94),(1190,1005),(695,94),(1290,870),(384,100),(103,1094),(416,104),(65,1115),(962,112),(111,1154),(111,1293),(93,82),(117,118),(121,118),(121,122),(443,122),(127,131),(127,127),(131,545),(131,131),(135,139),(135,135),(139,669)]
def abcMachineRows6 : List (Nat × Nat) := [(139,139),(141,142),(147,160),(147,151),(151,156),(151,152),(155,370),(155,725),(159,1302),(465,247),(165,166),(169,166),(174,174),(215,216),(1166,180),(179,180),(1082,116),(1186,188),(187,188),(1198,192),(184,196),(195,196),(48,211),(52,212),(33,206),(37,34),(184,184),(200,200),(203,203),(204,204),(60,460),(1307,176)]
def abcMachineRows7 : List (Nat × Nat) := [(219,492),(183,183),(227,224),(223,224),(227,243),(229,944),(229,230),(233,1308),(233,234),(243,108),(251,248),(247,248),(251,256),(255,300),(930,52),(260,223),(261,1312),(261,262),(533,272),(437,437),(290,278),(285,286),(1315,290),(1021,308),(303,304),(537,310),(1319,1324),(1285,314),(309,314),(317,582),(321,318),(1045,322)]
def abcMachineRows8 : List (Nat × Nat) := [(329,684),(328,328),(1345,330),(1319,1032),(43,1022),(333,334),(337,338),(345,86),(1127,346),(1154,399),(73,354),(1073,354),(357,358),(1327,366),(1327,374),(373,374),(395,810),(1,1336),(399,392),(399,404),(411,411),(407,407),(83,337),(1121,472),(421,422),(429,352),(435,82),(441,692),(459,460),(1147,446),(453,1140),(289,462)]
def abcMachineRows9 : List (Nat × Nat) := [(13,162),(1119,466),(818,11),(374,480),(483,483),(1308,170),(491,491),(142,430),(1046,494),(501,498),(501,502),(509,506),(509,510),(515,518),(516,516),(461,518),(521,1316),(521,912),(521,522),(63,534),(1344,544),(1330,552),(551,552),(1351,560),(1194,556),(559,551),(567,555),(571,563),(573,574),(205,578),(577,577),(743,286)]
def abcMachineRows10 : List (Nat × Nat) := [(31,32),(81,82),(704,442),(229,34),(217,218),(141,438),(240,220),(267,260),(1150,488),(1355,408),(1202,303),(19,372),(574,384),(343,344),(0,400),(75,76),(69,70),(63,64),(243,244)]
/-- `machines/abc_native.txt` (339 states, beep state 2, SHA-256 of the
standard text b1af34d9e3e1133d871450ed9f03b0111cd5fcb8bce79891223c98c39744d744). Row q is (code on 0, code on 1). -/
def abcMachineTable : List (Nat × Nat) :=
  abcMachineRows0 ++
  abcMachineRows1 ++
  abcMachineRows2 ++
  abcMachineRows3 ++
  abcMachineRows4 ++
  abcMachineRows5 ++
  abcMachineRows6 ++
  abcMachineRows7 ++
  abcMachineRows8 ++
  abcMachineRows9 ++
  abcMachineRows10
/-- abc_native as a machine with its designated beep state. -/
def abcMachine : TM := ⟨abcMachineTable, 2⟩
/-- The designated boop state of `abcMachine`. -/
def abcBoop : Nat := 3
def mersenneTrMachineRows0 : List (Nat × Nat) := [(8,35),(30,8),(23,15),(19,16),(24,20),(26,4),(29,26),(11,30),(73,39),(33,45),(69,45),(49,46),(56,50),(57,63),(55,58),(67,64),(44,68),(73,70),(8,78),(84,78),(35,84)]
/-- `machines/mersenne_tr_native.txt` (21 states, beep transition state 9 reading 0, SHA-256 of the
standard text f5161eb3d908ab045f0415d5876226614d6a7395fb1430add1e8754294e02eb0). Row q is (code on 0, code on 1). -/
def mersenneTrMachineTable : List (Nat × Nat) :=
  mersenneTrMachineRows0
/-- mersenne_tr_native as a machine (its beep field is unused: it beeps on an instruction). -/
def mersenneTrMachine : TM := ⟨mersenneTrMachineTable, 21⟩
def twinTrMachineRows0 : List (Nat × Nat) := [(8,2),(12,15),(2,12),(53,19),(13,25),(49,25),(29,26),(36,30),(37,43),(35,38),(47,44),(24,48),(53,50),(12,58),(72,62),(12,66),(72,66),(15,72)]
/-- `machines/twinprime_tr_native.txt` (18 states, beep transition state 4 reading 0, SHA-256 of the
standard text ead0dbb2de41f943a7d6cae58606ae33fe4297b745303a3e2b948eaec8237c7e). Row q is (code on 0, code on 1). -/
def twinTrMachineTable : List (Nat × Nat) :=
  twinTrMachineRows0
/-- twinprime_tr_native as a machine (its beep field is unused: it beeps on an instruction). -/
def twinTrMachine : TM := ⟨twinTrMachineTable, 18⟩
def singmasterTrMachineRows0 : List (Nat × Nat) := [(228,48),(231,236),(239,244),(25,248),(251,256),(259,264),(240,268),(269,276),(37,11),(438,286),(481,278),(47,148),(57,282),(287,360),(36,106),(337,290),(360,294),(297,225),(301,132),(307,36),(315,311),(255,268),(89,42),(319,324),(327,100),(331,336),(61,336),(341,338),(347,360),(351,144),(353,84),(59,362)]
def singmasterTrMachineRows1 : List (Nat × Nat) := [(361,368),(361,372),(374,144),(347,120),(143,36),(379,336),(223,384),(385,392),(393,398),(287,224),(401,406),(409,418),(47,414),(121,424),(190,426),(190,430),(433,438),(441,434),(447,452),(69,456),(459,332),(73,464),(155,376),(39,168),(88,270),(398,8),(7,8),(466,12),(11,12),(15,16),(470,20),(80,20)]
def singmasterTrMachineRows2 : List (Nat × Nat) := [(27,24),(23,24),(247,28),(29,30),(103,226),(3,50),(41,50),(49,56),(65,62),(173,66),(475,70),(479,74),(68,8),(87,83),(426,89),(99,42),(486,486),(33,100),(211,212),(108,203),(109,110),(423,110),(128,152),(84,120),(488,122),(116,56),(133,134),(132,132),(374,126),(220,138),(83,152),(155,156)]
def singmasterTrMachineRows3 : List (Nat × Nat) := [(157,158),(79,470),(161,122),(161,162),(169,174),(169,170),(379,174),(177,178),(475,480),(183,155),(185,186),(189,360),(197,198),(193,194),(147,198),(207,204),(203,204),(207,208),(215,212),(215,216),(386,170),(178,386),(131,220),(107,23),(93,94),(155,482)]
/-- `machines/singmaster_tr_native.txt` (122 states, beep transition state 121 reading 0, SHA-256 of the
standard text 02411cb39ff842f035436feaa96b69af37a3ebb56e989a6dc71dac0ed0b49581). Row q is (code on 0, code on 1). -/
def singmasterTrMachineTable : List (Nat × Nat) :=
  singmasterTrMachineRows0 ++
  singmasterTrMachineRows1 ++
  singmasterTrMachineRows2 ++
  singmasterTrMachineRows3
/-- singmaster_tr_native as a machine (its beep field is unused: it beeps on an instruction). -/
def singmasterTrMachine : TM := ⟨singmasterTrMachineTable, 122⟩
def abcTrMachineRows0 : List (Nat × Nat) := [(579,697),(11,530),(579,560),(583,588),(591,596),(19,187),(597,862),(51,602),(607,632),(611,616),(619,624),(33,628),(635,288),(3,564),(637,642),(647,651),(653,658),(661,666),(77,266),(84,670),(675,620),(713,678),(683,688),(691,696),(703,292),(707,712),(24,871),(717,722),(725,730),(735,739),(743,747),(751,755)]
def abcTrMachineRows1 : List (Nat × Nat) := [(759,763),(765,1006),(771,776),(779,784),(787,792),(795,796),(361,798),(801,806),(461,468),(810,816),(819,824),(828,868),(831,836),(839,592),(843,848),(852,876),(856,880),(857,858),(884,270),(251,886),(891,896),(899,904),(907,711),(909,914),(917,922),(201,800),(927,520),(931,936),(939,244),(943,940),(899,952),(953,958)]
def abcTrMachineRows2 : List (Nat × Nat) := [(963,260),(453,968),(1289,970),(1303,202),(5,372),(973,128),(1146,978),(51,99),(948,100),(983,988),(313,984),(989,994),(997,1002),(1005,1010),(1013,1018),(167,1024),(1025,1030),(1035,1038),(335,1042),(417,1046),(343,1050),(1174,1055),(1057,1062),(355,1066),(353,450),(363,1070),(153,1056),(1073,1078),(687,276),(377,648),(1323,378),(383,1084)]
def abcTrMachineRows3 : List (Nat × Nat) := [(1087,388),(1091,1096),(695,396),(1099,1103),(755,1099),(437,1108),(421,1110),(419,1114),(333,410),(1117,428),(1123,424),(965,442),(1125,140),(1131,1134),(433,1138),(216,446),(357,371),(1209,1142),(1262,1150),(480,1156),(1159,164),(471,1163),(477,1163),(1166,52),(341,1171),(1178,536),(1182,962),(545,1186),(1190,990),(993,1194),(1199,1204),(509,1206)]
def abcTrMachineRows4 : List (Nat × Nat) := [(1213,1218),(523,236),(435,524),(1221,1222),(5,6),(1227,488),(537,1014),(1231,1236),(1239,1244),(497,1248),(11,556),(489,1252),(485,1256),(551,1258),(1265,140),(1269,120),(192,16),(108,1276),(15,171),(714,184),(19,171),(25,26),(1331,30),(35,40),(196,44),(39,179),(530,84),(43,179),(47,48),(627,99),(1262,508),(57,57)]
def abcTrMachineRows5 : List (Nat × Nat) := [(651,3),(1025,1057),(1025,1025),(588,65),(759,647),(69,69),(1277,759),(157,86),(1182,997),(687,86),(1282,862),(376,92),(95,1086),(408,96),(57,1107),(954,104),(103,1146),(103,1285),(85,74),(109,110),(113,110),(113,114),(435,114),(119,123),(119,119),(123,537),(123,123),(127,131),(127,127),(131,661),(131,131),(133,134)]
def abcTrMachineRows6 : List (Nat × Nat) := [(139,152),(139,143),(143,148),(143,144),(147,362),(147,717),(151,1294),(457,239),(157,158),(161,158),(166,166),(207,208),(1158,172),(171,172),(1074,108),(1178,180),(179,180),(1190,184),(176,188),(187,188),(40,203),(44,204),(25,198),(29,26),(176,176),(192,192),(195,195),(196,196),(52,452),(1299,168),(211,484),(175,175)]
def abcTrMachineRows7 : List (Nat × Nat) := [(219,216),(215,216),(219,235),(221,936),(221,222),(225,1300),(225,226),(235,100),(243,240),(239,240),(243,248),(247,292),(922,44),(252,215),(253,1304),(253,254),(525,264),(429,429),(282,270),(277,278),(1307,282),(1013,300),(295,296),(529,302),(1311,1316),(1277,306),(301,306),(309,574),(313,310),(1037,314),(321,676),(320,320)]
def abcTrMachineRows8 : List (Nat × Nat) := [(1337,322),(1311,1024),(35,1014),(325,326),(329,330),(337,78),(1119,338),(1146,391),(65,346),(1065,346),(349,350),(1319,358),(1319,366),(365,366),(387,802),(1,1328),(391,384),(391,396),(403,403),(399,399),(75,329),(1113,464),(413,414),(421,344),(427,74),(433,684),(451,452),(1139,438),(445,1132),(281,454),(1341,154),(1111,458)]
def abcTrMachineRows9 : List (Nat × Nat) := [(810,627),(366,472),(475,475),(1300,162),(483,483),(134,422),(1038,486),(493,490),(493,494),(501,498),(501,502),(507,510),(508,508),(453,510),(513,1308),(513,904),(513,514),(55,526),(1336,536),(1322,544),(543,544),(1343,552),(1186,548),(551,543),(559,547),(563,555),(565,566),(197,570),(569,569),(735,278),(23,24),(73,74)]
def abcTrMachineRows10 : List (Nat × Nat) := [(696,434),(221,26),(209,210),(133,430),(232,212),(259,252),(1142,480),(1347,400),(1194,295),(11,364),(566,376),(335,336),(0,392),(67,68),(61,62),(55,56),(235,236)]
/-- `machines/abc_tr_native.txt` (337 states, beep transition state 288 reading 1, boop transition state 286 reading 0, SHA-256 of the
standard text d4f00671ad816915f412904aefbb9d8e32f6b5a27231d81ac76a9798f17de3a0). Row q is (code on 0, code on 1). -/
def abcTrMachineTable : List (Nat × Nat) :=
  abcTrMachineRows0 ++
  abcTrMachineRows1 ++
  abcTrMachineRows2 ++
  abcTrMachineRows3 ++
  abcTrMachineRows4 ++
  abcTrMachineRows5 ++
  abcTrMachineRows6 ++
  abcTrMachineRows7 ++
  abcTrMachineRows8 ++
  abcTrMachineRows9 ++
  abcTrMachineRows10
/-- abc_tr_native as a machine (its beep field is unused: it beeps on an instruction). -/
def abcTrMachine : TM := ⟨abcTrMachineTable, 337⟩
def collatzMachineRows0 : List (Nat × Nat) := [(48,7),(10,8),(41,13),(20,14),(23,7),(25,25),(30,26),(3,35),(40,36),(24,24),(3,42),(49,49),(53,50),(60,54),(3,63),(67,64),(48,68)]
/-- `machines/collatz17_native.txt` (17 states, beep state 14, SHA-256 of the
standard text 6384ffc4eacecd01d2c63e30b04fbd5ec6ac76feda4b66fcbbf03e63dd68ab7a). Row q is (code on 0, code on 1). -/
def collatzMachineTable : List (Nat × Nat) :=
  collatzMachineRows0
/-- collatz17_native as a machine with its designated beep state. -/
def collatzMachine : TM := ⟨collatzMachineTable, 14⟩
end ZC

/-!
# Cryptids: advertised statements

Hand-designed 2-symbol machines for open problems (`cryptids/README.md`). Each table is the literal
file `machines/<name>.txt`; `ZC.Halts`, `ZC.Quasihalts` and the conjectures are defined above, in
core Lean only.
-/

/-- The Mersenne-prime beeper (22 states) beeps infinitely often iff there are infinitely many
Mersenne primes. -/
theorem ZC.mersenne_quasihalts_iff : ZC.Quasihalts ZC.mersenneMachine ↔ ¬ ZC.MersennePrimes := by
  sorry

/-- The Singmaster beeper (123 states) beeps infinitely often iff the number of times a value
`a ≥ 2` occurs in Pascal's triangle is unbounded (Singmaster's conjecture fails). -/
theorem ZC.singmaster_quasihalts_iff : ZC.Quasihalts ZC.singmasterMachine ↔ ZC.Singmaster := by
  sorry

/-- The abc machine (339 states, a beep state and a boop state) outputs, at each boop, the number
of beeps since the previous one: `n + 1` for each coprime `a + b = c` with `c > rad(abc)`, `n ≥ 1`
least with `cⁿ > rad(abc)ⁿ⁺¹`. Some output recurs forever iff the abc conjecture fails. -/
theorem ZC.abc_pseudoquasihalts_iff : ZC.Pseudoquasihalts ZC.abcMachine ZC.abcBoop ↔ ¬ ZC.ABC := by
  sorry

/-- The 196 machine (141 states) halts iff 196 is not a Lychrel number: some number on 196's
reverse-and-add trajectory is a palindrome. -/
theorem ZC.lychrel_halts_iff : ZC.Halts ZC.lychrelMachine ↔ ¬ ZC.Lychrel196 := by
  sorry

/-- The perfect-cuboid machine (110 states) halts iff a perfect cuboid exists: positive integers
`a, b, c` with `a² + b²`, `a² + c²`, `b² + c²` and `a² + b² + c²` all perfect squares. -/
theorem ZC.cuboid_halts_iff : ZC.Halts ZC.cuboidMachine ↔ ¬ ZC.NoPerfectCuboid := by
  sorry

/-- The Erdős–Moser machine (126 states) halts iff `1^k + 2^k + ⋯ + (m - 1)^k = m^k` for some
`m ≥ 1` and `k ≥ 2`. -/
theorem ZC.erdosMoser_halts_iff : ZC.Halts ZC.erdosMoserMachine ↔ ¬ ZC.ErdosMoser := by
  sorry

/-- The Erdős–Straus machine (184 states) halts iff some `n ≥ 2` has no positive `x, y, z` with
`4 / n = 1 / x + 1 / y + 1 / z`. -/
theorem ZC.erdosStraus_halts_iff : ZC.Halts ZC.erdosStrausMachine ↔ ¬ ZC.ErdosStraus := by
  sorry

/-- The Hadamard machine (167 states) halts iff some order `4 k` (`k ≥ 1`) has no Hadamard matrix:
`n` rows of `n` signs `±1`, pairwise orthogonal. -/
theorem ZC.hadamard_halts_iff : ZC.Halts ZC.hadamardMachine ↔ ¬ ZC.Hadamard := by
  sorry

/-- The Beal machine (216 states) halts iff Beal's conjecture fails: `A^x + B^y = C^z` with
`A, B ≥ 2`, `x, y, z ≥ 3` and `gcd(A, B) = 1`. -/
theorem ZC.beal_halts_iff : ZC.Halts ZC.bealMachine ↔ ¬ ZC.Beal := by
  sorry

/-- The graceful tree machine (372 states) halts iff the graceful tree conjecture fails: some tree
on `n` vertices has no labeling by distinct `0, …, n - 1` with distinct edge differences. -/
theorem ZC.graceful_halts_iff : ZC.Halts ZC.gracefulMachine ↔ ¬ ZC.Graceful := by
  sorry

/-- The Gilbreath machine (182 states) halts iff Gilbreath's conjecture fails: some difference row
`k ≥ 1` of the primes (row `k + 1` the absolute differences of consecutive entries of row `k`)
starts with something other than `1`. -/
theorem ZC.gilbreath_halts_iff : ZC.Halts ZC.gilbreathMachine ↔ ¬ ZC.Gilbreath := by
  sorry

/-- The Collatz beeper of Mira-Cult (17 states, beep state O = 14; `Mira-Cult/math`,
`turing-machines/collatz/beeping17`) beeps infinitely often iff every positive integer reaches 1
under the Collatz map. -/
theorem ZC.collatz_quasihalts_iff : ZC.Quasihalts ZC.collatzMachine ↔ ¬ ZC.Collatz := by
  sorry

/-! ## Beep transitions

The beepers above again, with the beep (and boop) on one instruction (a state and the symbol it
reads) instead of on a state (`ZC.QuasihaltsAt`, `ZC.PseudoquasihaltsAt`); merging states the
marked instruction no longer needs apart saves one or two states. -/

/-- The Mersenne-prime beeper with a beep transition (21 states, beep on state 9 reading 0) beeps
infinitely often iff there are infinitely many Mersenne primes. -/
theorem ZC.mersenne_tr_quasihalts_iff :
    ZC.QuasihaltsAt ZC.mersenneTrMachine 9 false ↔ ¬ ZC.MersennePrimes := by
  sorry

/-- The twin-prime beeper with a beep transition (18 states, beep on state 4 reading 0) beeps
infinitely often iff there are infinitely many twin primes. -/
theorem ZC.twin_tr_quasihalts_iff :
    ZC.QuasihaltsAt ZC.twinTrMachine 4 false ↔ ¬ ZC.TwinPrimes := by
  sorry

/-- The Singmaster beeper with a beep transition (122 states, beep on state 121 reading 0) beeps
infinitely often iff Singmaster's conjecture fails. -/
theorem ZC.singmaster_tr_quasihalts_iff :
    ZC.QuasihaltsAt ZC.singmasterTrMachine 121 false ↔ ZC.Singmaster := by
  sorry

/-- The abc machine with a beep transition and a boop transition (337 states, beep on state 288
reading 1, boop on state 286 reading 0): some output recurs forever iff the abc conjecture fails. -/
theorem ZC.abc_tr_pseudoquasihalts_iff :
    ZC.PseudoquasihaltsAt ZC.abcTrMachine (288, true) (286, false) ↔ ¬ ZC.ABC := by
  sorry

/-- The Collatz beeper with a beep transition: the same 17-state table with the beep on N reading 0
(state 13), the only instruction entering O. -/
theorem ZC.collatz_tr_quasihalts_iff :
    ZC.QuasihaltsAt ZC.collatzMachine 13 false ↔ ¬ ZC.Collatz := by
  sorry
