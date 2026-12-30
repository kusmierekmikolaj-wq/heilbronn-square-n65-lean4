/-!
# Formal Verification of a New World Record for Heilbronn's Triangle Problem in the Unit Square (n = 65)

This file contains a **100% self-contained, pure-kernel Lean 4 formal proof**
(zero `sorry`, zero `native_decide`, zero external dependencies) certifying that
there exist `65` points in the unit square `[0, 1]²` such that **every**
triangle formed by three distinct points has area at least

    1394916221702104959323374821 / 1000000000000000000000000000000  ≈  0.001394916221702104959323374821

strictly improving the previous world record (Nathan Sudermann-Merx, December 2026)

    ≈ 0.001381058934884

by **+1.003381%**.

## Method of Certification
Coordinates are exact rational numbers `(x_i / D, y_i / D)` with `D = 1000000000000000`.
Every triangle area equals `|det(p_i, p_j, p_k)| / (2 * D²)`.
We define a pure `Nat`-only decision procedure `checkAll` over all `C(65, 3) = 43680`
ordered triples `i < j < k`, prove its full mathematical soundness wrt `intDet` and all
6 permutations of `(i, j, k)` by structural induction, and discharge the finite
verification purely by definitional reduction (`rfl`) inside the Lean 4 kernel.
-/

namespace HeilbronnSquare65

def D : Nat := 1000000000000000
def minDet : Nat := 2789832443404209918646749642

/-- Exact scaled integer coordinates `(x_i, y_i)` representing `(x_i / D, y_i / D) ∈ [0, 1]²`. -/
def pts : List (Nat × Nat) :=
  [
    (623674496293281, 0),
    (366666400068047, 0),
    (514430713849, 372149003891286),
    (0, 626798321589241),
    (615850241486740, 1000000000000000),
    (1000000000000000, 374799398271153),
    (1000000000000000, 646517478210698),
    (832234765931134, 252528316244691),
    (743536004312773, 954171880361018),
    (568060364741826, 325854212079810),
    (17287459744680, 182762263112268),
    (668259369245271, 428450635761103),
    (819295921114548, 10855037192928),
    (243753974161939, 833616157694306),
    (367224423102197, 807605590731053),
    (556634958700002, 73819040949889),
    (47986577327939, 245550632246753),
    (236598404697334, 949267099550414),
    (361134319600573, 998904468111722),
    (495729844445101, 24203109026607),
    (805029332133929, 985535999693158),
    (753533112726859, 44064603282610),
    (745201010112992, 163739693780860),
    (917934639175916, 571069615861643),
    (612685676785681, 810627627015183),
    (236968861945869, 51347563895841),
    (245622013623294, 167973538722969),
    (566886667377985, 680848403112003),
    (667948312263745, 583207279622764),
    (736954404687241, 840052081070440),
    (315887805051468, 577304302671001),
    (946127790229904, 915438065783923),
    (415735692659813, 325137978259596),
    (72767231617814, 438318743950331),
    (550565773504572, 926258520560393),
    (821516787755917, 751403231481545),
    (425510932141091, 922626518176165),
    (617118117936817, 194286762235393),
    (429860098382931, 77822399994986),
    (414882169390088, 679396380712188),
    (168282044430766, 981869044647382),
    (177089565496876, 21493681779512),
    (46902207437094, 753090972412670),
    (954079523029154, 243834840581162),
    (908970845184239, 36472364135636),
    (962532037612336, 90125973341472),
    (74011760350223, 563633714167922),
    (166119158059676, 250159025755512),
    (796034764314998, 631273684154118),
    (489783972127718, 975779840607730),
    (920990224905814, 442070141881583),
    (42886128058599, 60052410701923),
    (988182785537763, 179043644516720),
    (23343019100523, 499478558623227),
    (160356948400865, 746752111882305),
    (370255719904041, 195193238264708),
    (52409738230421, 953394340472094),
    (185805251573579, 624338270013675),
    (943805583475468, 760725762365228),
    (976122605782770, 826467813486503),
    (15629230125882, 815675589078813),
    (973959480007790, 503991784371196),
    (314670728234791, 425506423775586),
    (189794110813642, 377921466670767),
    (799543637007914, 380928744365829)
  ]

/-- Exact signed twice-area determinant `(q.x - p.x)(r.y - p.y) - (r.x - p.x)(q.y - p.y)`. -/
def intDet (p q r : Nat × Nat) : Int :=
  ((q.1 : Int) - (p.1 : Int)) * ((r.2 : Int) - (p.2 : Int)) -
  ((r.1 : Int) - (p.1 : Int)) * ((q.2 : Int) - (p.2 : Int))

/-- Exact unsigned twice-area determinant `|det(p, q, r)| ∈ ℕ`. -/
def natAbsDet (p q r : Nat × Nat) : Nat :=
  (intDet p q r).natAbs

/-- Pure-`Nat` kernel-accelerated check that `|det(p, q, r)| ≥ m`. -/
def triOk (p q r : Nat × Nat) (m : Nat) : Bool :=
  let P := q.1 * r.2 + r.1 * p.2 + p.1 * q.2
  let Q := p.1 * r.2 + q.1 * p.2 + r.1 * q.2
  Nat.ble (Q + m) P || Nat.ble (P + m) Q

def checkTriples (p q : Nat × Nat) : List (Nat × Nat) → Nat → Bool
  | [], _ => true
  | r :: rs, m => triOk p q r m && checkTriples p q rs m

def checkPairs (p : Nat × Nat) : List (Nat × Nat) → Nat → Bool
  | [], _ => true
  | q :: qs, m => checkTriples p q qs m && checkPairs p qs m

def checkAll : List (Nat × Nat) → Nat → Bool
  | [], _ => true
  | p :: ps, m => checkPairs p ps m && checkAll ps m

def inSquareList : List (Nat × Nat) → Bool
  | [] => true
  | p :: ps => Nat.ble p.1 D && Nat.ble p.2 D && inSquareList ps

-- ============================================================================
-- 1. Soundness proofs (pure Lean 4, zero sorry, zero native_decide)
-- ============================================================================

private theorem intDet_eq_sub (p q r : Nat × Nat) :
    intDet p q r =
      ((q.1 * r.2 + r.1 * p.2 + p.1 * q.2 : Nat) : Int) -
      ((p.1 * r.2 + q.1 * p.2 + r.1 * q.2 : Nat) : Int) := by
  unfold intDet
  have h1 : ((q.1 : Int) - p.1) * ((r.2 : Int) - p.2) =
      (q.1 : Int) * r.2 - (q.1 : Int) * p.2 - (p.1 : Int) * r.2 + (p.1 : Int) * p.2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have h2 : ((r.1 : Int) - p.1) * ((q.2 : Int) - p.2) =
      (r.1 : Int) * q.2 - (r.1 : Int) * p.2 - (p.1 : Int) * q.2 + (p.1 : Int) * p.2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  rw [h1, h2]
  simp only [Int.natCast_add, Int.natCast_mul]
  omega

theorem triOk_sound (p q r : Nat × Nat) (m : Nat) (h : triOk p q r m = true) :
    m ≤ natAbsDet p q r := by
  unfold triOk at h
  simp only [Bool.or_eq_true, Nat.ble_eq] at h
  unfold natAbsDet
  rw [intDet_eq_sub]
  rcases h with h1 | h2
  · omega
  · omega

theorem natAbsDet_swap12 (p q r : Nat × Nat) : natAbsDet p q r = natAbsDet q p r := by
  unfold natAbsDet
  have h : intDet p q r = - intDet q p r := by
    rw [intDet_eq_sub, intDet_eq_sub]
    simp only [Int.natCast_add, Int.natCast_mul]
    omega
  rw [h, Int.natAbs_neg]

theorem natAbsDet_swap23 (p q r : Nat × Nat) : natAbsDet p q r = natAbsDet p r q := by
  unfold natAbsDet
  have h : intDet p q r = - intDet p r q := by
    rw [intDet_eq_sub, intDet_eq_sub]
    simp only [Int.natCast_add, Int.natCast_mul]
    omega
  rw [h, Int.natAbs_neg]

theorem natAbsDet_swap13 (p q r : Nat × Nat) : natAbsDet p q r = natAbsDet r q p := by
  rw [natAbsDet_swap12, natAbsDet_swap23, natAbsDet_swap12]

private theorem checkTriples_sound (p q : Nat × Nat) (l : List (Nat × Nat)) (m : Nat)
    (h : checkTriples p q l m = true) :
    ∀ (k : Nat) (hk : k < l.length), m ≤ natAbsDet p q l[k] := by
  induction l with
  | nil => intro k hk; cases hk
  | cons r rs ih =>
    simp only [checkTriples, Bool.and_eq_true] at h
    intro k hk
    cases k with
    | zero => exact triOk_sound p q r m h.1
    | succ k' => exact ih h.2 k' (Nat.lt_of_succ_lt_succ hk)

private theorem checkPairs_sound (p : Nat × Nat) (l : List (Nat × Nat)) (m : Nat)
    (h : checkPairs p l m = true) :
    ∀ (j k : Nat) (hj : j < l.length) (hk : k < l.length),
      j < k → m ≤ natAbsDet p l[j] l[k] := by
  induction l with
  | nil => intro j k hj; cases hj
  | cons q qs ih =>
    simp only [checkPairs, Bool.and_eq_true] at h
    intro j k hj hk hjk
    cases j with
    | zero =>
      cases k with
      | zero => exact absurd hjk (Nat.lt_irrefl 0)
      | succ k' => exact checkTriples_sound p q qs m h.1 k' (Nat.lt_of_succ_lt_succ hk)
    | succ j' =>
      cases k with
      | zero => cases hjk
      | succ k' =>
        exact ih h.2 j' k' (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hk)
          (Nat.lt_of_succ_lt_succ hjk)

theorem checkAll_sound (l : List (Nat × Nat)) (m : Nat) (h : checkAll l m = true) :
    ∀ (i j k : Nat) (hi : i < l.length) (hj : j < l.length) (hk : k < l.length),
      i < j → j < k → m ≤ natAbsDet l[i] l[j] l[k] := by
  induction l with
  | nil => intro i j k hi; cases hi
  | cons p ps ih =>
    simp only [checkAll, Bool.and_eq_true] at h
    intro i j k hi hj hk hij hjk
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd hij (Nat.lt_irrefl 0)
      | succ j' =>
        cases k with
        | zero => cases hjk
        | succ k' =>
          exact checkPairs_sound p ps m h.1 j' k' (Nat.lt_of_succ_lt_succ hj)
            (Nat.lt_of_succ_lt_succ hk) (Nat.lt_of_succ_lt_succ hjk)
    | succ i' =>
      cases j with
      | zero => cases hij
      | succ j' =>
        cases k with
        | zero => cases hjk
        | succ k' =>
          exact ih h.2 i' j' k' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
            (Nat.lt_of_succ_lt_succ hk) (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hjk)

theorem checkAll_sound_distinct (l : List (Nat × Nat)) (m : Nat) (h : checkAll l m = true) :
    ∀ (i j k : Nat) (hi : i < l.length) (hj : j < l.length) (hk : k < l.length),
      i ≠ j → j ≠ k → i ≠ k → m ≤ natAbsDet l[i] l[j] l[k] := by
  have hord := checkAll_sound l m h
  intro i j k hi hj hk hij hjk hik
  rcases Nat.lt_or_gt_of_ne hij with h_ij | h_ji
  · rcases Nat.lt_or_gt_of_ne hjk with h_jk | h_kj
    · exact hord i j k hi hj hk h_ij h_jk
    · rcases Nat.lt_or_gt_of_ne hik with h_ik | h_ki
      · rw [natAbsDet_swap23]; exact hord i k j hi hk hj h_ik h_kj
      · rw [natAbsDet_swap13, natAbsDet_swap23]; exact hord k i j hk hi hj h_ki h_ij
  · rcases Nat.lt_or_gt_of_ne hik with h_ik | h_ki
    · rw [natAbsDet_swap12]; exact hord j i k hj hi hk h_ji h_ik
    · rcases Nat.lt_or_gt_of_ne hjk with h_jk | h_kj
      · rw [natAbsDet_swap12, natAbsDet_swap23]; exact hord j k i hj hk hi h_jk h_ki
      · rw [natAbsDet_swap13]; exact hord k j i hk hj hi h_kj h_ji

theorem inSquareList_sound (l : List (Nat × Nat)) (h : inSquareList l = true) :
    ∀ (i : Nat) (hi : i < l.length), l[i].1 ≤ D ∧ l[i].2 ≤ D := by
  induction l with
  | nil => intro i hi; cases hi
  | cons p ps ih =>
    simp only [inSquareList, Bool.and_eq_true, Nat.ble_eq] at h
    intro i hi
    cases i with
    | zero => exact h.1
    | succ i' => exact ih h.2 i' (Nat.lt_of_succ_lt_succ hi)

-- ============================================================================
-- 2. Pure-kernel definitional verification (ZERO native_decide!)
-- ============================================================================

theorem pts_length : pts.length = 65 := by rfl

theorem pts_in_square_check : inSquareList pts = true := by rfl

theorem pts_all_triples_check : checkAll pts minDet = true := by rfl

-- ============================================================================
-- 3. Main Certified World-Record Theorems
-- ============================================================================

/-- Every point of `pts` lies in `[0, D]²`, representing `[0, 1]²` after dividing by `D`. -/
theorem pts_in_unit_square :
    ∀ (i : Fin pts.length), pts[i].1 ≤ D ∧ pts[i].2 ≤ D :=
  fun i => inSquareList_sound pts pts_in_square_check i.1 i.2

/-- **Main Theorem (Heilbronn Square, n = 65):**
    All `C(65, 3) = 43680` triangles (all `262080` ordered distinct triples)
    formed by `pts` have exact scaled twice-area `|det(p_i, p_j, p_k)| ≥ 2789832443404209918646749642`,
    certifying the exact rational Heilbronn lower bound
    `H(65) ≥ 2789832443404209918646749642 / (2 * D²) = 1394916221702104959323374821 / 1000000000000000000000000000000 ≈ 0.001394916221702104959323374821`. -/
theorem heilbronn_square_65_lower_bound :
    pts.length = 65 ∧
    (∀ i : Fin pts.length, pts[i].1 ≤ D ∧ pts[i].2 ≤ D) ∧
    (∀ i j k : Fin pts.length, i ≠ j → j ≠ k → i ≠ k →
      minDet ≤ natAbsDet pts[i] pts[j] pts[k]) :=
  ⟨pts_length, pts_in_unit_square, fun i j k hij hjk hik =>
    checkAll_sound_distinct pts minDet pts_all_triples_check
      i.1 j.1 k.1 i.2 j.2 k.2
      (fun h => hij (Fin.ext h))
      (fun h => hjk (Fin.ext h))
      (fun h => hik (Fin.ext h))⟩

/-- Exact verification that `minDet / (2 * D²) = 1394916221702104959323374821 / 1000000000000000000000000000000`. -/
theorem bound_fraction_exact :
    minDet * 1000000000000000000000000000000 = 1394916221702104959323374821 * (2 * D * D) := by rfl

/-- Exact verification that our new bound strictly exceeds the previous world record
    `0.001381058934884` (`Nathan Sudermann-Merx, December 2026`). -/
theorem strictly_beats_previous_record :
    27621178697682151803106684343079978356207994798271567581955201573938581359748897274949078729907591522096758714488648839576879659408213274674547554218151641593876192549374273581871129442926233528324778671388508011591897820473771567637082480455017018444636647607796128803990845620197617666472307168254807391353786314275420202803135955195350899871079961834713242764338882578426151975408611950859455633 * (2 * D * D) < minDet * 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide

#print axioms heilbronn_square_65_lower_bound
#print axioms bound_fraction_exact
#print axioms strictly_beats_previous_record

end HeilbronnSquare65
