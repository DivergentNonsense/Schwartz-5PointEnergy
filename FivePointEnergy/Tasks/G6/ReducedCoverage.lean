module

public import FivePointEnergy.Tasks.G6.Task_G6_1
import FivePointEnergy.Tasks.G6.Task_G6_4
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Closed coverage by the retained leaves of the fixed G6 predivision.
The five claim regions use the norm bound and ordered heights of Ω*. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.ReducedCoverage

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

inductive Region where
  | near | ordinaryLower | ordinaryUpper | extendedLower | extendedUpper
  deriving DecidableEq

def Region.extended : Region → Bool
  | .extendedLower | .extendedUpper => true
  | _ => false

def Region.lowerSide : Region → Bool
  | .ordinaryLower | .extendedLower => true
  | _ => false

def Region.root (r : Region) : Block :=
  if r.extended then extendedInitial else initial

def Region.box : Region → Block
  | .near => xChild initial false
  | .ordinaryLower => replace (xChild initial true) 1 (rect 1 (-2) 2 (-2) 0)
  | .ordinaryUpper => replace (xChild initial true) 1 (rect 1 (-2) 2 0 2)
  | .extendedLower => replace extendedInitial 1 (rect 1 (-2) 2 (-2) 0)
  | .extendedUpper => replace extendedInitial 1 (rect 1 (-2) 2 0 2)

def Region.retainBox (r : Region) (b : Block) : Prop :=
  (r.box 0).xlo ≤ (b 0).xlo ∧ (b 0).xhi ≤ (r.box 0).xhi ∧
  0 ≤ (b 2).ylo ∧ (b 1).ylo ≤ (b 2).ylo ∧ (b 2).ylo ≤ (b 3).ylo ∧
  match r with
  | .near => ∀ j : Fin 3, let c := b j.succ
      (-1 : ℚ) ≤ c.xlo ∧ c.xhi ≤ 1 ∧ -1 ≤ c.ylo ∧ c.yhi ≤ 1
  | .ordinaryLower | .extendedLower => (b 1).yhi ≤ 0
  | .ordinaryUpper | .extendedUpper => 0 ≤ (b 1).ylo

instance (r : Region) (b : Block) : Decidable (r.retainBox b) := by
  cases r <;> unfold Region.retainBox <;> infer_instance

/-- Only existing paths of the fixed mother tree can be retained. -/
def Region.retains (r : Region) (path : List (Fin 4)) : Bool :=
  match preliminaryPartition.leafBlock r.root path with
  | some b => decide (r.retainBox b)
  | none => false

private def unitLower (i : Fin 4) : ℚ := (i.val : ℚ) - 2

private def unitSquare (i j : Fin 4) : Rect :=
  ⟨unitLower i, unitLower i + 1, unitLower j, unitLower j + 1⟩

private def digit (right top : Bool) : Fin 4 :=
  if top then (if right then 2 else 3) else (if right then 1 else 0)

private def highBit (i : Fin 4) : Bool := decide (2 ≤ i.val)
private def lowBit (i : Fin 4) : Bool := decide (i.val % 2 = 1)

private theorem leaf_bisect (t : Partition) (b : Block) (upper : Bool) (path : List (Fin 4)) :
    (Partition.bisect t t).leafBlock b ((if upper then 1 else 0) :: path) =
      t.leafBlock (xChild b upper) path := by
  cases upper <;> simp [Partition.leafBlock]

private theorem leaf_quarter (i : Fin 3) (t : Partition) (b : Block)
    (right top : Bool) (path : List (Fin 4)) :
    (t.uniformQuarter i).leafBlock b (digit right top :: path) =
      t.leafBlock (xyChild b i.succ right top) path := by
  cases right <;> cases top <;> simp [digit, Partition.uniformQuarter, Partition.leafBlock]

private theorem rect_ext {a b : Rect} (xl : a.xlo = b.xlo) (xh : a.xhi = b.xhi)
    (yl : a.ylo = b.ylo) (yh : a.yhi = b.yhi) : a = b := by
  cases a
  cases b
  congr

private theorem unitSquare_eq (i j : Fin 4) :
    Task_G6_1.twoQuarters (rect 1 (-2) 2 (-2) 2)
      (highBit i) (highBit j) (lowBit i) (lowBit j) = unitSquare i j := by
  fin_cases i <;> fin_cases j <;> apply rect_ext <;> decide +kernel

private def gridPath (upper : Bool) (a b : Fin 3 → Fin 4) : List (Fin 4) :=
  [if upper then 1 else 0, digit (highBit (a 0)) (highBit (b 0)),
    digit (lowBit (a 0)) (lowBit (b 0)), digit (highBit (a 1)) (highBit (b 1)),
    digit (lowBit (a 1)) (lowBit (b 1)), digit (highBit (a 2)) (highBit (b 2)),
    digit (lowBit (a 2)) (lowBit (b 2))]

private def gridBox (root : Block) (upper : Bool) (a b : Fin 3 → Fin 4) : Block :=
  ![xHalf (root 0) upper, unitSquare (a 0) (b 0),
    unitSquare (a 1) (b 1), unitSquare (a 2) (b 2)]

private theorem root_square (r : Region) (j : Fin 3) :
    r.root j.succ = rect 1 (-2) 2 (-2) 2 := by
  cases r <;> fin_cases j <;> rfl

private theorem root_unitSquare (r : Region) (j : Fin 3) (a b : Fin 4) :
    Task_G6_1.twoQuarters (r.root j.succ) (highBit a) (highBit b) (lowBit a) (lowBit b) =
      unitSquare a b := by
  rw [root_square]
  exact unitSquare_eq a b

private theorem leaf_grid (r : Region) (upper : Bool) (a b : Fin 3 → Fin 4) :
    preliminaryPartition.leafBlock r.root (gridPath upper a b) =
      some (gridBox r.root upper a b) := by
  simp only [preliminaryPartition, gridPath, leaf_bisect, leaf_quarter, Partition.leafBlock]
  apply congrArg some
  funext i
  fin_cases i
  · simp [gridBox, xyChild, xChild, replace]
  · simpa [gridBox, xyChild, xChild, replace, Task_G6_1.twoQuarters] using
      root_unitSquare r 0 (a 0) (b 0)
  · simpa [gridBox, xyChild, xChild, replace, Task_G6_1.twoQuarters] using
      root_unitSquare r 1 (a 1) (b 1)
  · simpa [gridBox, xyChild, xChild, replace, Task_G6_1.twoQuarters] using
      root_unitSquare r 2 (a 2) (b 2)

noncomputable section

-- At ±1 use a band inside the central square; at 0 use the nonnegative band.
private def band (t : ℝ) : Fin 4 :=
  if t < -1 then 0 else if t < 0 then 1 else if t ≤ 1 then 2 else 3

private def firstBand (lower : Bool) (t : ℝ) : Fin 4 :=
  if lower = true ∧ t = 0 then 1 else band t

private theorem band_mem {t : ℝ} (hlo : -2 ≤ t) (hhi : t ≤ 2) :
    (unitLower (band t) : ℝ) ≤ t ∧ t ≤ ((unitLower (band t) + 1 : ℚ) : ℝ) := by
  unfold band
  split_ifs <;> norm_num [unitLower] <;> constructor <;> linarith

private theorem firstBand_mem (lower : Bool) {t : ℝ} (hlo : -2 ≤ t) (hhi : t ≤ 2) :
    (unitLower (firstBand lower t) : ℝ) ≤ t ∧
      t ≤ ((unitLower (firstBand lower t) + 1 : ℚ) : ℝ) := by
  unfold firstBand
  split_ifs with h
  · norm_num [h.2, unitLower]
  · exact band_mem hlo hhi

private theorem band_mono {s t : ℝ} (h : s ≤ t) : unitLower (band s) ≤ unitLower (band t) := by
  unfold band
  split_ifs <;> norm_num [unitLower] <;> linarith

private theorem firstBand_le (lower : Bool) {s t : ℝ} (h : s ≤ t) (ht : 0 ≤ t) :
    unitLower (firstBand lower s) ≤ unitLower (band t) := by
  unfold firstBand
  split_ifs with hs
  · unfold band
    split_ifs <;> norm_num [unitLower] <;> linarith
  · exact band_mono h

private theorem band_nonneg {t : ℝ} (h : 0 ≤ t) : 0 ≤ unitLower (band t) := by
  unfold band
  split_ifs <;> norm_num [unitLower] <;> linarith

private theorem band_central {t : ℝ} (hlo : -1 ≤ t) (hhi : t ≤ 1) :
    (-1 : ℚ) ≤ unitLower (band t) ∧ unitLower (band t) + 1 ≤ 1 := by
  unfold band
  split_ifs <;> norm_num [unitLower] <;> linarith

private theorem firstBand_nonpos {t : ℝ} (h : t ≤ 0) :
    unitLower (firstBand true t) + 1 ≤ 0 := by
  by_cases hz : t = 0
  · subst t
    norm_num [firstBand, unitLower]
  · have hlt := lt_of_le_of_ne h hz
    simp only [firstBand, hz, and_false, ite_false, band, hlt, ite_true]
    split <;> decide +kernel

private theorem norm_coord_le_one {v : Plane} (h : ‖v‖ ≤ 1) :
    (-1 : ℝ) ≤ v 0 ∧ v 0 ≤ 1 ∧ -1 ≤ v 1 ∧ v 1 ≤ 1 := by
  have hs := plane_norm_sq v
  have hb := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1 + ‖v‖ by positivity)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
    [sq_nonneg (v 0 - 1), sq_nonneg (v 0 + 1), sq_nonneg (v 1 - 1), sq_nonneg (v 1 + 1),
      sq_nonneg (v 0), sq_nonneg (v 1)]

private theorem central_bounds (x : Configuration) (h : parametersOf x ∈ omegaStar)
    (hx : (x 0).1 ≤ 1) (j : Fin 3) :
    (-1 : ℝ) ≤ (x j.succ).1 ∧ (x j.succ).1 ≤ 1 ∧
      -1 ≤ (x j.succ).2 ∧ (x j.succ).2 ≤ 1 := by
  rcases h with ⟨-, hn, -, -, -, hpos, -, hz⟩
  have he := plane_norm_sq (parametersOf x 0)
  rw [hz] at he
  change ‖parametersOf x 0‖ ^ 2 = (x 0).1 ^ 2 + (0 : ℝ) ^ 2 at he
  change 0 < (x 0).1 at hpos
  have h0 : ‖parametersOf x 0‖ ≤ 1 := by
    nlinarith [norm_nonneg (parametersOf x 0),
      mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 1 + (x 0).1 by linarith)]
  exact norm_coord_le_one ((hn j).1.trans h0)

private theorem square_bounds (r : Region) (x : Configuration) (hx : Contains r.box x) (j : Fin 3) :
    (-2 : ℝ) ≤ (x j.succ).1 ∧ (x j.succ).1 ≤ 2 ∧
      -2 ≤ (x j.succ).2 ∧ (x j.succ).2 ≤ 2 := by
  have h := hx j.succ
  cases r <;> fin_cases j <;>
    norm_num [Region.box, Rect.Contains, replace, xChild, initial, extendedInitial, rect] at h ⊢ <;>
    exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.2]⟩

private theorem segment_choice (r : Region) (x : Configuration) (hx : Contains r.box x) :
    ∃ upper : Bool, (xHalf (r.root 0) upper).Contains (x 0) ∧
      (r.box 0).xlo ≤ (xHalf (r.root 0) upper).xlo ∧
      (xHalf (r.root 0) upper).xhi ≤ (r.box 0).xhi := by
  cases r
  · exact ⟨false, hx 0, le_rfl, le_rfl⟩
  · exact ⟨true, hx 0, le_rfl, le_rfl⟩
  · exact ⟨true, hx 0, le_rfl, le_rfl⟩
  · have h := in_halfX (show (extendedInitial 0).Contains (x 0) from hx 0)
    rcases h with h | h
    · exact ⟨false, h, by decide +kernel, by decide +kernel⟩
    · exact ⟨true, h, by decide +kernel, by decide +kernel⟩
  · have h := in_halfX (show (extendedInitial 0).Contains (x 0) from hx 0)
    rcases h with h | h
    · exact ⟨false, h, by decide +kernel, by decide +kernel⟩
    · exact ⟨true, h, by decide +kernel, by decide +kernel⟩

/-- Each target point in a claim region belongs to a retained closed leaf of its mother root. -/
theorem Region.covers (r : Region) (x : Configuration) (hx : Contains r.box x)
    (hΩ : parametersOf x ∈ omegaStar) :
    ∃ path child, preliminaryPartition.leafBlock r.root path = some child ∧
      r.retains path = true ∧ Contains child x := by
  obtain ⟨upper, hs, hlo, hhi⟩ := segment_choice r x hx
  have h12 : (x 1).2 ≤ (x 2).2 := hΩ.2.2.1
  have h23 : (x 2).2 ≤ (x 3).2 := hΩ.2.2.2.1
  have h2 : 0 ≤ (x 2).2 := hΩ.2.2.2.2.1
  let a : Fin 3 → Fin 4 := fun j => band (x j.succ).1
  let b : Fin 3 → Fin 4 := ![firstBand r.lowerSide (x 1).2, band (x 2).2, band (x 3).2]
  let child := gridBox r.root upper a b
  let path := gridPath upper a b
  have hdecode : preliminaryPartition.leafBlock r.root path = some child := leaf_grid r upper a b
  have ha j := square_bounds r x hx j
  refine ⟨path, child, hdecode, ?_, ?_⟩
  · simp only [Region.retains, hdecode, decide_eq_true_eq]
    refine ⟨hlo, hhi, band_nonneg h2, firstBand_le r.lowerSide h12 h2, band_mono h23, ?_⟩
    cases r
    · intro j
      have h0 := (hx 0).2.1
      norm_num [Region.box, xChild, xHalf, replace, initial, rect] at h0
      obtain ⟨u, v, w, z⟩ := central_bounds x hΩ h0 j
      have hxy := band_central u v
      have hy := band_central w z
      fin_cases j <;> exact ⟨hxy.1, hxy.2, hy.1, hy.2⟩
    · have h := (hx 1).2.2.2
      norm_num [Region.box, replace, rect] at h
      exact firstBand_nonpos h
    · have h := (hx 1).2.2.1
      norm_num [Region.box, replace, rect] at h
      exact band_nonneg h
    · have h := (hx 1).2.2.2
      norm_num [Region.box, replace, rect] at h
      exact firstBand_nonpos h
    · have h := (hx 1).2.2.1
      norm_num [Region.box, replace, rect] at h
      exact band_nonneg h
  · intro j
    fin_cases j
    · exact hs
    · exact ⟨(band_mem (ha 0).1 (ha 0).2.1).1, (band_mem (ha 0).1 (ha 0).2.1).2,
        (firstBand_mem r.lowerSide (ha 0).2.2.1 (ha 0).2.2.2).1,
        (firstBand_mem r.lowerSide (ha 0).2.2.1 (ha 0).2.2.2).2⟩
    · exact ⟨(band_mem (ha 1).1 (ha 1).2.1).1, (band_mem (ha 1).1 (ha 1).2.1).2,
        (band_mem (ha 1).2.2.1 (ha 1).2.2.2).1, (band_mem (ha 1).2.2.1 (ha 1).2.2.2).2⟩
    · exact ⟨(band_mem (ha 2).1 (ha 2).2.1).1, (band_mem (ha 2).1 (ha 2).2.1).2,
        (band_mem (ha 2).2.2.1 (ha 2).2.2.2).1, (band_mem (ha 2).2.2.1 (ha 2).2.2.2).2⟩

private theorem height_regions {b : Block} {x : Configuration} (hx : Contains b x)
    (hrect : b 1 = rect 1 (-2) 2 (-2) 2) :
    Contains (replace b 1 (rect 1 (-2) 2 (-2) 0)) x ∨
      Contains (replace b 1 (rect 1 (-2) 2 0 2)) x := by
  have h : (rect 1 (-2) 2 (-2) 2).Contains (x 1) := hrect ▸ hx 1
  rcases in_halfY h with h | h
  · have hr : yHalf (rect 1 (-2) 2 (-2) 2) false = rect 1 (-2) 2 (-2) 0 := by
      apply rect_ext <;> decide +kernel
    exact Or.inl (in_replace hx (i := 1) (hr ▸ h))
  · have hr : yHalf (rect 1 (-2) 2 (-2) 2) true = rect 1 (-2) 2 0 2 := by
      apply rect_ext <;> decide +kernel
    exact Or.inr (in_replace hx (i := 1) (hr ▸ h))

private theorem ordinary_region (x : Configuration) (hx : Contains initial x) :
    ∃ r : Region, r.extended = false ∧ Contains r.box x := by
  rcases bisect_covers hx with h | h
  · exact ⟨.near, rfl, h⟩
  · rcases height_regions h (by rfl) with h | h
    · exact ⟨.ordinaryLower, rfl, h⟩
    · exact ⟨.ordinaryUpper, rfl, h⟩

private theorem extended_region (x : Configuration) (hx : Contains extendedInitial x) :
    ∃ r : Region, r.extended = true ∧ Contains r.box x := by
  rcases height_regions hx (by rfl) with h | h
  · exact ⟨.extendedLower, rfl, h⟩
  · exact ⟨.extendedUpper, rfl, h⟩

/-- The shared face of the cubic mother roots has a retained leaf on each side. -/
theorem retained_on_both_roots (x : Configuration) (hx : parametersOf x ∈ omegaStar)
    (hface : (x 0).1 = 2) :
    (∃ r : Region, r.extended = false ∧ ∃ path child, preliminaryPartition.leafBlock r.root path =
      some child ∧ r.retains path = true ∧ Contains child x) ∧
    (∃ r : Region, r.extended = true ∧ ∃ path child, preliminaryPartition.leafBlock r.root path =
      some child ∧ r.retains path = true ∧ Contains child x) := by
  obtain ⟨h0, h1⟩ := Task_G6_1.contains_both_roots_of_face x hx hface
  obtain ⟨r0, hr0, hbox0⟩ := ordinary_region x h0
  obtain ⟨r1, hr1, hbox1⟩ := extended_region x h1
  exact ⟨⟨r0, hr0, r0.covers x hbox0 hx⟩, ⟨r1, hr1, r1.covers x hbox1 hx⟩⟩

/-- The certificate interface for one claim region, using just the retained fixed paths. -/
def RetainedComparisons (p : PotentialId) (r : Region) : Prop :=
  ∀ path b, preliminaryPartition.leafBlock r.root path = some b →
    r.retains path = true → StrictOnBlock p b

theorem strictOnBlock_of_retained {p : PotentialId} {r : Region}
    (h : RetainedComparisons p r) : StrictOnBlock p r.box := by
  intro x hx hd
  obtain ⟨path, child, hpath, hretained, hchild⟩ :=
    r.covers x hx (Task_G6_4.domain_subset_omegaStar p hd)
  exact h path child hpath hretained x hchild hd

private theorem domain_omega {p : PotentialId} (hn : p ≠ .g3) {x : Parameters}
    (hx : x ∈ p.domain) : x ∈ omega := by
  cases p
  · exact (hn rfl).elim
  · exact hx.1
  · exact hx.1
  · exact hx.1
  · exact hx.1
  · exact upsilon_subset_omega hx

/-- Three closed blocks suffice for an ordinary run; the cubic run uses two more. -/
theorem fullDomain_of_blocks (p : PotentialId)
    (h : ∀ r : Region, (r.extended = false ∨ p = .g3) → StrictOnBlock p r.box) :
    FullDomainComparison p := by
  intro u hu
  let x : Configuration := fun i => (u i 0, u i 1)
  have he : parametersOf x = u := by
    funext i
    ext d
    fin_cases d <;> rfl
  have hx : parametersOf x ∈ p.domain := he ▸ hu
  have hc : ∃ r : Region, (r.extended = false ∨ p = .g3) ∧ Contains r.box x := by
    by_cases hc : p = .g3
    · rcases Task_G6_1.omegaStar_contains_roots x (Task_G6_4.domain_subset_omegaStar p hx)
        with h0 | h1
      · obtain ⟨r, hr, hbox⟩ := ordinary_region x h0
        exact ⟨r, Or.inl hr, hbox⟩
      · obtain ⟨r, -, hbox⟩ := extended_region x h1
        exact ⟨r, Or.inr hc, hbox⟩
    · obtain ⟨r, hr, hbox⟩ := ordinary_region x (Task_G6_1.omega_contains_initial x (domain_omega hc hx))
      exact ⟨r, Or.inl hr, hbox⟩
  obtain ⟨r, hr, hbox⟩ := hc
  simpa only [he] using h r hr x hbox hx

theorem fullDomain_of_retained (p : PotentialId)
    (h : ∀ r : Region, (r.extended = false ∨ p = .g3) → RetainedComparisons p r) :
    FullDomainComparison p :=
  fullDomain_of_blocks p (fun r hr => strictOnBlock_of_retained (h r hr))

/-- G6-5 consumes just the retained certificates and the independent four-box result. -/
theorem calculation_of_retained
    (h4 : ∀ r : Region, r.extended = false → RetainedComparisons .g4 r)
    (h5 : ∀ r : Region, r.extended = false → RetainedComparisons .g5Flat r)
    (h6 : ∀ r : Region, r.extended = false → RetainedComparisons .g6 r)
    (h10 : ∀ r : Region, r.extended = false → RetainedComparisons .g10Sharp r)
    (hSpecial : FullDomainComparison .g10SharpSharp) : Contracts.Calculation :=
  calculation_of_comparisons
    (fullDomain_of_retained .g4 (fun r h => h.elim (h4 r) (fun he => by cases he)))
    (fullDomain_of_retained .g5Flat (fun r h => h.elim (h5 r) (fun he => by cases he)))
    (fullDomain_of_retained .g6 (fun r h => h.elim (h6 r) (fun he => by cases he)))
    (fullDomain_of_retained .g10Sharp (fun r h => h.elim (h10 r) (fun he => by cases he)))
    hSpecial

end

end FivePointEnergy.Tasks.G6.ReducedCoverage
