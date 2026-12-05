module

public import FivePointEnergy.TaskStatements.G6
public import FivePointEnergy.Tasks.G6.Task_G6_2.OmegaExclusion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # G6-1: mother roots, predivision and vertex norm bounds (Schwartz v4, §§10.1, 10.3)

Delivery for `FivePointEnergy.Tasks.G6.Task_G6_1.proof`, target path
`FivePointEnergy/Tasks/G6/Task_G6_1.lean`.

`TaskStatements.G6.PredivisionAndNormBounds` has four parts.

* `Ω` lies in the ordinary root `[0, 2] × ([-2, 2]²)³`, and `Ω*` lies in the union of this
  root and the extended root `[2, 4] × ([-2, 2]²)³`.
* `preliminaryPartition` bisects the segment once and quarters each square twice. Every leaf
  block of either root is therefore an explicit dyadic sub-box, and its components satisfy
  the shape conditions of `AlmostAcceptable` by exact rational evaluation.
* The vertex norm bounds are `Task_G6_2.OmegaExclusion.vertexNormSq_bounds`.

Shared faces belong to both sides: a point on the dividing line of a split lies in both closed
halves, and a point of `Ω*` with `p₀₁ = 2` lies in both roots.
-/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Task_G6_1

open FivePointEnergy.G6
open FivePointEnergy.TaskStatements.G6

/-! ### The two mother roots -/

private theorem coord_bounds_of_norm_lt {p : Plane} (hp : ‖p‖ < 3 / 2) :
    (-2 : ℝ) ≤ p 0 ∧ p 0 ≤ 2 ∧ (-2 : ℝ) ≤ p 1 ∧ p 1 ≤ 2 := by
  have hsq := plane_norm_sq p
  have h94 : ‖p‖ ^ 2 < 9 / 4 := by nlinarith [norm_nonneg p]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]

/-- A later component with norm below `3/2` lies in the square `[-2, 2]²` of both roots. -/
private theorem contains_square_of_norm_lt (x : Configuration) (j : Fin 3)
    (hj : ‖parametersOf x j.succ‖ < 3 / 2) : (initial j.succ).Contains (x j.succ) := by
  obtain ⟨h1, h2, h3, h4⟩ := coord_bounds_of_norm_lt hj
  change (-2 : ℝ) ≤ (x j.succ).1 at h1
  change (x j.succ).1 ≤ 2 at h2
  change (-2 : ℝ) ≤ (x j.succ).2 at h3
  change (x j.succ).2 ≤ 2 at h4
  have hinit : initial j.succ = rect 1 (-2) 2 (-2) 2 := by fin_cases j <;> rfl
  rw [hinit]
  unfold Rect.Contains
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [rect] <;> linarith

private theorem extendedInitial_succ (j : Fin 3) : extendedInitial j.succ = initial j.succ := by
  simp [extendedInitial, replace, Fin.succ_ne_zero]

private theorem contains_initial_of (x : Configuration)
    (hnorm : ∀ j : Fin 3, ‖parametersOf x j.succ‖ < 3 / 2)
    (h0 : 0 ≤ (x 0).1) (h2 : (x 0).1 ≤ 2) (hy : (x 0).2 = 0) : Contains initial x := by
  intro i
  induction i using Fin.cases with
  | zero =>
    unfold Rect.Contains
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [initial, rect] <;> linarith
  | succ j => exact contains_square_of_norm_lt x j (hnorm j)

private theorem contains_extendedInitial_of (x : Configuration)
    (hnorm : ∀ j : Fin 3, ‖parametersOf x j.succ‖ < 3 / 2)
    (h2 : 2 ≤ (x 0).1) (h4 : (x 0).1 ≤ 4) (hy : (x 0).2 = 0) :
    Contains extendedInitial x := by
  intro i
  induction i using Fin.cases with
  | zero =>
    unfold Rect.Contains
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [extendedInitial, replace, rect] <;> linarith
  | succ j =>
    rw [extendedInitial_succ]
    exact contains_square_of_norm_lt x j (hnorm j)

/-- `Ω` lies in the ordinary mother root `[0, 2] × ([-2, 2]²)³`. -/
theorem omega_contains_initial (x : Configuration) (hx : parametersOf x ∈ omega) :
    Contains initial x := by
  rcases hx with ⟨-, hnorm, -, -, -, h0, h2, hy⟩
  exact contains_initial_of x (fun j => (hnorm j).2) h0.le h2 hy

/-- `Ω*` lies in the union of the two mother roots. -/
theorem omegaStar_contains_roots (x : Configuration) (hx : parametersOf x ∈ omegaStar) :
    Contains initial x ∨ Contains extendedInitial x := by
  rcases hx with ⟨-, hnorm, -, -, -, h0, h4, hy⟩
  change (0 : ℝ) < (x 0).1 at h0
  change (x 0).1 ≤ 4 at h4
  rcases le_total (x 0).1 2 with h2 | h2
  · exact .inl (contains_initial_of x (fun j => (hnorm j).2) h0.le h2 hy)
  · exact .inr (contains_extendedInitial_of x (fun j => (hnorm j).2) h2 h4 hy)

/-- Points of `Ω*` on the shared face `p₀₁ = 2` lie in both mother roots. -/
theorem contains_both_roots_of_face (x : Configuration) (hx : parametersOf x ∈ omegaStar)
    (h2 : (x 0).1 = 2) : Contains initial x ∧ Contains extendedInitial x := by
  rcases hx with ⟨-, hnorm, -, -, -, -, -, hy⟩
  exact ⟨contains_initial_of x (fun j => (hnorm j).2) (by rw [h2]; norm_num) h2.le hy,
    contains_extendedInitial_of x (fun j => (hnorm j).2) h2.ge (by rw [h2]; norm_num) hy⟩

/-! ### Shared faces of a split -/

/-- A point on the dividing line of `xHalf` lies in both closed halves. -/
theorem xHalf_contains_both {r : Rect} {p : ℝ × ℝ} (hp : r.Contains p)
    (hm : p.1 = ((r.xlo + r.xhi) / 2 : ℚ)) :
    (xHalf r false).Contains p ∧ (xHalf r true).Contains p :=
  ⟨⟨hp.1, hm.le, hp.2.2.1, hp.2.2.2⟩, ⟨hm.ge, hp.2.1, hp.2.2.1, hp.2.2.2⟩⟩

/-- A point on the dividing line of `yHalf` lies in both closed halves. -/
theorem yHalf_contains_both {r : Rect} {p : ℝ × ℝ} (hp : r.Contains p)
    (hm : p.2 = ((r.ylo + r.yhi) / 2 : ℚ)) :
    (yHalf r false).Contains p ∧ (yHalf r true).Contains p :=
  ⟨⟨hp.1, hp.2.1, hp.2.2.1, hm.le⟩, ⟨hp.1, hp.2.1, hm.ge, hp.2.2.2⟩⟩

/-! ### Following a path through the fixed tree -/

theorem leafBlock_leaf {b c : Block} {path : List (Fin 4)}
    (h : Partition.leaf.leafBlock b path = some c) : c = b := by
  cases path with
  | nil =>
    simp only [Partition.leafBlock, Option.some.injEq] at h
    exact h.symm
  | cons k path => simp [Partition.leafBlock] at h

/-- A path through a bisection with equal subtrees continues in one half. -/
theorem leafBlock_bisect_self {t : Partition} {b c : Block} {path : List (Fin 4)}
    (h : (Partition.bisect t t).leafBlock b path = some c) :
    ∃ (u : Bool) (path' : List (Fin 4)), t.leafBlock (xChild b u) path' = some c := by
  cases path with
  | nil => simp [Partition.leafBlock] at h
  | cons k path =>
    simp only [Partition.leafBlock] at h
    split_ifs at h <;> first
      | exact ⟨false, path, h⟩
      | exact ⟨true, path, h⟩

/-- A path through a uniform quartering continues in one of the four quarters. -/
theorem leafBlock_uniformQuarter {t : Partition} {i : Fin 3} {b c : Block}
    {path : List (Fin 4)} (h : (t.uniformQuarter i).leafBlock b path = some c) :
    ∃ (right top : Bool) (path' : List (Fin 4)),
      t.leafBlock (xyChild b i.succ right top) path' = some c := by
  cases path with
  | nil => simp [Partition.uniformQuarter, Partition.leafBlock] at h
  | cons k path =>
    simp only [Partition.uniformQuarter, Partition.leafBlock] at h
    split_ifs at h <;> first
      | exact ⟨false, false, path, h⟩
      | exact ⟨true, false, path, h⟩
      | exact ⟨true, true, path, h⟩
      | exact ⟨false, true, path, h⟩

/-- Two successive quarterings of one square component, as performed by `xyChild`. -/
def twoQuarters (r : Rect) (r₁ t₁ r₂ t₂ : Bool) : Rect :=
  yHalf (xHalf (yHalf (xHalf r r₁) t₁) r₂) t₂

/-- Every leaf of the predivision halves the segment once and quarters each square twice. -/
theorem preliminary_leaf_components {root c : Block} {path : List (Fin 4)}
    (h : preliminaryPartition.leafBlock root path = some c) :
    ∃ u : Bool, c 0 = xHalf (root 0) u ∧
      ∀ j : Fin 3, ∃ r₁ t₁ r₂ t₂ : Bool, c j.succ = twoQuarters (root j.succ) r₁ t₁ r₂ t₂ := by
  simp only [preliminaryPartition] at h
  obtain ⟨u, p₁, h₁⟩ := leafBlock_bisect_self h
  obtain ⟨r₁, t₁, p₂, h₂⟩ := leafBlock_uniformQuarter h₁
  obtain ⟨r₂, t₂, p₃, h₃⟩ := leafBlock_uniformQuarter h₂
  obtain ⟨r₃, t₃, p₄, h₄⟩ := leafBlock_uniformQuarter h₃
  obtain ⟨r₄, t₄, p₅, h₅⟩ := leafBlock_uniformQuarter h₄
  obtain ⟨r₅, t₅, p₆, h₆⟩ := leafBlock_uniformQuarter h₅
  obtain ⟨r₆, t₆, p₇, h₇⟩ := leafBlock_uniformQuarter h₆
  obtain rfl := leafBlock_leaf h₇
  refine ⟨u, ?_, fun j => ?_⟩
  · simp [xyChild, xChild, replace]
  · fin_cases j
    · exact ⟨r₁, t₁, r₂, t₂, by simp [xyChild, xChild, replace, twoQuarters]⟩
    · exact ⟨r₃, t₃, r₄, t₄, by simp [xyChild, xChild, replace, twoQuarters]⟩
    · exact ⟨r₅, t₅, r₆, t₆, by simp [xyChild, xChild, replace, twoQuarters]⟩

/-! ### Shapes of the predivision leaves -/

/-- The conditions of `AlmostAcceptable` on the segment component. -/
abbrev SegmentShape (r : Rect) : Prop :=
  r.ylo = 0 ∧ r.yhi = 0 ∧ 0 ≤ r.xlo ∧ r.xlo ≤ r.xhi ∧ r.xhi - r.xlo ≤ 1

/-- The conditions of `AlmostAcceptable` on a square component. -/
abbrev SquareShape (r : Rect) : Prop :=
  (-2 : ℚ) ≤ r.xlo ∧ r.xlo ≤ r.xhi ∧ r.xhi ≤ 2 ∧
    -2 ≤ r.ylo ∧ r.ylo ≤ r.yhi ∧ r.yhi ≤ 2 ∧
    r.xhi - r.xlo = r.yhi - r.ylo ∧ r.xhi - r.xlo ≤ 1 ∧
    0 ≤ r.xlo * r.xhi ∧ 0 ≤ r.ylo * r.yhi

theorem almostAcceptable_of_shapes {b : Block} (h₀ : SegmentShape (b 0))
    (hj : ∀ j : Fin 3, SquareShape (b j.succ)) : AlmostAcceptable b :=
  ⟨h₀.1, h₀.2.1, h₀.2.2.1, h₀.2.2.2.1, h₀.2.2.2.2, hj⟩

/-- Both halves of the segment component of either root. -/
theorem segmentShape_xHalf (u : Bool) :
    SegmentShape (xHalf (rect 1 0 2 0 0) u) ∧ SegmentShape (xHalf (rect 1 2 4 0 0) u) := by
  cases u <;> decide +kernel

/-- All sixteen unit squares obtained by quartering `[-2, 2]²` twice. -/
theorem squareShape_twoQuarters (r₁ t₁ r₂ t₂ : Bool) :
    SquareShape (twoQuarters (rect 1 (-2) 2 (-2) 2) r₁ t₁ r₂ t₂) := by
  cases r₁ <;> cases t₁ <;> cases r₂ <;> cases t₂ <;> decide +kernel

/-- Every leaf block of either mother root is almost acceptable. -/
theorem leaf_almostAcceptable {root : Block} (hroot : root = initial ∨ root = extendedInitial)
    {path : List (Fin 4)} {c : Block} (h : preliminaryPartition.leafBlock root path = some c) :
    AlmostAcceptable c := by
  obtain ⟨u, h₀, hsq⟩ := preliminary_leaf_components h
  refine almostAcceptable_of_shapes ?_ fun j => ?_
  · rw [h₀]
    rcases hroot with rfl | rfl
    · exact (segmentShape_xHalf u).1
    · exact (segmentShape_xHalf u).2
  · obtain ⟨r₁, t₁, r₂, t₂, hc⟩ := hsq j
    have hroot_j : root j.succ = rect 1 (-2) 2 (-2) 2 := by
      rcases hroot with rfl | rfl
      · fin_cases j <;> rfl
      · rw [extendedInitial_succ]
        fin_cases j <;> rfl
    rw [hc, hroot_j]
    exact squareShape_twoQuarters r₁ t₁ r₂ t₂

/-! ### Assembly -/

/-- G6-1: mother roots, almost acceptable predivision leaves and vertex norm bounds. -/
theorem proof : PredivisionAndNormBounds :=
  ⟨omega_contains_initial, omegaStar_contains_roots,
    fun _ hroot _ _ h => leaf_almostAcceptable hroot h,
    Task_G6_2.OmegaExclusion.vertexNormSq_bounds⟩

end FivePointEnergy.Tasks.G6.Task_G6_1
