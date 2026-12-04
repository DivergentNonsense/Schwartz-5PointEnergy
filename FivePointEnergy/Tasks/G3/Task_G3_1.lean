module

public import FivePointEnergy.TaskStatements.G3
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G3-1: rotation, two displacements and the sign split of B41 (Schwartz v4 §6.1–6.2, §6.6)

Delivery for `FivePointEnergy.Tasks.G3.Task_G3_1.proof`, target path
`FivePointEnergy/Tasks/G3/Task_G3_1.lean`.

The three-step map of §6.1 on `upsilon`: a rotation `rotateAvatar` that puts `p 0 - p 2` on the
horizontal axis, a horizontal displacement `horizontalStep`, and a vertical displacement
`verticalStep`. We prove that the rotated avatar lies in the closed box `rotatedBox` (Lemma 6.1),
that the rotation preserves every spherical chord square, that `horizontalStep` sends `rotatedBox`
into `horizontalBox`, that the composite of the three steps is `Contracts.symmetrize` (Lemma 6.2),
that every intermediate avatar is valid, that the two radii lie in `[416/512, 498/512]` and
`[348/512, 465/512]`, that axis-symmetric inputs are fixed, and the four-variable closed-box
parametrization of the two sign cases of B41 (Lemma 6.10).

## Method (执行说明 G3-1)

All coordinates are scaled by `512`. With `512 p 0 = (A, 0)`, `512 p 2 = (B, C)`, `D = A - B ≥ 833`
and `L = √(D² + C²)`, the rotation is the orthogonal matrix with `α = D/L`, `β = C/L`, acting on
scaled coordinates by `(α X - β Y, β X + α Y)`. The algebraic law `rot_coord_sq` (`α² + β² = 1`)
gives preservation of planar norms and distances, hence of chord squares through
`chordSq_inverseStereo` and `chordSq_inverseStereo_northPole`. The box bounds follow from
`β ≤ 24/833`, `432/433 ≤ α ≤ 1` and `1 - α = C² / (L (L + D)) ≤ 1/2000`; the rotated points `0`
and `2` have the same height and their horizontal gap is `L`, and the norm order is inherited.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace FivePointEnergy.Tasks.G3.Task_G3_1

open FivePointEnergy (Parameters plane axisParameters upsilon axisSymmetric avatar chordSq Valid)
open FivePointEnergy.TaskStatements.G3 (rotateAvatar rotatedBox horizontalStep horizontalBox
  verticalStep lerp512 verticalCoordinates)
open FivePointEnergy.Contracts (symmetrize)

/-! ### The rotation law -/

/-- The rotation law: the matrix `(dx, -dy; dy, dx)` divided by `len`, with `len² = dx² + dy²`,
preserves the sum of squares of a coordinate pair. -/
theorem rot_coord_sq (dx dy len a b : ℝ) (hlen : len ^ 2 = dx ^ 2 + dy ^ 2) (hne : len ≠ 0) :
    ((dx * a - dy * b) / len) ^ 2 + ((dy * a + dx * b) / len) ^ 2 = a ^ 2 + b ^ 2 := by
  have hsum : (dx * a - dy * b) ^ 2 + (dy * a + dx * b) ^ 2 = len ^ 2 * (a ^ 2 + b ^ 2) := by
    rw [hlen]; ring
  rw [div_pow, div_pow, ← add_div, hsum]
  exact mul_div_cancel_left₀ _ (pow_ne_zero 2 hne)

/-- `upsilon` forces `p 2 0 < p 0 0`, so the rotation of `p` is well defined. -/
theorem upsilon_dx_pos {p : Parameters} (hp : p ∈ upsilon) : p 2 0 < p 0 0 := by
  simp only [upsilon, Set.mem_ofPred_eq] at hp
  obtain ⟨_, hA0, _, _, _, _, _, _, _, h20b, _, _, _, _, _, _⟩ := hp
  linarith

/-- The rotation length is positive. -/
theorem rotateAvatar_length_pos {p : Parameters} (hx : p 2 0 < p 0 0) :
    0 < Real.sqrt ((p 0 0 - p 2 0) ^ 2 + (p 2 1 - p 0 1) ^ 2) := by
  have h1 : 0 < (p 0 0 - p 2 0) ^ 2 := sq_pos_of_pos (sub_pos.mpr hx)
  have h2 : 0 ≤ (p 2 1 - p 0 1) ^ 2 := sq_nonneg _
  exact Real.sqrt_pos.2 (by linarith)

/-- The coordinates of the rotated points. -/
theorem rotateAvatar_coord0 (p : Parameters) (i : Fin 4) :
    rotateAvatar p i 0 = ((p 0 0 - p 2 0) * p i 0 - (p 2 1 - p 0 1) * p i 1) /
      Real.sqrt ((p 0 0 - p 2 0) ^ 2 + (p 2 1 - p 0 1) ^ 2) := rfl

theorem rotateAvatar_coord1 (p : Parameters) (i : Fin 4) :
    rotateAvatar p i 1 = ((p 2 1 - p 0 1) * p i 0 + (p 0 0 - p 2 0) * p i 1) /
      Real.sqrt ((p 0 0 - p 2 0) ^ 2 + (p 2 1 - p 0 1) ^ 2) := rfl

/-- The rotation preserves planar norms. -/
theorem rotateAvatar_norm_sq {p : Parameters} (hx : p 2 0 < p 0 0) (i : Fin 4) :
    ‖rotateAvatar p i‖ ^ 2 = ‖p i‖ ^ 2 := by
  have hlen := rotateAvatar_length_pos hx
  have hsq : (Real.sqrt ((p 0 0 - p 2 0) ^ 2 + (p 2 1 - p 0 1) ^ 2)) ^ 2 =
      (p 0 0 - p 2 0) ^ 2 + (p 2 1 - p 0 1) ^ 2 := Real.sq_sqrt (by positivity)
  rw [plane_norm_sq, plane_norm_sq, rotateAvatar_coord0, rotateAvatar_coord1]
  exact rot_coord_sq _ _ _ _ _ hsq hlen.ne'

/-- The rotation preserves planar distances. -/
theorem rotateAvatar_dist_sq {p : Parameters} (hx : p 2 0 < p 0 0) (i j : Fin 4) :
    dist (rotateAvatar p i) (rotateAvatar p j) ^ 2 = dist (p i) (p j) ^ 2 := by
  have hlen := rotateAvatar_length_pos hx
  have hsq : (Real.sqrt ((p 0 0 - p 2 0) ^ 2 + (p 2 1 - p 0 1) ^ 2)) ^ 2 =
      (p 0 0 - p 2 0) ^ 2 + (p 2 1 - p 0 1) ^ 2 := Real.sq_sqrt (by positivity)
  have e0 : rotateAvatar p i 0 - rotateAvatar p j 0 =
      ((p 0 0 - p 2 0) * (p i 0 - p j 0) - (p 2 1 - p 0 1) * (p i 1 - p j 1)) /
        Real.sqrt ((p 0 0 - p 2 0) ^ 2 + (p 2 1 - p 0 1) ^ 2) := by
    simp only [rotateAvatar, plane_zero]
    ring
  have e1 : rotateAvatar p i 1 - rotateAvatar p j 1 =
      ((p 2 1 - p 0 1) * (p i 0 - p j 0) + (p 0 0 - p 2 0) * (p i 1 - p j 1)) /
        Real.sqrt ((p 0 0 - p 2 0) ^ 2 + (p 2 1 - p 0 1) ^ 2) := by
    simp only [rotateAvatar, plane_one]
    ring
  rw [dist_eq_norm, plane_sub_norm_sq, dist_eq_norm, plane_sub_norm_sq]
  show (rotateAvatar p i 0 - rotateAvatar p j 0) ^ 2 + (rotateAvatar p i 1 - rotateAvatar p j 1) ^ 2
    = _
  rw [e0, e1]
  exact rot_coord_sq _ _ _ _ _ hsq hlen.ne'

/-- Lemma 6.1 (invariance): the rotation preserves all chord squares of the avatar. -/
theorem rotateAvatar_chordSq {p : Parameters} (hx : p 2 0 < p 0 0) (i j : Fin 5) :
    chordSq (avatar (rotateAvatar p) i) (avatar (rotateAvatar p) j) =
      chordSq (avatar p i) (avatar p j) := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · rfl
    · simp only [avatar_castSucc, avatar_last]
      rw [chordSq_comm northPole (inverseStereo (rotateAvatar p j)),
        chordSq_comm northPole (inverseStereo (p j)), chordSq_inverseStereo_northPole,
        chordSq_inverseStereo_northPole, rotateAvatar_norm_sq hx]
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [avatar_castSucc, avatar_last]
      rw [chordSq_inverseStereo_northPole, chordSq_inverseStereo_northPole,
        rotateAvatar_norm_sq hx]
    · simp only [avatar_castSucc]
      rw [chordSq_inverseStereo, chordSq_inverseStereo, rotateAvatar_norm_sq hx,
        rotateAvatar_norm_sq hx, rotateAvatar_dist_sq hx]

/-! ### Small planar facts -/

/-- The Euclidean inner product of the plane in coordinates. -/
theorem plane_inner (x y : Plane) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, mul_comm]

/-- A square pyramid with positive parameters has five distinct points. -/
theorem axisParameters_valid {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Valid (avatar (axisParameters x y)) := by
  rw [valid_avatar_iff]
  intro i j heq
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | (have h₀ := congrArg (fun r : Plane => r 0) heq
       have h₁ := congrArg (fun r : Plane => r 1) heq
       norm_num [axisParameters] at h₀ h₁
       linarith)

/-- The coordinate boxes of `upsilon` separate the four points. -/
theorem upsilon_injective {p : Parameters} (hp : p ∈ upsilon) : Function.Injective p := by
  simp only [upsilon, Set.mem_ofPred_eq] at hp
  obtain ⟨_, hA0, _, _, _, h10b, _, h11b, _, h20b, h21a, h21b, _, h30b, h31a, _⟩ := hp
  have ne01 : p 0 ≠ p 1 := fun h => by linarith [congrArg (fun r : Plane => r 0) h]
  have ne02 : p 0 ≠ p 2 := fun h => by linarith [congrArg (fun r : Plane => r 0) h]
  have ne03 : p 0 ≠ p 3 := fun h => by linarith [congrArg (fun r : Plane => r 0) h]
  have ne12 : p 1 ≠ p 2 := fun h => by linarith [congrArg (fun r : Plane => r 1) h]
  have ne13 : p 1 ≠ p 3 := fun h => by linarith [congrArg (fun r : Plane => r 1) h]
  have ne23 : p 2 ≠ p 3 := fun h => by linarith [congrArg (fun r : Plane => r 1) h]
  intro i j heq
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | exact absurd heq ne01 | exact absurd heq ne02 | exact absurd heq ne03
    | exact absurd heq ne12 | exact absurd heq ne13 | exact absurd heq ne23
    | exact absurd heq.symm ne01 | exact absurd heq.symm ne02 | exact absurd heq.symm ne03
    | exact absurd heq.symm ne12 | exact absurd heq.symm ne13 | exact absurd heq.symm ne23

/-- The horizontal and the vertical step act on the coordinates of the rotated avatar. -/
theorem verticalStep_horizontalStep (q : Parameters) :
    verticalStep (horizontalStep q) =
      axisParameters ((q 0 0 - q 2 0) / 2) ((q 3 1 - q 1 1) / 2) := rfl

/-- Pythagoras for the component of `(w0, w1)` orthogonal to `(dx, v1)` with `v1 = -dy`:
its squared length is the squared cross term `(dy w0 + dx w1)² / (dx² + dy²)`. -/
theorem perp_sq (dx dy v1 w0 w1 : ℝ) (hv1 : v1 + dy = 0) (hSQ : dx ^ 2 + dy ^ 2 ≠ 0) :
    (dx ^ 2 + dy ^ 2) * ((w0 - (dx * w0 + v1 * w1) / (dx ^ 2 + dy ^ 2) * dx) ^ 2 +
      (w1 - (dx * w0 + v1 * w1) / (dx ^ 2 + dy ^ 2) * v1) ^ 2) = (dy * w0 + dx * w1) ^ 2 := by
  have h : v1 = -dy := by linarith
  rw [h]
  field_simp [hSQ]
  ring

/-- Linear bound for the first rotated coordinate of points in the side boxes. -/
theorem rot_bound (α β x y : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 24 / 833)
    (hx : |x| ≤ 16) (hy : |y| ≤ 464) : |α * x - β * y| ≤ 32 := by
  have h1 : |α * x| ≤ 16 := by
    rw [abs_mul]
    calc |α| * |x| ≤ 1 * 16 :=
        mul_le_mul (abs_le.mpr ⟨by linarith, hα1⟩) hx (abs_nonneg _) (by norm_num)
      _ = 16 := by norm_num
  have h2 : |β * y| ≤ 464 * (24 / 833) := by
    rw [abs_mul, abs_of_nonneg hβ0]
    calc β * |y| ≤ β * 464 := mul_le_mul_of_nonneg_left hy hβ0
      _ = 464 * β := by ring
      _ ≤ 464 * (24 / 833) := mul_le_mul_of_nonneg_left hβ1 (by norm_num)
  calc |α * x - β * y| ≤ |α * x| + |-(β * y)| := abs_add_le _ _
    _ = |α * x| + |β * y| := by rw [abs_neg]
    _ ≤ 16 + 464 * (24 / 833) := add_le_add h1 h2
    _ ≤ 32 := by norm_num

/-- The rotated height of a point in a side box moves by less than one unit. -/
theorem rot_height_bound (α β x y : ℝ) (hα1 : α ≤ 1) (ht : 1 - α ≤ 1 / 2000)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 24 / 833) (hx : |x| ≤ 16) (hy : |y| ≤ 464) :
    |β * x + α * y - y| ≤ 1 := by
  have h1 : |β * x| ≤ 16 * (24 / 833) := by
    rw [abs_mul, abs_of_nonneg hβ0]
    calc β * |x| ≤ β * 16 := mul_le_mul_of_nonneg_left hx hβ0
      _ = 16 * β := by ring
      _ ≤ 16 * (24 / 833) := mul_le_mul_of_nonneg_left hβ1 (by norm_num)
  have h2 : |(α - 1) * y| ≤ 464 / 2000 := by
    rw [abs_mul, show α - 1 = -(1 - α) from by ring, abs_neg,
      abs_of_nonneg (show 0 ≤ 1 - α by linarith)]
    calc (1 - α) * |y| ≤ (1 / 2000) * |y| := mul_le_mul_of_nonneg_right ht (abs_nonneg y)
      _ ≤ (1 / 2000) * 464 := mul_le_mul_of_nonneg_left hy (by norm_num)
      _ = 464 / 2000 := by ring
  calc |β * x + α * y - y| = |β * x + (α - 1) * y| := by ring_nf
    _ ≤ |β * x| + |(α - 1) * y| := abs_add_le _ _
    _ ≤ 16 * (24 / 833) + 464 / 2000 := add_le_add h1 h2
    _ ≤ 1 := by norm_num

/-! ### Lemma 6.1: the rotated avatar lies in the closed box -/

/-- The cosines `α = dx / len`, `β = dy / len` of the rotation of a configuration in `upsilon`
(with `512 · dx ≥ 833` and `512 · dy ≤ 24`). -/
theorem rotation_cosines (dx dy len : ℝ) (hdx : 0 < dx) (hdy : 0 ≤ dy) (hlen : 0 < len)
    (hsq : len ^ 2 = dx ^ 2 + dy ^ 2) (hD0 : 833 / 512 ≤ dx) (hdy1 : dy ≤ 24 / 512) :
    0 < dx / len ∧ dx / len ≤ 1 ∧ 432 / 433 ≤ dx / len ∧ 0 ≤ dy / len ∧ dy / len ≤ 24 / 833 ∧
      1 - dx / len ≤ 1 / 2000 := by
  have hdxle : dx ≤ len := (sq_le_sq₀ hdx.le hlen.le).mp (by rw [hsq]; linarith [sq_nonneg dy])
  have h1 : 0 < dx / len := div_pos hdx hlen
  have h2 : dx / len ≤ 1 := (div_le_one hlen).2 hdxle
  have h4 : 0 ≤ dy / len := div_nonneg hdy hlen.le
  have h5 : dy / len ≤ 24 / 833 := by
    rw [div_le_div_iff₀ hlen (by norm_num : (0 : ℝ) < 833)]
    calc dy * 833 ≤ (24 / 512) * 833 := mul_le_mul_of_nonneg_right hdy1 (by norm_num)
      _ = 24 * (833 / 512) := by ring
      _ ≤ 24 * dx := mul_le_mul_of_nonneg_left hD0 (by norm_num)
      _ ≤ 24 * len := mul_le_mul_of_nonneg_left hdxle (by norm_num)
  have hdx2 : (833 / 512) ^ 2 ≤ dx ^ 2 := (sq_le_sq₀ (by norm_num) hdx.le).2 hD0
  have hdy2 : dy ^ 2 ≤ (24 / 512) ^ 2 := (sq_le_sq₀ hdy (by norm_num)).2 hdy1
  have h3 : 432 / 433 ≤ dx / len := by
    refine (sq_le_sq₀ (show (0 : ℝ) ≤ 432 / 433 by positivity) h1.le).mp ?_
    rw [div_pow, div_pow, hsq, le_div_iff₀ (by positivity)]
    linarith
  have hkey : (len - dx) * (len + dx) = dy ^ 2 := by
    linear_combination hsq
  have ht : (1 - dx / len) * len = len - dx := by
    linear_combination (-dx) * mul_inv_cancel₀ hlen.ne'
  have ht2 : (1 - dx / len) * (len * (len + dx)) = dy ^ 2 := by
    rw [← mul_assoc, ht, hkey]
  have hprod : 2 * dx ^ 2 ≤ len * (len + dx) := by
    calc len * (len + dx) ≥ dx * (dx + dx) :=
          mul_le_mul hdxle (by linarith) (by positivity) hlen.le
      _ = 2 * dx ^ 2 := by ring
  have hD : 0 < len * (len + dx) := by positivity
  have hle : 2000 * dy ^ 2 ≤ len * (len + dx) := by
    calc 2000 * dy ^ 2 ≤ 2000 * (24 / 512) ^ 2 := mul_le_mul_of_nonneg_left hdy2 (by norm_num)
      _ ≤ 2 * (833 / 512) ^ 2 := by norm_num
      _ ≤ 2 * dx ^ 2 := mul_le_mul_of_nonneg_left hdx2 (by norm_num)
      _ ≤ len * (len + dx) := hprod
  have h6 : 1 - dx / len ≤ 1 / 2000 := by
    refine le_of_mul_le_mul_left ?_ hD
    rw [show (len * (len + dx)) * (1 - dx / len) = dy ^ 2 from by
      rw [mul_comm (len * (len + dx)) (1 - dx / len)]; exact ht2]
    linarith
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Lemma 6.1: the coordinate bounds of the rotated avatar of a configuration in `upsilon`. -/
theorem rotation_mem_facts {p : Parameters} (hp : p ∈ upsilon) :
    (∀ j : Fin 3, ‖rotateAvatar p j.succ‖ ≤ ‖rotateAvatar p 0‖) ∧
      (432 : ℝ) ≤ 512 * rotateAvatar p 0 0 ∧ 512 * rotateAvatar p 0 0 ≤ 498 ∧
      (-16 : ℝ) ≤ 512 * rotateAvatar p 0 1 ∧ 512 * rotateAvatar p 0 1 ≤ 16 ∧
      (-32 : ℝ) ≤ 512 * rotateAvatar p 1 0 ∧ 512 * rotateAvatar p 1 0 ≤ 32 ∧
      (-465 : ℝ) ≤ 512 * rotateAvatar p 1 1 ∧ 512 * rotateAvatar p 1 1 ≤ -348 ∧
      (-498 : ℝ) ≤ 512 * rotateAvatar p 2 0 ∧ 512 * rotateAvatar p 2 0 ≤ -400 ∧
      (-32 : ℝ) ≤ 512 * rotateAvatar p 3 0 ∧ 512 * rotateAvatar p 3 0 ≤ 32 ∧
      (348 : ℝ) ≤ 512 * rotateAvatar p 3 1 ∧ 512 * rotateAvatar p 3 1 ≤ 465 ∧
      rotateAvatar p 0 1 = rotateAvatar p 2 1 := by
  have hx := upsilon_dx_pos hp
  simp only [upsilon, Set.mem_ofPred_eq] at hp
  obtain ⟨hnorm, hA0, hA1, h01, h10a, h10b, h11a, h11b, h20a, h20b, h21a, h21b, h30a, h30b,
    h31a, h31b⟩ := hp
  have hdx : 0 < p 0 0 - p 2 0 := sub_pos.mpr hx
  have hdy : 0 ≤ p 2 1 - p 0 1 := by rw [h01]; linarith
  have hdy1 : p 2 1 - p 0 1 ≤ 24 / 512 := by rw [h01]; linarith
  have hD0 : 833 / 512 ≤ p 0 0 - p 2 0 := by linarith
  have hlen := rotateAvatar_length_pos hx
  have hsq : (Real.sqrt ((p 0 0 - p 2 0) ^ 2 + (p 2 1 - p 0 1) ^ 2)) ^ 2 =
      (p 0 0 - p 2 0) ^ 2 + (p 2 1 - p 0 1) ^ 2 := Real.sq_sqrt (by positivity)
  obtain ⟨α, hα⟩ : ∃ α, α = (p 0 0 - p 2 0) /
      Real.sqrt ((p 0 0 - p 2 0) ^ 2 + (p 2 1 - p 0 1) ^ 2) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = (p 2 1 - p 0 1) /
      Real.sqrt ((p 0 0 - p 2 0) ^ 2 + (p 2 1 - p 0 1) ^ 2) := ⟨_, rfl⟩
  obtain ⟨hα0, hα1, hα433, hβ0, hβ1, ht1⟩ :=
    rotation_cosines _ _ _ hdx hdy hlen hsq hD0 hdy1
  rw [← hα] at hα0 hα1 hα433 ht1
  rw [← hβ] at hβ0 hβ1
  -- scaled coordinates of the rotated points
  have hq0 (i : Fin 4) :
      512 * rotateAvatar p i 0 = α * (512 * p i 0) - β * (512 * p i 1) := by
    simp only [rotateAvatar, plane_zero]
    rw [hα, hβ]
    ring
  have hq1 (i : Fin 4) :
      512 * rotateAvatar p i 1 = β * (512 * p i 0) + α * (512 * p i 1) := by
    simp only [rotateAvatar, plane_one]
    rw [hα, hβ]
    ring
  -- the rotated points 0 and 2 share their height
  have heq : rotateAvatar p 0 1 = rotateAvatar p 2 1 := by
    simp only [rotateAvatar, plane_one]
    apply sub_eq_zero.mp
    rw [← sub_div]
    have : (p 2 1 - p 0 1) * p 0 0 + (p 0 0 - p 2 0) * p 0 1
        - ((p 2 1 - p 0 1) * p 2 0 + (p 0 0 - p 2 0) * p 2 1) = 0 := by ring
    rw [this, zero_div]
  -- point 0
  have h00 : 512 * rotateAvatar p 0 0 = α * (512 * p 0 0) := by
    rw [hq0 0, h01]; ring
  have h01' : 512 * rotateAvatar p 0 1 = β * (512 * p 0 0) := by
    rw [hq1 0, h01]; ring
  have h00a : (432 : ℝ) ≤ 512 * rotateAvatar p 0 0 := by
    rw [h00]
    calc (432 : ℝ) = (432 / 433) * 433 := by ring
      _ ≤ α * (512 * p 0 0) := mul_le_mul hα433 hA0 (by linarith) hα0.le
  have h00b : 512 * rotateAvatar p 0 0 ≤ 498 := by
    rw [h00]
    calc α * (512 * p 0 0) ≤ 1 * (512 * p 0 0) := mul_le_mul_of_nonneg_right hα1 (by linarith)
      _ ≤ 498 := by linarith
  have h01a : (-16 : ℝ) ≤ 512 * rotateAvatar p 0 1 := by
    rw [h01']
    have : 0 ≤ β * (512 * p 0 0) := mul_nonneg hβ0 (by linarith)
    linarith
  have h01b : 512 * rotateAvatar p 0 1 ≤ 16 := by
    rw [h01']
    calc β * (512 * p 0 0) ≤ (24 / 833) * (512 * p 0 0) :=
          mul_le_mul_of_nonneg_right hβ1 (by linarith)
      _ ≤ (24 / 833) * 498 := mul_le_mul_of_nonneg_left hA1 (by norm_num)
      _ ≤ 16 := by norm_num
  -- point 2
  have h20 := hq0 2
  have hC : 512 * p 2 1 = 512 * (p 2 1 - p 0 1) := by rw [h01]; ring
  have hαlen : α * Real.sqrt ((p 0 0 - p 2 0) ^ 2 + (p 2 1 - p 0 1) ^ 2) = p 0 0 - p 2 0 := by
    rw [hα, div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hlen.ne', mul_one]
  have hβlen : β * Real.sqrt ((p 0 0 - p 2 0) ^ 2 + (p 2 1 - p 0 1) ^ 2) = p 2 1 - p 0 1 := by
    rw [hβ, div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hlen.ne', mul_one]
  have hdxle : p 0 0 - p 2 0 ≤ Real.sqrt ((p 0 0 - p 2 0) ^ 2 + (p 2 1 - p 0 1) ^ 2) :=
    (sq_le_sq₀ hdx.le hlen.le).mp (by rw [hsq]; linarith [sq_nonneg (p 2 1 - p 0 1)])
  have hfac : (512 * p 2 0) * (p 0 0 - p 2 0) - 512 * (p 2 1 - p 0 1) * (p 2 1 - p 0 1)
      - (512 * p 2 0) * Real.sqrt ((p 0 0 - p 2 0) ^ 2 + (p 2 1 - p 0 1) ^ 2) =
      (p 0 0 - p 2 0 - Real.sqrt ((p 0 0 - p 2 0) ^ 2 + (p 2 1 - p 0 1) ^ 2)) *
        (512 * p 2 0 + 512 * Real.sqrt ((p 0 0 - p 2 0) ^ 2 + (p 2 1 - p 0 1) ^ 2) +
          512 * (p 0 0 - p 2 0)) := by
    linear_combination 512 * hsq
  have hle : (512 * p 2 0) * (p 0 0 - p 2 0) - 512 * (p 2 1 - p 0 1) * (p 2 1 - p 0 1) ≤
      (512 * p 2 0) * Real.sqrt ((p 0 0 - p 2 0) ^ 2 + (p 2 1 - p 0 1) ^ 2) := by
    rw [← sub_nonpos, hfac]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hdxle)
      (by linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 512) hlen.le])
  have hq20b : 512 * rotateAvatar p 2 0 ≤ -400 := by
    refine le_of_mul_le_mul_left ?_ hlen
    rw [h20]
    have e : Real.sqrt ((p 0 0 - p 2 0) ^ 2 + (p 2 1 - p 0 1) ^ 2) *
        (α * (512 * p 2 0) - β * (512 * p 2 1)) =
        (512 * p 2 0) * (α * Real.sqrt ((p 0 0 - p 2 0) ^ 2 + (p 2 1 - p 0 1) ^ 2)) -
          (512 * p 2 1) * (β * Real.sqrt ((p 0 0 - p 2 0) ^ 2 + (p 2 1 - p 0 1) ^ 2)) := by ring
    rw [e, hαlen, hβlen, hC]
    calc (512 * p 2 0) * (p 0 0 - p 2 0) - 512 * (p 2 1 - p 0 1) * (p 2 1 - p 0 1)
        ≤ (512 * p 2 0) * Real.sqrt ((p 0 0 - p 2 0) ^ 2 + (p 2 1 - p 0 1) ^ 2) := hle
      _ ≤ -400 * Real.sqrt ((p 0 0 - p 2 0) ^ 2 + (p 2 1 - p 0 1) ^ 2) :=
          mul_le_mul_of_nonneg_right h20b hlen.le
      _ = Real.sqrt ((p 0 0 - p 2 0) ^ 2 + (p 2 1 - p 0 1) ^ 2) * (-400) := by ring
  have hq20a : (-498 : ℝ) ≤ 512 * rotateAvatar p 2 0 := by
    have hn : ‖rotateAvatar p 2‖ ^ 2 ≤ ‖rotateAvatar p 0‖ ^ 2 := by
      rw [rotateAvatar_norm_sq hx, rotateAvatar_norm_sq hx]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (hnorm 1)
    rw [plane_norm_sq, plane_norm_sq, heq] at hn
    have hsq' : (rotateAvatar p 2 0) ^ 2 ≤ (rotateAvatar p 0 0) ^ 2 := by linarith
    rw [← sq_abs (rotateAvatar p 2 0), ← sq_abs (rotateAvatar p 0 0)] at hsq'
    have habs : |rotateAvatar p 2 0| ≤ |rotateAvatar p 0 0| :=
      (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp hsq'
    rw [abs_of_nonneg (show 0 ≤ rotateAvatar p 0 0 by linarith [h00a])] at habs
    have h := (abs_le.mp habs).1
    linarith [mul_nonneg (show 0 ≤ rotateAvatar p 0 0 + rotateAvatar p 2 0 by linarith)
      (by norm_num : (0 : ℝ) ≤ 512)]
  -- points 1 and 3
  have hx1 : |512 * p 1 0| ≤ 16 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hy1 : |512 * p 1 1| ≤ 464 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hx3 : |512 * p 3 0| ≤ 16 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hy3 : |512 * p 3 1| ≤ 464 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h10' : |α * (512 * p 1 0) - β * (512 * p 1 1)| ≤ 32 :=
    rot_bound α β _ _ hα0.le hα1 hβ0 hβ1 hx1 hy1
  have h30' : |α * (512 * p 3 0) - β * (512 * p 3 1)| ≤ 32 :=
    rot_bound α β _ _ hα0.le hα1 hβ0 hβ1 hx3 hy3
  have h11' : |β * (512 * p 1 0) + α * (512 * p 1 1) - 512 * p 1 1| ≤ 1 :=
    rot_height_bound α β _ _ hα1 ht1 hβ0 hβ1 hx1 hy1
  have h31' : |β * (512 * p 3 0) + α * (512 * p 3 1) - 512 * p 3 1| ≤ 1 :=
    rot_height_bound α β _ _ hα1 ht1 hβ0 hβ1 hx3 hy3
  rw [← hq0 1] at h10'
  rw [← hq0 3] at h30'
  rw [← hq1 1] at h11'
  rw [← hq1 3] at h31'
  obtain ⟨r10a, r10b⟩ := abs_le.mp h10'
  obtain ⟨r30a, r30b⟩ := abs_le.mp h30'
  obtain ⟨r11a, r11b⟩ := abs_le.mp h11'
  obtain ⟨r31a, r31b⟩ := abs_le.mp h31'
  have h11lo : (-465 : ℝ) ≤ 512 * rotateAvatar p 1 1 := by linarith
  have h11hi : 512 * rotateAvatar p 1 1 ≤ -348 := by linarith
  have h31lo : (348 : ℝ) ≤ 512 * rotateAvatar p 3 1 := by linarith
  have h31hi : 512 * rotateAvatar p 3 1 ≤ 465 := by linarith
  -- norm order and assembly
  have hnorm' : ∀ j : Fin 3, ‖rotateAvatar p j.succ‖ ≤ ‖rotateAvatar p 0‖ := by
    intro j
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [rotateAvatar_norm_sq hx, rotateAvatar_norm_sq hx]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (hnorm j)
  exact ⟨hnorm', h00a, h00b, h01a, h01b, r10a, r10b, h11lo, h11hi, hq20a, hq20b, r30a, r30b,
    h31lo, h31hi, heq⟩

/-- Lemma 6.1: the rotated avatar lies in the closed box `rotatedBox`. -/
theorem rotation_mem {p : Parameters} (hp : p ∈ upsilon) : rotateAvatar p ∈ rotatedBox := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ :=
    rotation_mem_facts hp
  have m00 : 512 * rotateAvatar p 0 0 ∈ Set.Icc (432 : ℝ) 498 := by
    rw [Set.mem_Icc]; exact ⟨h2, h3⟩
  have m01 : 512 * rotateAvatar p 0 1 ∈ Set.Icc (-16 : ℝ) 16 := by
    rw [Set.mem_Icc]; exact ⟨h4, h5⟩
  have m10 : 512 * rotateAvatar p 1 0 ∈ Set.Icc (-32 : ℝ) 32 := by
    rw [Set.mem_Icc]; exact ⟨h6, h7⟩
  have m11 : 512 * rotateAvatar p 1 1 ∈ Set.Icc (-465 : ℝ) (-348) := by
    rw [Set.mem_Icc]; exact ⟨h8, h9⟩
  have m20 : 512 * rotateAvatar p 2 0 ∈ Set.Icc (-498 : ℝ) (-400) := by
    rw [Set.mem_Icc]; exact ⟨h10, h11⟩
  have m21 : 512 * rotateAvatar p 2 1 ∈ Set.Icc (-16 : ℝ) 16 := by
    rw [Set.mem_Icc, ← h16]; exact ⟨h4, h5⟩
  have m30 : 512 * rotateAvatar p 3 0 ∈ Set.Icc (-32 : ℝ) 32 := by
    rw [Set.mem_Icc]; exact ⟨h12, h13⟩
  have m31 : 512 * rotateAvatar p 3 1 ∈ Set.Icc (348 : ℝ) 465 := by
    rw [Set.mem_Icc]; exact ⟨h14, h15⟩
  simp only [rotatedBox, Set.mem_ofPred_eq]
  exact ⟨h1, m00, m01, m10, m11, m20, m21, m30, m31, h16⟩

/-! ### Lemma 6.2: the two displacements -/

/-- Lemma 6.2 (horizontal part): the horizontal step sends `rotatedBox` into `horizontalBox`. -/
theorem horizontal_mem {p : Parameters} (hp : p ∈ rotatedBox) :
    horizontalStep p ∈ horizontalBox := by
  simp only [rotatedBox, horizontalBox, Set.mem_ofPred_eq] at hp ⊢
  obtain ⟨_, h00, h01, _, h11, h20, -, _, h31, hheight⟩ := hp
  obtain ⟨h00a, h00b⟩ := h00
  obtain ⟨h20a, h20b⟩ := h20
  refine ⟨(p 0 0 - p 2 0) / 2, p 0 1, p 1 1, p 3 1, ?_, h01, h11, h31, ?_⟩
  · rw [Set.mem_Icc]
    constructor <;> linarith
  · simp only [horizontalStep, hheight]

/-- Lemma 6.2: the composite of rotation and the two displacements is `Contracts.symmetrize`. -/
theorem composition {p : Parameters} (hp : p ∈ upsilon) :
    verticalStep (horizontalStep (rotateAvatar p)) = symmetrize p := by
  have hx := upsilon_dx_pos hp
  have hlen := rotateAvatar_length_pos hx
  have hsq : (Real.sqrt ((p 0 0 - p 2 0) ^ 2 + (p 2 1 - p 0 1) ^ 2)) ^ 2 =
      (p 0 0 - p 2 0) ^ 2 + (p 2 1 - p 0 1) ^ 2 := Real.sq_sqrt (by positivity)
  -- the half chord of the pair (0, 2) is the rotation length
  have hv2 : ‖p 0 - p 2‖ ^ 2 = (Real.sqrt ((p 0 0 - p 2 0) ^ 2 + (p 2 1 - p 0 1) ^ 2)) ^ 2 := by
    rw [plane_sub_norm_sq, hsq]; ring
  have hv : ‖p 0 - p 2‖ = Real.sqrt ((p 0 0 - p 2 0) ^ 2 + (p 2 1 - p 0 1) ^ 2) :=
    (sq_eq_sq₀ (norm_nonneg _) hlen.le).mp hv2
  have hq : rotateAvatar p 0 0 - rotateAvatar p 2 0 =
      Real.sqrt ((p 0 0 - p 2 0) ^ 2 + (p 2 1 - p 0 1) ^ 2) := by
    simp only [rotateAvatar, plane_zero]
    rw [← sub_div]
    have e : (p 0 0 - p 2 0) * p 0 0 - (p 2 1 - p 0 1) * p 0 1
        - ((p 0 0 - p 2 0) * p 2 0 - (p 2 1 - p 0 1) * p 2 1) =
        (p 0 0 - p 2 0) ^ 2 + (p 2 1 - p 0 1) ^ 2 := by ring
    rw [e]
    field_simp [hlen.ne']
    nlinarith [hsq]
  -- coordinates of the projection of `p 1 - p 3` onto the orthogonal complement of `p 0 - p 2`
  have hvw : ⟪p 0 - p 2, p 1 - p 3⟫_ℝ =
      (p 0 0 - p 2 0) * (p 1 0 - p 3 0) + (p 0 1 - p 2 1) * (p 1 1 - p 3 1) :=
    plane_inner (p 0 - p 2) (p 1 - p 3)
  have hv2' : ‖p 0 - p 2‖ ^ 2 = (p 0 0 - p 2 0) ^ 2 + (p 2 1 - p 0 1) ^ 2 := by
    rw [plane_sub_norm_sq]; ring
  have hc : ⟪p 0 - p 2, p 1 - p 3⟫_ℝ / ‖p 0 - p 2‖ ^ 2 =
      ((p 0 0 - p 2 0) * (p 1 0 - p 3 0) + (p 0 1 - p 2 1) * (p 1 1 - p 3 1)) /
        ((p 0 0 - p 2 0) ^ 2 + (p 2 1 - p 0 1) ^ 2) := by
    rw [hvw, hv2']
  have hperp0 : (p 1 - p 3 - (⟪p 0 - p 2, p 1 - p 3⟫_ℝ / ‖p 0 - p 2‖ ^ 2) • (p 0 - p 2)) 0 =
      (p 1 0 - p 3 0) -
        ((p 0 0 - p 2 0) * (p 1 0 - p 3 0) + (p 0 1 - p 2 1) * (p 1 1 - p 3 1)) /
          ((p 0 0 - p 2 0) ^ 2 + (p 2 1 - p 0 1) ^ 2) * (p 0 0 - p 2 0) := by
    show (p 1 - p 3) 0 - (⟪p 0 - p 2, p 1 - p 3⟫_ℝ / ‖p 0 - p 2‖ ^ 2) * (p 0 - p 2) 0 = _
    rw [hc]
    rfl
  have hperp1 : (p 1 - p 3 - (⟪p 0 - p 2, p 1 - p 3⟫_ℝ / ‖p 0 - p 2‖ ^ 2) • (p 0 - p 2)) 1 =
      (p 1 1 - p 3 1) -
        ((p 0 0 - p 2 0) * (p 1 0 - p 3 0) + (p 0 1 - p 2 1) * (p 1 1 - p 3 1)) /
          ((p 0 0 - p 2 0) ^ 2 + (p 2 1 - p 0 1) ^ 2) * (p 0 1 - p 2 1) := by
    show (p 1 - p 3) 1 - (⟪p 0 - p 2, p 1 - p 3⟫_ℝ / ‖p 0 - p 2‖ ^ 2) * (p 0 - p 2) 1 = _
    rw [hc]
    rfl
  have hSQ : (p 0 0 - p 2 0) ^ 2 + (p 2 1 - p 0 1) ^ 2 ≠ 0 := by
    rw [← hsq]; exact pow_ne_zero 2 hlen.ne'
  -- the squared length of the perpendicular component, multiplied by the squared chord
  have key : ((p 0 0 - p 2 0) ^ 2 + (p 2 1 - p 0 1) ^ 2) *
      ‖p 1 - p 3 - (⟪p 0 - p 2, p 1 - p 3⟫_ℝ / ‖p 0 - p 2‖ ^ 2) • (p 0 - p 2)‖ ^ 2 =
      ((p 2 1 - p 0 1) * (p 1 0 - p 3 0) + (p 0 0 - p 2 0) * (p 1 1 - p 3 1)) ^ 2 := by
    rw [plane_norm_sq, hperp0, hperp1]
    exact perp_sq _ _ _ _ _ (by ring) hSQ
  have hdiff : rotateAvatar p 3 1 - rotateAvatar p 1 1 =
      (((p 2 1 - p 0 1) * p 3 0 + (p 0 0 - p 2 0) * p 3 1) -
        ((p 2 1 - p 0 1) * p 1 0 + (p 0 0 - p 2 0) * p 1 1)) /
      Real.sqrt ((p 0 0 - p 2 0) ^ 2 + (p 2 1 - p 0 1) ^ 2) := by
    rw [rotateAvatar_coord1, rotateAvatar_coord1, ← sub_div]
  have hperp2 : ‖p 1 - p 3 - (⟪p 0 - p 2, p 1 - p 3⟫_ℝ / ‖p 0 - p 2‖ ^ 2) • (p 0 - p 2)‖ ^ 2 =
      (rotateAvatar p 3 1 - rotateAvatar p 1 1) ^ 2 := by
    rw [hdiff, div_pow, hsq]
    rw [show (((p 2 1 - p 0 1) * p 3 0 + (p 0 0 - p 2 0) * p 3 1) -
        ((p 2 1 - p 0 1) * p 1 0 + (p 0 0 - p 2 0) * p 1 1)) =
        -((p 2 1 - p 0 1) * (p 1 0 - p 3 0) + (p 0 0 - p 2 0) * (p 1 1 - p 3 1)) from by ring,
      neg_sq, ← key]
    exact (mul_div_cancel_left₀ _ hSQ).symm
  -- the rotated heights of points 1 and 3 are ordered, so the norm is their difference
  obtain ⟨-, -, -, -, -, -, -, -, hq11b, -, -, -, -, hq31a, -, -⟩ := rotation_mem_facts hp
  have hpos : 0 ≤ rotateAvatar p 3 1 - rotateAvatar p 1 1 := by linarith
  have hperp : ‖p 1 - p 3 - (⟪p 0 - p 2, p 1 - p 3⟫_ℝ / ‖p 0 - p 2‖ ^ 2) • (p 0 - p 2)‖ =
      rotateAvatar p 3 1 - rotateAvatar p 1 1 :=
    (sq_eq_sq₀ (norm_nonneg _) hpos).mp hperp2
  rw [verticalStep_horizontalStep, hq]
  show axisParameters (Real.sqrt ((p 0 0 - p 2 0) ^ 2 + (p 2 1 - p 0 1) ^ 2) / 2)
      ((rotateAvatar p 3 1 - rotateAvatar p 1 1) / 2) =
    axisParameters (‖p 0 - p 2‖ / 2)
      (‖p 1 - p 3 - (⟪p 0 - p 2, p 1 - p 3⟫_ℝ / ‖p 0 - p 2‖ ^ 2) • (p 0 - p 2)‖ / 2)
  rw [← hv, ← hperp]

/-- The two radii of the symmetrized configuration lie in the closed wide intervals. -/
theorem parameter_bounds {p : Parameters} (hp : p ∈ upsilon) :
    ∃ x ∈ Set.Icc (416 / 512 : ℝ) (498 / 512), ∃ y ∈ Set.Icc (348 / 512 : ℝ) (465 / 512),
      symmetrize p = axisParameters x y := by
  obtain ⟨-, hq00a, hq00b, -, -, -, -, hq11a, hq11b, hq20a, hq20b, -, -, hq31a, hq31b, -⟩ :=
    rotation_mem_facts hp
  refine ⟨(rotateAvatar p 0 0 - rotateAvatar p 2 0) / 2, ?_, (rotateAvatar p 3 1 - rotateAvatar p 1 1) / 2,
    ?_, ?_⟩
  · rw [Set.mem_Icc]
    constructor <;> linarith
  · rw [Set.mem_Icc]
    constructor <;> linarith
  · rw [← composition hp, verticalStep_horizontalStep]

/-- Axis-symmetric inputs are fixed by `symmetrize`. -/
theorem fixed {p : Parameters} (_hp : p ∈ upsilon) (hs : p ∈ axisSymmetric) : symmetrize p = p := by
  obtain ⟨x, y, hx, hy, rfl⟩ := hs
  have hv2 : ‖plane x 0 - plane (-x) 0‖ ^ 2 = (2 * x) ^ 2 := by
    rw [plane_sub_norm_sq]
    show (x - -x) ^ 2 + (0 - 0) ^ 2 = (2 * x) ^ 2
    ring
  have hv : ‖plane x 0 - plane (-x) 0‖ = 2 * x := (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hv2
  have hw2 : ‖plane 0 (-y) - plane 0 y‖ ^ 2 = (2 * y) ^ 2 := by
    rw [plane_sub_norm_sq]
    show (0 - 0) ^ 2 + (-y - y) ^ 2 = (2 * y) ^ 2
    ring
  have hw : ‖plane 0 (-y) - plane 0 y‖ = 2 * y := (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hw2
  have hin : ⟪plane x 0 - plane (-x) 0, plane 0 (-y) - plane 0 y⟫_ℝ = 0 := by
    rw [plane_inner]
    show (x - -x) * (0 - 0) + (0 - 0) * (-y - y) = 0
    ring
  show axisParameters (‖plane x 0 - plane (-x) 0‖ / 2)
      (‖plane 0 (-y) - plane 0 y -
        (⟪plane x 0 - plane (-x) 0, plane 0 (-y) - plane 0 y⟫_ℝ /
          ‖plane x 0 - plane (-x) 0‖ ^ 2) • (plane x 0 - plane (-x) 0)‖ / 2) = _
  rw [hv, hin]
  simp only [zero_div, zero_smul, sub_zero]
  rw [hw]
  congr 1 <;> ring

/-- Lemma 6.10: the four-variable closed-box parametrization of the two sign cases of B41. -/
theorem vertical_parameterization {p : Parameters} (hp : p ∈ horizontalBox) (hh : 0 ≤ p 0 1)
    (sign : ℝ) (hsign : sign = 1 ∨ sign = -1) (hsgn : 0 ≤ sign * (p 1 1 + p 3 1)) :
    ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ Set.Icc (0 : ℝ) 1, ∃ c ∈ Set.Icc (0 : ℝ) 1,
      ∃ d ∈ Set.Icc (0 : ℝ) 1, p = verticalCoordinates sign a b c d := by
  simp only [horizontalBox, Set.mem_ofPred_eq] at hp
  obtain ⟨x, h, l, u, hx, hh2, hl, hu, rfl⟩ := hp
  change 0 ≤ h at hh
  change 0 ≤ sign * (l + u) at hsgn
  obtain ⟨ha, hb⟩ := hx
  obtain ⟨_, hh3⟩ := hh2
  obtain ⟨hl1, hl2⟩ := hl
  obtain ⟨hu1, hu2⟩ := hu
  obtain ⟨a, hA⟩ : ∃ a, a = (512 * (u - l) / 2 - 348) / 117 := ⟨_, rfl⟩
  obtain ⟨b, hB⟩ : ∃ b, b = (512 * x - 416) / 82 := ⟨_, rfl⟩
  obtain ⟨c, hC⟩ : ∃ c, c = sign * (512 * (l + u) / 2) / 59 := ⟨_, rfl⟩
  obtain ⟨d, hD⟩ : ∃ d, d = 512 * h / 16 := ⟨_, rfl⟩
  have e0 : lerp512 416 498 b = x := by
    rw [hB]; simp only [lerp512]; field_simp; ring
  have e1 : -(lerp512 348 465 a) + lerp512 0 (59 * sign) c = l := by
    rw [hA, hC]; simp only [lerp512]
    rcases hsign with rfl | rfl <;> (field_simp; ring)
  have e2 : lerp512 348 465 a + lerp512 0 (59 * sign) c = u := by
    rw [hA, hC]; simp only [lerp512]
    rcases hsign with rfl | rfl <;> (field_simp; ring)
  have e3 : lerp512 0 16 d = h := by
    rw [hD]; simp only [lerp512]; field_simp; ring
  refine ⟨a, ?_, b, ?_, c, ?_, d, ?_, ?_⟩
  · rw [Set.mem_Icc, hA]
    constructor
    · have : 0 ≤ 512 * (u - l) / 2 - 348 := by linarith
      exact div_nonneg this (by norm_num)
    · rw [div_le_one (by norm_num : (0 : ℝ) < 117)]
      linarith
  · rw [Set.mem_Icc, hB]
    constructor
    · exact div_nonneg (by linarith) (by norm_num)
    · rw [div_le_one (by norm_num : (0 : ℝ) < 82)]
      linarith
  · rw [Set.mem_Icc, hC]
    constructor
    · exact div_nonneg (by nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 256) hsgn]) (by norm_num)
    · rw [div_le_one (by norm_num : (0 : ℝ) < 59)]
      rcases hsign with rfl | rfl <;> linarith
  · rw [Set.mem_Icc, hD]
    constructor
    · positivity
    · rw [div_le_one (by norm_num : (0 : ℝ) < 16)]
      linarith
  · funext i
    fin_cases i
    · show plane x h = plane (lerp512 416 498 b) (lerp512 0 16 d)
      rw [e0, e3]
    · show plane 0 l = plane 0 (-(lerp512 348 465 a) + lerp512 0 (59 * sign) c)
      rw [e1]
    · show plane (-x) h = plane (-(lerp512 416 498 b)) (lerp512 0 16 d)
      rw [e0, e3]
    · show plane 0 u = plane 0 (lerp512 348 465 a + lerp512 0 (59 * sign) c)
      rw [e2]

/-- Every avatar along the three steps has five distinct points. -/
theorem steps_valid {p : Parameters} (hp : p ∈ upsilon) :
    Valid (avatar p) ∧ Valid (avatar (rotateAvatar p)) ∧
      Valid (avatar (horizontalStep (rotateAvatar p))) ∧ Valid (avatar (symmetrize p)) := by
  have hx := upsilon_dx_pos hp
  obtain ⟨-, hq00a, -, -, -, -, -, -, hq11b, -, hq20b, -, -, hq31a, -, -⟩ :=
    rotation_mem_facts hp
  refine ⟨(valid_avatar_iff p).2 (upsilon_injective hp), ?_, ?_, ?_⟩
  · rw [valid_avatar_iff]
    intro i j hij
    have h := rotateAvatar_dist_sq hx i j
    rw [hij, dist_self] at h
    exact upsilon_injective hp
      (dist_eq_zero.mp (sq_eq_zero_iff.mp (show dist (p i) (p j) ^ 2 = 0 by linarith)))
  · rw [valid_avatar_iff]
    have hxpos : 0 < (rotateAvatar p 0 0 - rotateAvatar p 2 0) / 2 :=
      div_pos (by linarith) (by norm_num)
    intro i j heq
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | (have h₀ := congrArg (fun r : Plane => r 0) heq
         have h₁ := congrArg (fun r : Plane => r 1) heq
         norm_num [horizontalStep] at h₀ h₁
         linarith)
  · rw [← composition hp, verticalStep_horizontalStep]
    exact axisParameters_valid (div_pos (by linarith) (by norm_num))
      (div_pos (by linarith) (by norm_num))

/-- The registered statement `G3_1`. -/
theorem proof : FivePointEnergy.TaskStatements.G3.G3_1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun p hp => rotation_mem hp
  · exact fun p hp i j => rotateAvatar_chordSq (upsilon_dx_pos hp) i j
  · exact fun p hp => horizontal_mem hp
  · exact fun p hp => steps_valid hp
  · exact fun p hp => composition hp
  · exact fun p hp => parameter_bounds hp
  · exact fun p hp => fixed hp
  · exact fun p hp => vertical_parameterization hp

end FivePointEnergy.Tasks.G3.Task_G3_1

#print axioms FivePointEnergy.Tasks.G3.Task_G3_1.proof
