module

public import FivePointEnergy.TaskStatements.G5
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # G5-4: hull diameters and inner products between blocks (Schwartz v4, §8.1, Lemma 9.9)

Delivery for `FivePointEnergy.Tasks.G5.Task_G5_4.proof`, target path
`FivePointEnergy/Tasks/G5/Task_G5_4.lean`.

`TaskStatements.G5.G5_4` has three fields.

* `diameterSq_le`: a convex combination of corners minus a point stays within the largest
  distance from the corners to that point. Applied twice, two convex combinations of the
  corners of one component are within the largest corner chord.
* `diameterSq_attained`: the finite maximum `maxOver` is attained at a pair of corners.
* `dot_le`: for finite components, bilinearity bounds the inner product of the two segment
  points by the largest corner inner product plus `δᵢ + δⱼ + δᵢδⱼ`, using that convex
  combinations of unit vectors have norm at most one. When one component is the north pole,
  the inner product with the pole is the height `1 - 2 / (1 + ‖q‖²)`, which is largest at the
  corner maximizing each squared coordinate, so the extra term is zero.

None of the fields uses admissibility. `two_add_two_mul_dotBound_nonneg` records the
nonnegativity of the base `T = 2 + 2 dotBound` in `Block.directedError`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace BigOperators

namespace FivePointEnergy.Tasks.G5.Task_G5_4

open FivePointEnergy.Contracts FivePointEnergy.TaskStatements.G5

/-! ### Finite maxima and convex averages -/

theorem le_maxOver {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (a : ι) :
    f a ≤ maxOver f :=
  Finset.le_sup' f (Finset.mem_univ a)

theorem exists_maxOver_eq {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    ∃ a, maxOver f = f a := by
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  exact ⟨a, ha⟩

/-- A convex average of values bounded by `M` is at most `M`. -/
theorem convex_sum_le {w : Corner → ℝ} (hw : ConvexWeights w) {f : Corner → ℝ} {M : ℝ}
    (hf : ∀ a, f a ≤ M) : ∑ a, w a * f a ≤ M := by
  calc ∑ a, w a * f a ≤ ∑ a, w a * M :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hf a) (hw.1 a)
    _ = M := by rw [← Finset.sum_mul, hw.2, one_mul]

/-- A convex combination stays within the largest distance from its points to `y`. -/
theorem norm_convex_sub_le {w : Corner → ℝ} (hw : ConvexWeights w) {f : Corner → E3} {y : E3}
    {D : ℝ} (hf : ∀ a, ‖f a - y‖ ≤ D) : ‖∑ a, w a • f a - y‖ ≤ D := by
  have hrw : ∑ a, w a • f a - y = ∑ a, w a • (f a - y) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw.2, one_smul]
  rw [hrw]
  calc ‖∑ a, w a • (f a - y)‖ ≤ ∑ a, ‖w a • (f a - y)‖ := norm_sum_le _ _
    _ = ∑ a, w a * ‖f a - y‖ :=
        Finset.sum_congr rfl fun a _ => by rw [norm_smul, Real.norm_of_nonneg (hw.1 a)]
    _ ≤ D := convex_sum_le hw hf

/-! ### Convex combinations of corners -/

theorem sphereCorner_last (B : Block) (a : Corner) :
    B.sphereCorner (Fin.last 4) a = northPole := by
  unfold Block.sphereCorner
  exact Fin.lastCases_last

/-- A convex combination of unit vectors has norm at most one. -/
theorem norm_weightedCorner_le (B : Block) (i : Fin 5) {w : Corner → ℝ}
    (hw : ConvexWeights w) : ‖weightedCorner B i w‖ ≤ 1 := by
  calc ‖weightedCorner B i w‖ ≤ ∑ a, ‖w a • (B.sphereCorner i a : E3)‖ := norm_sum_le _ _
    _ = ∑ a, w a := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [norm_smul, Real.norm_of_nonneg (hw.1 a), SphericalGeometry.sphere_norm, mul_one]
    _ = 1 := hw.2

theorem inner_weightedCorner_left (B : Block) (i : Fin 5) (w : Corner → ℝ) (y : E3) :
    ⟪weightedCorner B i w, y⟫_ℝ = ∑ a, w a * ⟪(B.sphereCorner i a : E3), y⟫_ℝ := by
  simp only [weightedCorner, sum_inner, real_inner_smul_left]

theorem inner_weightedCorner_right (B : Block) (j : Fin 5) (w : Corner → ℝ) (x : E3) :
    ⟪x, weightedCorner B j w⟫_ℝ = ∑ b, w b * ⟪x, (B.sphereCorner j b : E3)⟫_ℝ := by
  simp only [weightedCorner, inner_sum, real_inner_smul_right]

/-- A convex average of corner inner products is at most their maximum. -/
theorem inner_weightedCorner_le (B : Block) (i j : Fin 5) {w₁ w₂ : Corner → ℝ}
    (hw₁ : ConvexWeights w₁) (hw₂ : ConvexWeights w₂) :
    ⟪weightedCorner B i w₁, weightedCorner B j w₂⟫_ℝ ≤
      maxOver fun a : Corner × Corner =>
        ⟪(B.sphereCorner i a.1 : E3), (B.sphereCorner j a.2 : E3)⟫_ℝ := by
  rw [inner_weightedCorner_left]
  refine convex_sum_le hw₁ fun a => ?_
  rw [inner_weightedCorner_right]
  exact convex_sum_le hw₂ fun b => le_maxOver (fun p : Corner × Corner =>
    ⟪(B.sphereCorner i p.1 : E3), (B.sphereCorner j p.2 : E3)⟫_ℝ) (a, b)

/-! ### The hull diameter -/

/-- Two convex combinations of the corners of one component differ by at most the largest
corner chord. -/
theorem norm_sub_weightedCorner_sq_le (B : Block) (i : Fin 5) {w₁ w₂ : Corner → ℝ}
    (hw₁ : ConvexWeights w₁) (hw₂ : ConvexWeights w₂) :
    ‖weightedCorner B i w₁ - weightedCorner B i w₂‖ ^ 2 ≤ B.diameterSq i := by
  let c : Corner → E3 := fun a => B.sphereCorner i a
  obtain ⟨⟨a₀, b₀⟩, hD⟩ := exists_maxOver_eq fun p : Corner × Corner => ‖c p.1 - c p.2‖
  have hcorner : ∀ a b, ‖c a - c b‖ ≤ ‖c a₀ - c b₀‖ := by
    intro a b
    have h := le_maxOver (fun p : Corner × Corner => ‖c p.1 - c p.2‖) (a, b)
    rw [hD] at h
    exact h
  have hone : ∀ a, ‖c a - weightedCorner B i w₂‖ ≤ ‖c a₀ - c b₀‖ := by
    intro a
    rw [← norm_neg, neg_sub]
    exact norm_convex_sub_le hw₂ fun b => by rw [← norm_neg, neg_sub]; exact hcorner a b
  have hnorm : ‖weightedCorner B i w₁ - weightedCorner B i w₂‖ ≤ ‖c a₀ - c b₀‖ :=
    norm_convex_sub_le hw₁ hone
  calc ‖weightedCorner B i w₁ - weightedCorner B i w₂‖ ^ 2 ≤ ‖c a₀ - c b₀‖ ^ 2 := by gcongr
    _ = chordSq (B.sphereCorner i a₀) (B.sphereCorner i b₀) := by rw [chordSq, dist_eq_norm]
    _ ≤ B.diameterSq i := le_maxOver (fun p : Corner × Corner =>
          chordSq (B.sphereCorner i p.1) (B.sphereCorner i p.2)) (a₀, b₀)

/-- The largest corner chord of a component is attained. -/
theorem exists_corner_pair_diameterSq (B : Block) (i : Fin 5) : ∃ a b : Corner,
    chordSq (B.sphereCorner i a) (B.sphereCorner i b) = B.diameterSq i := by
  obtain ⟨⟨a, b⟩, h⟩ := exists_maxOver_eq fun p : Corner × Corner =>
    chordSq (B.sphereCorner i p.1) (B.sphereCorner i p.2)
  exact ⟨a, b, h.symm⟩

/-! ### Two finite components -/

private theorem scaled_le {s I P δ : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (hI : I ≤ P)
    (hP₀ : 0 ≤ P) (hP : P ≤ δ) : s * I ≤ δ := by
  nlinarith

/-- Bilinear expansion with the hull errors, valid for every pair of components. -/
theorem inner_segments_le_of_hull (B : Block) (i j : Fin 5) {v z : UnitSphere}
    {w₁ w₂ : Corner → ℝ} (h₁ : HullWeights B i v w₁) (h₂ : HullWeights B j z w₂) {t u : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ⟪weightedCorner B i w₁ + t • ((v : E3) - weightedCorner B i w₁),
      weightedCorner B j w₂ + u • ((z : E3) - weightedCorner B j w₂)⟫_ℝ ≤
      (maxOver fun a : Corner × Corner =>
        ⟪(B.sphereCorner i a.1 : E3), (B.sphereCorner j a.2 : E3)⟫_ℝ) +
        (B.delta i + B.delta j + B.delta i * B.delta j) := by
  obtain ⟨hw₁, hd₁⟩ := h₁
  obtain ⟨hw₂, hd₂⟩ := h₂
  have hX := norm_weightedCorner_le B i hw₁
  have hY := norm_weightedCorner_le B j hw₂
  have hXY := inner_weightedCorner_le B i j hw₁ hw₂
  set X := weightedCorner B i w₁
  set Y := weightedCorner B j w₂
  set e₁ := (v : E3) - X
  set e₂ := (z : E3) - Y
  have hexp : ⟪X + t • e₁, Y + u • e₂⟫_ℝ =
      ⟪X, Y⟫_ℝ + t * ⟪e₁, Y⟫_ℝ + u * ⟪X, e₂⟫_ℝ + t * u * ⟪e₁, e₂⟫_ℝ := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    ring
  have hδ₁ : 0 ≤ B.delta i := (norm_nonneg _).trans hd₁
  have k₁ : t * ⟪e₁, Y⟫_ℝ ≤ B.delta i :=
    scaled_le ht.1 ht.2 (real_inner_le_norm e₁ Y)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (by nlinarith [norm_nonneg e₁, norm_nonneg Y])
  have k₂ : u * ⟪X, e₂⟫_ℝ ≤ B.delta j :=
    scaled_le hu.1 hu.2 (real_inner_le_norm X e₂)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (by nlinarith [norm_nonneg X, norm_nonneg e₂])
  have k₃ : t * u * ⟪e₁, e₂⟫_ℝ ≤ B.delta i * B.delta j :=
    scaled_le (mul_nonneg ht.1 hu.1) (by nlinarith [ht.1, ht.2, hu.1, hu.2])
      (real_inner_le_norm e₁ e₂) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul hd₁ hd₂ (norm_nonneg _) hδ₁)
  rw [hexp]
  linarith

/-! ### Components at the north pole -/

theorem eq_northPole_of_inComponent_last (B : Block) {v : UnitSphere}
    (hv : InComponent B (Fin.last 4) v) : v = northPole := by
  unfold InComponent at hv
  rwa [Fin.lastCases_last] at hv

/-- The north pole component and all of its segment points are the pole itself. -/
theorem pole_segment (B : Block) {v : UnitSphere} {w : Corner → ℝ}
    (hv : InComponent B (Fin.last 4) v) (hw : ConvexWeights w) (t : ℝ) :
    weightedCorner B (Fin.last 4) w + t • ((v : E3) - weightedCorner B (Fin.last 4) w) =
      (northPole : E3) := by
  have hX : weightedCorner B (Fin.last 4) w = (northPole : E3) := by
    calc weightedCorner B (Fin.last 4) w = ∑ a, w a • (northPole : E3) :=
          Finset.sum_congr rfl fun a _ => by rw [sphereCorner_last]
      _ = (northPole : E3) := by rw [← Finset.sum_smul, hw.2, one_smul]
  rw [hX, eq_northPole_of_inComponent_last B hv, sub_self, smul_zero, add_zero]

theorem inner_northPole (y : E3) : ⟪(northPole : E3), y⟫_ℝ = y 2 := by
  simp [northPole, PiLp.inner_apply, Fin.sum_univ_three]

/-- The largest height of a corner of one component. -/
def poleMax (B : Block) (k : Fin 5) : ℝ :=
  maxOver fun b : Corner => ⟪(northPole : E3), (B.sphereCorner k b : E3)⟫_ℝ

theorem le_poleMax (B : Block) (k : Fin 5) (b : Corner) :
    ⟪(northPole : E3), (B.sphereCorner k b : E3)⟫_ℝ ≤ poleMax B k :=
  le_maxOver (fun b : Corner => ⟪(northPole : E3), (B.sphereCorner k b : E3)⟫_ℝ) b

private theorem sq_le_endpoint_sq {lo hi x : ℝ} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    x ^ 2 ≤ (if decide (lo ^ 2 ≤ hi ^ 2) then hi else lo) ^ 2 := by
  have hx : x ^ 2 ≤ max (lo ^ 2) (hi ^ 2) := by
    rcases le_total 0 x with h | h
    · exact le_max_of_le_right (by nlinarith)
    · exact le_max_of_le_left (by nlinarith)
  split_ifs with hc
  · exact hx.trans (max_le (of_decide_eq_true hc) le_rfl)
  · exact hx.trans (max_le le_rfl (le_of_lt (not_le.mp (of_decide_eq_false
      (Bool.not_eq_true _ ▸ hc)))))

private theorem height_le_of_normSq_le {p q : Plane} (h : ‖p‖ ^ 2 ≤ ‖q‖ ^ 2) :
    (inverseStereo p : E3) 2 ≤ (inverseStereo q : E3) 2 := by
  rw [inverseStereo_coord_two, inverseStereo_coord_two]
  gcongr

/-- Every point of a component is no higher than its highest corner. -/
theorem inner_northPole_le_poleMax (B : Block) {k : Fin 5} {y : UnitSphere}
    (hy : InComponent B k y) : ⟪(northPole : E3), (y : E3)⟫_ℝ ≤ poleMax B k := by
  induction k using Fin.lastCases with
  | last =>
    rw [eq_northPole_of_inComponent_last B hy]
    calc ⟪(northPole : E3), (northPole : E3)⟫_ℝ
        = ⟪(northPole : E3), (B.sphereCorner (Fin.last 4) (fun _ => false) : E3)⟫_ℝ := by
          rw [sphereCorner_last]
      _ ≤ poleMax B (Fin.last 4) := le_poleMax B _ _
  | cast k =>
    simp only [InComponent, Fin.lastCases_castSucc] at hy
    obtain ⟨q, hq, rfl⟩ := hy
    let b : Corner := fun d => decide (B.lower k d ^ 2 ≤ B.upper k d ^ 2)
    have hnorm : ‖q‖ ^ 2 ≤ ‖B.corner k b‖ ^ 2 := by
      rw [plane_norm_sq, plane_norm_sq]
      exact add_le_add (sq_le_endpoint_sq (hq 0).1 (hq 0).2)
        (sq_le_endpoint_sq (hq 1).1 (hq 1).2)
    calc ⟪(northPole : E3), (inverseStereo q : E3)⟫_ℝ
        = (inverseStereo q : E3) 2 := inner_northPole _
      _ ≤ (inverseStereo (B.corner k b) : E3) 2 := height_le_of_normSq_le hnorm
      _ = ⟪(northPole : E3), (B.sphereCorner (Fin.castSucc k) b : E3)⟫_ℝ := by
          rw [inner_northPole]
          simp [Block.sphereCorner]
      _ ≤ poleMax B (Fin.castSucc k) := le_poleMax B _ b

/-- Points on a segment from the hull to a point of the component are no higher than the
highest corner. -/
theorem inner_northPole_segment_le (B : Block) {k : Fin 5} {y : UnitSphere}
    {w : Corner → ℝ} (hy : InComponent B k y) (hw : ConvexWeights w) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ⟪(northPole : E3), weightedCorner B k w + s • ((y : E3) - weightedCorner B k w)⟫_ℝ ≤
      poleMax B k := by
  have hX : ⟪(northPole : E3), weightedCorner B k w⟫_ℝ ≤ poleMax B k := by
    rw [inner_weightedCorner_right]
    exact convex_sum_le hw (le_poleMax B k)
  have hy' := inner_northPole_le_poleMax B hy
  rw [inner_add_right, real_inner_smul_right, inner_sub_right]
  nlinarith [hs.1, hs.2]

theorem poleMax_le_left (B : Block) (j : Fin 5) :
    poleMax B j ≤ maxOver fun a : Corner × Corner =>
      ⟪(B.sphereCorner (Fin.last 4) a.1 : E3), (B.sphereCorner j a.2 : E3)⟫_ℝ := by
  obtain ⟨b, hb⟩ := exists_maxOver_eq fun b : Corner =>
    ⟪(northPole : E3), (B.sphereCorner j b : E3)⟫_ℝ
  rw [poleMax, hb]
  calc ⟪(northPole : E3), (B.sphereCorner j b : E3)⟫_ℝ
      = ⟪(B.sphereCorner (Fin.last 4) (fun _ => false) : E3), (B.sphereCorner j b : E3)⟫_ℝ := by
        rw [sphereCorner_last]
    _ ≤ _ := le_maxOver (fun a : Corner × Corner =>
        ⟪(B.sphereCorner (Fin.last 4) a.1 : E3), (B.sphereCorner j a.2 : E3)⟫_ℝ)
        (fun _ => false, b)

theorem poleMax_le_right (B : Block) (i : Fin 5) :
    poleMax B i ≤ maxOver fun a : Corner × Corner =>
      ⟪(B.sphereCorner i a.1 : E3), (B.sphereCorner (Fin.last 4) a.2 : E3)⟫_ℝ := by
  obtain ⟨a, ha⟩ := exists_maxOver_eq fun a : Corner =>
    ⟪(northPole : E3), (B.sphereCorner i a : E3)⟫_ℝ
  rw [poleMax, ha]
  calc ⟪(northPole : E3), (B.sphereCorner i a : E3)⟫_ℝ
      = ⟪(B.sphereCorner i a : E3), (B.sphereCorner (Fin.last 4) (fun _ => false) : E3)⟫_ℝ := by
        rw [sphereCorner_last, real_inner_comm]
    _ ≤ _ := le_maxOver (fun p : Corner × Corner =>
        ⟪(B.sphereCorner i p.1 : E3), (B.sphereCorner (Fin.last 4) p.2 : E3)⟫_ℝ)
        (a, fun _ => false)

/-! ### Lemma 9.9 -/

/-- Inner products of points on the two connecting segments are at most `B.dotBound i j`. -/
theorem inner_segments_le (B : Block) (i j : Fin 5) {v z : UnitSphere} {w₁ w₂ : Corner → ℝ}
    (hv : InComponent B i v) (hz : InComponent B j z)
    (h₁ : HullWeights B i v w₁) (h₂ : HullWeights B j z w₂) {t u : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ⟪weightedCorner B i w₁ + t • ((v : E3) - weightedCorner B i w₁),
      weightedCorner B j w₂ + u • ((z : E3) - weightedCorner B j w₂)⟫_ℝ ≤
      B.dotBound i j := by
  unfold Block.dotBound
  split_ifs with hpole
  · rw [add_zero]
    rcases hpole with rfl | rfl
    · rw [pole_segment B hv h₁.1]
      exact (inner_northPole_segment_le B hz h₂.1 hu).trans (poleMax_le_left B j)
    · rw [pole_segment B hz h₂.1, real_inner_comm]
      exact (inner_northPole_segment_le B hv h₁.1 ht).trans (poleMax_le_right B i)
  · exact inner_segments_le_of_hull B i j h₁ h₂ ht hu

/-! ### The base of the directed error -/

theorem chordSq_nonneg (p q : UnitSphere) : 0 ≤ chordSq p q := sq_nonneg _

theorem chiSq_nonneg {D d : ℝ} (hD : 0 < D) (hd : 0 ≤ d) : 0 ≤ chiSq D d := by
  unfold chiSq
  positivity

theorem delta_nonneg (B : Block) (i : Fin 5) : 0 ≤ B.delta i := by
  unfold Block.delta
  split_ifs
  · exact le_rfl
  · exact chiSq_nonneg (by norm_num) ((chordSq_nonneg _ _).trans
      (le_maxOver (fun p : Corner × Corner =>
        chordSq (B.sphereCorner i p.1) (B.sphereCorner i p.2)) (fun _ => false, fun _ => false)))
  · exact add_nonneg (le_max_of_le_left (chiSq_nonneg one_pos (chordSq_nonneg _ _)))
      (le_max_of_le_left (chiSq_nonneg one_pos (chordSq_nonneg _ _)))

/-- At the north pole the extra term of `dotBound` is zero. -/
theorem dotBound_of_pole (B : Block) {i j : Fin 5} (h : i = Fin.last 4 ∨ j = Fin.last 4) :
    B.dotBound i j = maxOver fun a : Corner × Corner =>
      ⟪(B.sphereCorner i a.1 : E3), (B.sphereCorner j a.2 : E3)⟫_ℝ := by
  rw [Block.dotBound, ite_eq_left h, add_zero]

/-- The base `T = 2 + 2 dotBound` in `Block.directedError` is nonnegative. -/
theorem two_add_two_mul_dotBound_nonneg (B : Block) (i j : Fin 5) :
    0 ≤ 2 + 2 * B.dotBound i j := by
  have hinner : -1 ≤ ⟪(B.sphereCorner i (fun _ => false) : E3),
      (B.sphereCorner j (fun _ => false) : E3)⟫_ℝ := by
    have h := neg_le_of_abs_le (abs_real_inner_le_norm (B.sphereCorner i (fun _ => false) : E3)
      (B.sphereCorner j (fun _ => false) : E3))
    simpa only [SphericalGeometry.sphere_norm, mul_one] using h
  have hmax := le_maxOver (fun a : Corner × Corner =>
    ⟪(B.sphereCorner i a.1 : E3), (B.sphereCorner j a.2 : E3)⟫_ℝ) (fun _ => false, fun _ => false)
  have hextra : 0 ≤ if i = Fin.last 4 ∨ j = Fin.last 4 then (0 : ℝ)
      else B.delta i + B.delta j + B.delta i * B.delta j := by
    split_ifs
    · exact le_rfl
    · have hi := delta_nonneg B i
      have hj := delta_nonneg B j
      exact add_nonneg (add_nonneg hi hj) (mul_nonneg hi hj)
  unfold Block.dotBound
  linarith

/-! ### Assembly -/

/-- G5-4: hull diameters, their attainment, and the inner product bound of Lemma 9.9. -/
theorem proof : G5_4 where
  diameterSq_le B _ i _ _ hw₁ hw₂ := norm_sub_weightedCorner_sq_le B i hw₁ hw₂
  diameterSq_attained B _ i := exists_corner_pair_diameterSq B i
  dot_le B _ i j _ _ _ _ hv hz h₁ h₂ _ _ ht hu := inner_segments_le B i j hv hz h₁ h₂ ht hu

end FivePointEnergy.Tasks.G5.Task_G5_4
