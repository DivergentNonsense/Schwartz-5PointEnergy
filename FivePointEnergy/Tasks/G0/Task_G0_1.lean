module

public import FivePointEnergy.TaskStatements.G0
public import FivePointEnergy.Tasks.G4.Task_G4_10
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G0-1: the four-point bound for every power, its equality case, and `pyramid t ≇ tbp`

Delivery for `FivePointEnergy.Tasks.G0.Task_G0_1.proof`, target path
`FivePointEnergy/Tasks/G0/Task_G0_1.lean`. The three remaining fields of
`FivePointEnergy.TaskStatements.G0.G0_1` are proved; the labelled points may coincide.

## Method (Schwartz v4 §§2.1–2.5, 执行说明 G0-1)

For unit vectors, `G k (chordSq p q) = (2 * (1 + ⟪p, q⟫)) ^ k` (`chord_pow_eq`). The energy of
`G k` is therefore the sum over the six pairs `i < j` of `(2 * u i j) ^ k`, where
`u i j = 1 + ⟪X i, X j⟫` is nonnegative by Cauchy–Schwarz (`energy_G_eq_inner_sum`,
`inner_one_nonneg`; the upper bound `u i j ≤ 2` is not needed). The same sum with `F = id` is
`fourPointInnerEnergy id`, which `fourPointInnerEnergy_id_eq` evaluates to
`4 + ‖∑ X i‖ ^ 2 / 2 ≥ 4` (`fourPointInnerEnergy_eq_inner_sum`, `inner_sum_ge_four`).

The tangent line to `u ↦ (2 * u) ^ k` at `u = 2 / 3` is a support line on `[0, ∞)`:
`(4/3) ^ k + k * (4/3) ^ k * (3/2) * (u - 2/3) ≤ (2 * u) ^ k` (`tangent_le`), a consequence of
Bernoulli's inequality `one_add_mul_le_pow` applied to `2 * u = (4/3) * (1 + (3/2) * (u - 2/3))`.
Summing it over the six pairs gives the bound `6 * (4/3) ^ k` because the slopes add up to a
nonnegative multiple of `∑ u i j - 4` (`sum_pairs_tangent`, `pow_sum_ge`).

For `k ≥ 2` the support line is strict away from `u = 2/3` (`tangent_lt`). Mathlib's
`one_add_mul_le_pow` is not strict; `one_add_mul_lt_pow_of_two_le` derives a strict Bernoulli
inequality from it, applied to the exponent `k - 2`, using
`(1 + x) ^ k ≥ (1 + (k - 2) x) * (1 + x) ^ 2`. Hence
equality in the bound forces every `u i j = 2 / 3`, i.e. `⟪X i, X j⟫ = -1/3` for all `i ≠ j`
(`pow_sum_eq`); the converse is a direct computation.

For the last field, a congruence transports squared chord lengths (`congruent_chordSq`). The
triangular bipyramid has the antipodal pair `tbpChords 0 2 = 4`, while every chord of `pyramid t`
with `0 < t < 1` is strictly shorter than the diameter (`pyramid_chord_lt_four`, from the chord
table `pyramid_chord_table` of G4-10). The bounds are sharp at both ends: at `t = 0` the
north-pole chords equal `4`, at `t = 1` the base diagonals equal `4`. The critical interval
`[55/64, 56/64]`, endpoints included, lies strictly inside `(0, 1)` (`criticalInterval_subset_Ioo`).

## Numerical cross-checks

`6 * (4/3) ^ 2 = 32 / 3 = 4 * (8 / 3)` matches `fourPointInnerEnergy_sq_ge`, and
`6 * (4/3) ^ 3 = 128 / 9` matches `fourPointG3_ge` (`six_pow_two`, `six_pow_two_eq`,
`six_pow_three`). These lemmas are consistency checks only and are not used in `proof`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators InnerProductSpace

namespace FivePointEnergy.Tasks.G0.Task_G0_1

open FivePointEnergy.TaskStatements.G4 (oppositeBase poleBase crossBase)
open FivePointEnergy.Tasks.G4.Task_G4_10 (pyramidChords pyramid_chord_table)

/-! ### The energy of `G k` as a sum over inner products -/

/-- For unit vectors, `4 - ‖x - y‖² = 2 * (1 + ⟪x, y⟫)`, so the potential `G k` is the
`k`-th power of twice the Tumanov variable. -/
theorem chord_pow_eq (k : ℕ) (x y : E3) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (4 - ‖x - y‖ ^ 2) ^ k = (2 * (1 + ⟪x, y⟫_ℝ)) ^ k := by
  rw [norm_sub_sq_real, hx, hy]
  congr 1
  ring

/-- `energy (G k) X` as the sum over the ordered pairs `i < j` of `(2 * u i j) ^ k`. -/
theorem energy_G_eq_inner_sum (k : ℕ) (X : Config 4) :
    energy (G k) X = ∑ i : Fin 4, ∑ j : Fin 4,
      if i < j then (2 * (1 + ⟪(X i : E3), (X j : E3)⟫_ℝ)) ^ k else 0 := by
  simp only [energy, G, chordSq, dist_eq_norm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split
  · exact chord_pow_eq k _ _ (SphericalGeometry.sphere_norm _) (SphericalGeometry.sphere_norm _)
  · rfl

/-- `fourPointInnerEnergy` is the same kind of sum, with the potential applied to `1 + ⟪p i, p j⟫`. -/
theorem fourPointInnerEnergy_eq_inner_sum (F : ℝ → ℝ) (p : Fin 4 → E3) :
    fourPointInnerEnergy F p =
      ∑ i : Fin 4, ∑ j : Fin 4, if i < j then F (1 + ⟪p i, p j⟫_ℝ) else 0 := by
  simp only [fourPointInnerEnergy, Fin.sum_univ_four]
  norm_num
  ring

/-- Cauchy–Schwarz: `u i j = 1 + ⟪X i, X j⟫` is nonnegative (and `u i j = u j i`). -/
theorem inner_one_nonneg (X : Config 4) (i j : Fin 4) :
    0 ≤ 1 + ⟪(X i : E3), (X j : E3)⟫_ℝ := by
  have h := abs_real_inner_le_norm (X i : E3) (X j : E3)
  rw [SphericalGeometry.sphere_norm, SphericalGeometry.sphere_norm, one_mul] at h
  linarith only [(abs_le.mp h).1]

/-- The sum of the six values `u i j`, `i < j`, is at least `4` (the centroid identity). -/
theorem inner_sum_ge_four (X : Config 4) :
    4 ≤ ∑ i : Fin 4, ∑ j : Fin 4, if i < j then (1 + ⟪(X i : E3), (X j : E3)⟫_ℝ) else 0 := by
  have h : fourPointInnerEnergy (fun t => t) (fun i => (X i : E3)) =
      4 + ‖(X 0 : E3) + (X 1 : E3) + (X 2 : E3) + (X 3 : E3)‖ ^ 2 / 2 :=
    fourPointInnerEnergy_id_eq (fun i => (X i : E3))
      (fun i => SphericalGeometry.sphere_norm (X i))
  rw [fourPointInnerEnergy_eq_inner_sum (fun t => t) (fun i => (X i : E3))] at h
  linarith [sq_nonneg ‖(X 0 : E3) + (X 1 : E3) + (X 2 : E3) + (X 3 : E3)‖]

/-! ### The support line of `u ↦ (2 * u) ^ k` at `u = 2 / 3` -/

/-- Strict Bernoulli inequality: for `k ≥ 2`, `1 + k x < (1 + x) ^ k` unless `x = 0`. -/
theorem one_add_mul_lt_pow_of_two_le {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : -1 ≤ x) (hx0 : x ≠ 0) :
    1 + (k : ℝ) * x < (1 + x) ^ k := by
  obtain ⟨m, hm⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  subst hm
  have hcast : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by simp
  rw [hcast]
  have h1 : 0 ≤ (1 + x) ^ 2 := sq_nonneg _
  have h2 : (1 : ℝ) + (m : ℝ) * x ≤ (1 + x) ^ m := one_add_mul_le_pow (by linarith) m
  have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have h5 : 0 < 1 + 2 * (m : ℝ) + (m : ℝ) * x := by
    linarith [mul_nonneg hm0 (show 0 ≤ 1 + x by linarith)]
  have h3 : 0 < x ^ 2 * (1 + 2 * (m : ℝ) + (m : ℝ) * x) :=
    mul_pos (sq_pos_of_ne_zero hx0) h5
  have h6 : (1 + (m : ℝ) * x) * (1 + x) ^ 2 - (1 + ((m : ℝ) + 2) * x) =
      x ^ 2 * (1 + 2 * (m : ℝ) + (m : ℝ) * x) := by ring
  calc
    (1 : ℝ) + ((m : ℝ) + 2) * x < (1 + (m : ℝ) * x) * (1 + x) ^ 2 := by linarith
    _ ≤ (1 + x) ^ m * (1 + x) ^ 2 := mul_le_mul_of_nonneg_right h2 h1
    _ = (1 + x) ^ (m + 2) := by rw [← pow_add]

/-- The tangent line at `u = 2 / 3` is a support line on `[0, ∞)`. -/
theorem tangent_le (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    ((4 : ℝ) / 3) ^ k + (k : ℝ) * ((4 : ℝ) / 3) ^ k * (3 / 2) * (u - 2 / 3) ≤ (2 * u) ^ k := by
  have hx : (-2 : ℝ) ≤ (3 / 2) * (u - 2 / 3) := by linarith
  have hb := one_add_mul_le_pow hx k
  have hpow : 0 < ((4 : ℝ) / 3) ^ k := by positivity
  have hsplit : (2 : ℝ) * u = ((4 : ℝ) / 3) * (1 + (3 / 2) * (u - 2 / 3)) := by ring
  rw [hsplit, mul_pow]
  calc
    ((4 : ℝ) / 3) ^ k + (k : ℝ) * ((4 : ℝ) / 3) ^ k * (3 / 2) * (u - 2 / 3)
        = ((4 : ℝ) / 3) ^ k * (1 + (k : ℝ) * ((3 : ℝ) / 2 * (u - 2 / 3))) := by ring
    _ ≤ ((4 : ℝ) / 3) ^ k * (1 + (3 / 2) * (u - 2 / 3)) ^ k :=
      mul_le_mul_of_nonneg_left hb hpow.le

/-- For `k ≥ 2` the support line is strict away from the point of tangency. -/
theorem tangent_lt {k : ℕ} (hk : 2 ≤ k) {u : ℝ} (hu : 0 ≤ u) (hu2 : u ≠ 2 / 3) :
    ((4 : ℝ) / 3) ^ k + (k : ℝ) * ((4 : ℝ) / 3) ^ k * (3 / 2) * (u - 2 / 3) < (2 * u) ^ k := by
  have hx0 : (3 / 2 : ℝ) * (u - 2 / 3) ≠ 0 := by
    intro h
    apply hu2
    linarith
  have hx : (-1 : ℝ) ≤ (3 / 2) * (u - 2 / 3) := by linarith
  have hb := one_add_mul_lt_pow_of_two_le hk hx hx0
  have hpow : 0 < ((4 : ℝ) / 3) ^ k := by positivity
  have hsplit : (2 : ℝ) * u = ((4 : ℝ) / 3) * (1 + (3 / 2) * (u - 2 / 3)) := by ring
  rw [hsplit, mul_pow]
  calc
    ((4 : ℝ) / 3) ^ k + (k : ℝ) * ((4 : ℝ) / 3) ^ k * (3 / 2) * (u - 2 / 3)
        = ((4 : ℝ) / 3) ^ k * (1 + (k : ℝ) * ((3 : ℝ) / 2 * (u - 2 / 3))) := by ring
    _ < ((4 : ℝ) / 3) ^ k * (1 + (3 / 2) * (u - 2 / 3)) ^ k :=
      mul_lt_mul_of_pos_left hb hpow

/-! ### Sums over the six pairs `i < j` -/

/-- There are six ordered pairs `i < j` in `Fin 4`. -/
theorem sum_pairs_const (A : ℝ) :
    (∑ i : Fin 4, ∑ j : Fin 4, if i < j then A else 0) = 6 * A := by
  simp only [Fin.sum_univ_four]
  norm_num
  ring

/-- The sum of the support lines over the six pairs. -/
theorem sum_pairs_tangent (k : ℕ) (u : Fin 4 → Fin 4 → ℝ) :
    (∑ i : Fin 4, ∑ j : Fin 4, if i < j then
        ((4 : ℝ) / 3) ^ k + (k : ℝ) * ((4 : ℝ) / 3) ^ k * (3 / 2) * (u i j - 2 / 3) else 0) =
      6 * ((4 : ℝ) / 3) ^ k + (k : ℝ) * ((4 : ℝ) / 3) ^ k * (3 / 2) *
        ((∑ i : Fin 4, ∑ j : Fin 4, if i < j then u i j else 0) - 4) := by
  have hpoint (i j : Fin 4) :
      (if i < j then
          ((4 : ℝ) / 3) ^ k + (k : ℝ) * ((4 : ℝ) / 3) ^ k * (3 / 2) * (u i j - 2 / 3) else 0)
        = (if i < j then ((4 : ℝ) / 3) ^ k else 0)
          + (k : ℝ) * ((4 : ℝ) / 3) ^ k * (3 / 2) *
            ((if i < j then u i j else 0) - (if i < j then (2 / 3 : ℝ) else 0)) := by
    split_ifs <;> ring
  simp only [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    sum_pairs_const]
  ring

/-- The slope of the support line, times the excess of the pair sum over `4`, is nonnegative. -/
theorem slope_nonneg (k : ℕ) {u : Fin 4 → Fin 4 → ℝ}
    (hs : 4 ≤ ∑ i : Fin 4, ∑ j : Fin 4, if i < j then u i j else 0) :
    0 ≤ (k : ℝ) * ((4 : ℝ) / 3) ^ k * (3 / 2) *
      ((∑ i : Fin 4, ∑ j : Fin 4, if i < j then u i j else 0) - 4) := by
  have hc : 0 ≤ (k : ℝ) * ((4 : ℝ) / 3) ^ k * (3 / 2) := by positivity
  exact mul_nonneg hc (by linarith)

/-- Pair by pair, the support line is below the graph (off the pairs both sides vanish). -/
theorem tangent_point_le (k : ℕ) {u : Fin 4 → Fin 4 → ℝ} (hnn : ∀ i j, 0 ≤ u i j) (i j : Fin 4) :
    (if i < j then
        ((4 : ℝ) / 3) ^ k + (k : ℝ) * ((4 : ℝ) / 3) ^ k * (3 / 2) * (u i j - 2 / 3) else 0) ≤
      if i < j then (2 * u i j) ^ k else 0 := by
  by_cases h : i < j
  · rw [ite_eq_left h, ite_eq_left h]
    exact tangent_le k (hnn i j)
  · rw [ite_eq_right h, ite_eq_right h]

/-- Summed over the six pairs, the support lines are below the graph. -/
theorem tangent_sum_le (k : ℕ) {u : Fin 4 → Fin 4 → ℝ} (hnn : ∀ i j, 0 ≤ u i j) :
    (∑ i : Fin 4, ∑ j : Fin 4,
        if i < j then
          ((4 : ℝ) / 3) ^ k + (k : ℝ) * ((4 : ℝ) / 3) ^ k * (3 / 2) * (u i j - 2 / 3) else 0) ≤
      ∑ i : Fin 4, ∑ j : Fin 4, if i < j then (2 * u i j) ^ k else 0 :=
  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => tangent_point_le k hnn i j

/-- Jensen's inequality for `u ↦ (2 * u) ^ k` on six numbers with sum at least `4`. -/
theorem pow_sum_ge {k : ℕ} {u : Fin 4 → Fin 4 → ℝ}
    (hnn : ∀ i j, 0 ≤ u i j)
    (hs : 4 ≤ ∑ i : Fin 4, ∑ j : Fin 4, if i < j then u i j else 0) :
    6 * ((4 : ℝ) / 3) ^ k ≤ ∑ i : Fin 4, ∑ j : Fin 4, if i < j then (2 * u i j) ^ k else 0 := by
  calc
    6 * ((4 : ℝ) / 3) ^ k
        ≤ 6 * ((4 : ℝ) / 3) ^ k + (k : ℝ) * ((4 : ℝ) / 3) ^ k * (3 / 2) *
            ((∑ i : Fin 4, ∑ j : Fin 4, if i < j then u i j else 0) - 4) := by
      linarith [slope_nonneg k hs]
    _ = ∑ i : Fin 4, ∑ j : Fin 4,
        if i < j then
          ((4 : ℝ) / 3) ^ k + (k : ℝ) * ((4 : ℝ) / 3) ^ k * (3 / 2) * (u i j - 2 / 3) else 0 :=
      (sum_pairs_tangent k u).symm
    _ ≤ _ := tangent_sum_le k hnn

/-- For `k ≥ 2`, equality in the bound forces every `u i j = 2 / 3`, `i < j`. -/
theorem pow_sum_eq {k : ℕ} (hk : 2 ≤ k) {u : Fin 4 → Fin 4 → ℝ}
    (hnn : ∀ i j, 0 ≤ u i j)
    (hs : 4 ≤ ∑ i : Fin 4, ∑ j : Fin 4, if i < j then u i j else 0)
    (heq : (∑ i : Fin 4, ∑ j : Fin 4, if i < j then (2 * u i j) ^ k else 0) =
      6 * ((4 : ℝ) / 3) ^ k) :
    ∀ i j : Fin 4, i < j → u i j = 2 / 3 := by
  -- the slack of the support line is zero in total, hence pair by pair
  have hle := tangent_sum_le k hnn
  rw [sum_pairs_tangent k u, heq] at hle
  have heq' : (∑ i : Fin 4, ∑ j : Fin 4,
        if i < j then
          ((4 : ℝ) / 3) ^ k + (k : ℝ) * ((4 : ℝ) / 3) ^ k * (3 / 2) * (u i j - 2 / 3) else 0) =
      ∑ i : Fin 4, ∑ j : Fin 4, if i < j then (2 * u i j) ^ k else 0 := by
    rw [sum_pairs_tangent k u, heq]
    linarith [slope_nonneg k hs, hle]
  have hsum := (Finset.sum_eq_sum_iff_of_le
    (fun i' _ => Finset.sum_le_sum fun j' _ => tangent_point_le k hnn i' j')).1 heq'
  intro i j hij
  by_contra h
  have h2 := (Finset.sum_eq_sum_iff_of_le (fun j' _ => tangent_point_le k hnn i j')).1
    (hsum i (Finset.mem_univ _)) j (Finset.mem_univ _)
  rw [ite_eq_left hij, ite_eq_left hij] at h2
  linarith [tangent_lt hk (hnn i j) h]

/-! ### Numerical cross-checks against the square and cubic cases -/

/-- `k = 2`: the bound is `32 / 3`. -/
theorem six_pow_two : (6 : ℝ) * ((4 : ℝ) / 3) ^ 2 = 32 / 3 := by norm_num

/-- `k = 2`: `32 / 3 = 4 * (8 / 3)`, four times the bound of `fourPointInnerEnergy_sq_ge`
(the potential `(2 * t) ^ 2` is four times `t ^ 2`). -/
theorem six_pow_two_eq : (32 / 3 : ℝ) = 4 * ((8 : ℝ) / 3) := by norm_num

/-- `k = 3`: the bound `128 / 9` is the one of `fourPointG3_ge`. -/
theorem six_pow_three : (6 : ℝ) * ((4 : ℝ) / 3) ^ 3 = 128 / 9 := by norm_num

/-! ### The critical pyramid is not congruent to the triangular bipyramid -/

/-- A congruence transports every squared chord length after relabelling. -/
theorem congruent_chordSq {n : ℕ} {X Y : Config n} (h : Congruent X Y) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i j : Fin n, chordSq (X i) (X j) = chordSq (Y (σ i)) (Y (σ j)) := by
  obtain ⟨Q, σ, hQ⟩ := h
  exact ⟨σ, fun i j => by unfold chordSq; rw [← hQ i, ← hQ j, Q.dist_map]⟩

/-- The north-pole chords `4 / (1 + t²)` of `pyramid t` are shorter than the diameter. -/
theorem poleBase_inv_lt_four {t : ℝ} (ht : 0 < t) : (poleBase t)⁻¹ < 4 := by
  unfold poleBase
  rw [inv_div]
  have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
  apply (div_lt_iff₀ hpos).2
  nlinarith [sq_pos_of_pos ht]

/-- The base diagonals `16 t² / (1 + t²)²` of `pyramid t` are shorter than the diameter when
`t ≠ 1`; at `t = 1` the base points are two antipodal pairs. -/
theorem oppositeBase_inv_lt_four {t : ℝ} (ht : 0 < t) (ht1 : t < 1) : (oppositeBase t)⁻¹ < 4 := by
  unfold oppositeBase
  rw [inv_div]
  have hpos : (0 : ℝ) < (1 + t ^ 2) ^ 2 := by positivity
  have ht2 : 0 < 1 - t ^ 2 := by nlinarith [mul_pos ht (sub_pos.mpr ht1)]
  apply (div_lt_iff₀ hpos).2
  nlinarith [sq_pos_of_pos ht2]

/-- The cross pairs `8 t² / (1 + t²)²` of `pyramid t` are shorter than the diameter. -/
theorem crossBase_inv_lt_four (t : ℝ) : (crossBase t t)⁻¹ < 4 := by
  unfold crossBase
  rw [inv_div]
  have hpos : (0 : ℝ) < (1 + t ^ 2) * (1 + t ^ 2) := by positivity
  apply (div_lt_iff₀ hpos).2
  nlinarith [sq_nonneg (t ^ 2)]

/-- Every chord of `pyramid t` with `0 < t < 1` is strictly shorter than the diameter. -/
theorem pyramid_chord_lt_four {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (i j : Fin 5) :
    chordSq (pyramid t i) (pyramid t j) < 4 := by
  rw [pyramid_chord_table t ht]
  fin_cases i <;> fin_cases j <;>
    norm_num [pyramidChords, oppositeBase_inv_lt_four ht ht1, poleBase_inv_lt_four ht,
      crossBase_inv_lt_four t]

/-- The triangular bipyramid has an antipodal pair, the critical pyramid has none. -/
theorem pyramid_not_tbp {t : ℝ} (ht : 0 < t) (ht1 : t < 1) : ¬ Congruent (pyramid t) tbp := by
  intro h
  obtain ⟨σ, hσ⟩ := congruent_chordSq h
  have h1 := hσ (σ.symm 0) (σ.symm 2)
  simp only [Equiv.apply_symm_apply] at h1
  rw [tbp_chord_table] at h1
  norm_num [tbpChords] at h1
  have h2 := pyramid_chord_lt_four ht ht1 (σ.symm 0) (σ.symm 2)
  linarith

/-- The critical interval `[55/64, 56/64]`, endpoints included, lies strictly inside `(0, 1)`. -/
theorem criticalInterval_subset_Ioo : criticalInterval ⊆ Set.Ioo (0 : ℝ) 1 := by
  intro t ht
  have ht' : ((55 : ℝ) / 64) ≤ t ∧ t ≤ (56 : ℝ) / 64 := ht
  obtain ⟨hlo, hhi⟩ := ht'
  exact ⟨lt_of_lt_of_le (by norm_num) hlo, lt_of_le_of_lt hhi (by norm_num)⟩

/-- The delivery. -/
theorem proof : FivePointEnergy.TaskStatements.G0.G0_1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro k X hk
    rw [energy_G_eq_inner_sum k X]
    exact pow_sum_ge (u := fun i j => 1 + ⟪(X i : E3), (X j : E3)⟫_ℝ)
      (fun i j => inner_one_nonneg X i j) (inner_sum_ge_four X)
  · intro k X hk
    rw [energy_G_eq_inner_sum k X]
    constructor
    · intro heq i j hij
      rcases lt_or_gt_of_ne hij with h | h
      · have h4 := pow_sum_eq hk (fun i j => inner_one_nonneg X i j) (inner_sum_ge_four X)
          heq i j h
        linarith
      · have h4 := pow_sum_eq hk (fun i j => inner_one_nonneg X i j) (inner_sum_ge_four X)
          heq j i h
        linarith [real_inner_comm (X i : E3) (X j : E3)]
    · intro h
      have hsum : (∑ i : Fin 4, ∑ j : Fin 4,
            if i < j then (2 * (1 + ⟪(X i : E3), (X j : E3)⟫_ℝ)) ^ k else 0) =
          ∑ i : Fin 4, ∑ j : Fin 4, if i < j then ((4 : ℝ) / 3) ^ k else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        by_cases hij : i < j
        · rw [ite_eq_left hij, ite_eq_left hij, h i j (Fin.ne_of_lt hij)]
          ring
        · rw [ite_eq_right hij, ite_eq_right hij]
      rw [hsum, sum_pairs_const]
  · intro t ht
    exact pyramid_not_tbp ((criticalInterval_subset_Ioo ht).1) ((criticalInterval_subset_Ioo ht).2)

end FivePointEnergy.Tasks.G0.Task_G0_1

-- Local axiom audit (the project's `verify_task.py` repeats this on the delivered module).
#print axioms FivePointEnergy.Tasks.G0.Task_G0_1.proof
