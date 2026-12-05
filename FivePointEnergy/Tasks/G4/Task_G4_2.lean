module

public import FivePointEnergy.TaskStatements.G4
public import FivePointEnergy.Tasks.G4.Task_G4_1
public import FivePointEnergy.Tasks.G4.Task_G4_7
public import FivePointEnergy.Shared.ExponentialSignChanges
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.SignVariations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G4-2: the strict diagonal comparison of Critical I (Schwartz v4 §7.1, Theorem 3.8)

Delivery for `FivePointEnergy.Tasks.G4.Task_G4_2.proof`, target path
`FivePointEnergy/Tasks/G4/Task_G4_2.lean`.

For `s ∈ [14, 16]` and `x, y` in the critical interval `I = [55/64, 56/64]`, with `z = diagonalMap x y`,
we show `z ∈ I` and, off the diagonal, `diagonalEnergy s z < axisEnergy s x y`.
By `Task_G4_1.axis_formula` the difference splits into the antipodal part
`a x ^ (s/2) + a y ^ (s/2) - 2 a z ^ (s/2)` and the other-pair part `hDiff s x y`.
The antipodal part is strictly positive off the diagonal (`opp_strict`, strict midpoint convexity of
`t ↦ t ^ (s/2)` on `Ici 0`), and `hDiff s x y ≥ 0` is the exponential-sum argument: if `hDiff s x y < 0`,
then `14 < s < 16` by the G4-7 signs at `14` and `16`, `hDiff 2 x y < 0 < hDiff 14 x y`, and
`hDiff ↑n x y < 0` for some `n > 16` (`hDiff_large_neg`).  After symmetrising `x, y` the five bases
`bases x y` are positive and nondecreasing (`bases_pos`, `bases_mono`), the coefficients
`coeffs = ![2, -4, 2, 4, -4]` are nonzero and change sign three times, and
`sum_eq` identifies the exponential sum with `hDiff`.  The strictly increasing samples
`2 < 14 < s < 16 < n` have strictly alternating signs `− + − + −`, so `exponentialSum_signChanges_le`
gives `4 ≤ 3`, a contradiction.
-/

@[expose] public section

noncomputable section

namespace FivePointEnergy.Tasks.G4.Task_G4_2

open FivePointEnergy (criticalInterval axisEnergy diagonalEnergy)
open FivePointEnergy.TaskStatements.G4 (G4_2 oppositeBase poleBase crossBase otherPairEnergy)
open FivePointEnergy.Contracts (diagonalMap)
open FivePointEnergy.Tasks.G4.Task_G4_1 (diagonalMap_mem_criticalInterval diagonalMap_comm
  diagonalMap_fixed axis_energy poleBase_pos crossBase_pos crossBase_comm)
open FivePointEnergy.Tasks.G4.Task_G4_7
open FivePointEnergy.Tasks.G4.Task_G4_7.Common

/-- The other-pair energy difference between `(x, y)` and its diagonal image. -/
def hDiff (s x y : ℝ) : ℝ :=
  otherPairEnergy s x y - otherPairEnergy s (diagonalMap x y) (diagonalMap x y)

/-- The five exponential-sum bases in nondecreasing order (for `x ≤ y`). -/
def bases (x y : ℝ) : Fin 5 → ℝ :=
  ![Real.sqrt (poleBase x), Real.sqrt (poleBase (diagonalMap x y)), Real.sqrt (poleBase y),
    Real.sqrt (crossBase x y), Real.sqrt (crossBase (diagonalMap x y) (diagonalMap x y))]

/-- The coefficients of the five terms in the order of `bases`. -/
def coeffs : Fin 5 → ℝ := ![2, -4, 2, 4, -4]

/-- The bases are positive on the critical square. -/
theorem bases_pos {x y : ℝ} (hx : x ∈ criticalInterval) (hy : y ∈ criticalInterval) :
    ∀ i, 0 < bases x y i := by
  have hz := diagonalMap_mem_criticalInterval hx hy
  have hx0 := criticalInterval_pos hx
  have hz0 := criticalInterval_pos hz
  intro i
  fin_cases i <;>
    norm_num [bases, poleBase_pos, crossBase_pos hx0, crossBase_pos hz0, Real.sqrt_pos]

/-- For `x ≤ y` the bases are nondecreasing: `poleBase` increases along `x ≤ z ≤ y`, and every
pole base is below `1/2`, every cross base above. -/
theorem bases_mono {x y : ℝ} (hx : x ∈ criticalInterval) (hy : y ∈ criticalInterval) (hxy : x ≤ y) :
    Monotone (bases x y) := by
  have hz := diagonalMap_mem_criticalInterval hx hy
  have hx0 := criticalInterval_pos hx
  have hz0 := criticalInterval_pos hz
  have hb := Task_G4_1.diagonal_between hx hy
  rw [min_eq_left hxy, max_eq_right hxy] at hb
  obtain ⟨hxz, hzy⟩ := Set.mem_Icc.mp hb
  -- The chain of the five bases: `√pb x ≤ √pb z ≤ √pb y < √cb x y ≤ √cb z z`.
  have h1 : Real.sqrt (poleBase x) ≤ Real.sqrt (poleBase (diagonalMap x y)) :=
    Real.sqrt_le_sqrt (poleBase_mono hx0.le hxz)
  have h2 : Real.sqrt (poleBase (diagonalMap x y)) ≤ Real.sqrt (poleBase y) :=
    Real.sqrt_le_sqrt (poleBase_mono hz0.le hzy)
  have h3 : Real.sqrt (poleBase y) < Real.sqrt (crossBase x y) :=
    Real.sqrt_lt_sqrt (poleBase_pos y).le (lt_trans (poleBase_lt_half hy) (crossBase_gt_half hx hy))
  have h4 : Real.sqrt (crossBase x y) ≤
      Real.sqrt (crossBase (diagonalMap x y) (diagonalMap x y)) :=
    Real.sqrt_le_sqrt (crossBase_le hx hy)
  intro i j hij
  -- `fin_cases i <;> fin_cases j` leaves 25 index pairs; `norm_num [Fin.le_def] at hij` closes the
  -- ones with `j < i` and leaves the 15 pairs `i ≤ j`, each a transitive combination of `h1`–`h4`.
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.le_def] at hij <;> norm_num [bases] <;> linarith [h1, h2, h3, h4]

theorem coeffs_ne_zero (i : Fin 5) : coeffs i ≠ 0 := by
  fin_cases i <;> norm_num [coeffs]

/-- The ordered coefficient list `2, −4, 2, 4, −4` changes sign three times. -/
theorem coeffs_signVariations : (List.ofFn coeffs).signVariations = 3 := by
  have h : List.ofFn coeffs = [2, -4, 2, 4, -4] := rfl
  rw [h]
  norm_num [List.signVariations]
  -- `destutter` over the sign list `[1, -1, 1, 1, -1]` is a decidable computation on `SignType`.
  decide

/-- Every cross base is nonnegative (also when `x = y = 0`, where the defining quotient is `0`). -/
theorem bases_crossBase_nonneg (x y : ℝ) : 0 ≤ crossBase x y := by
  unfold crossBase
  exact div_nonneg (by positivity) (by positivity)

/-- A square-root base to the power `t` is the base of `otherPairEnergy` to the power `t / 2`.
`Real.rpow_mul` only needs `0 ≤ u`, so the zero base (`x = y = 0`) needs no case distinction. -/
theorem bases_sqrt_rpow (u : ℝ) (hu : 0 ≤ u) (t : ℝ) : (Real.sqrt u) ^ t = u ^ (t / 2) := by
  have h : (1 : ℝ) / 2 * t = t / 2 := by ring
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu, h]

/-- The exponential sum over `bases` / `coeffs` is the other-pair difference. -/
theorem sum_eq (x y : ℝ) (t : ℝ) : ∑ j, coeffs j * (bases x y j) ^ t = hDiff t x y := by
  have hx := poleBase_pos x
  have hy := poleBase_pos y
  have hz := poleBase_pos (diagonalMap x y)
  have hc := bases_crossBase_nonneg x y
  have hcc := bases_crossBase_nonneg (diagonalMap x y) (diagonalMap x y)
  simp only [Fin.sum_univ_five, coeffs, bases, hDiff, otherPairEnergy, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons, bases_sqrt_rpow _ hx.le, bases_sqrt_rpow _ hy.le,
    bases_sqrt_rpow _ hz.le, bases_sqrt_rpow _ hc, bases_sqrt_rpow _ hcc]
  ring

/-- The opposite base is strictly decreasing on `(0, 1)`:
`oppositeBase u − oppositeBase t = (t² − u²)(1 − t²u²) / (16 t² u²) < 0` for `0 < t < u < 1`. -/
theorem oppositeBase_anti_strict {t u : ℝ} (ht : 0 < t) (htu : t < u) (hu : u < 1) :
    oppositeBase u < oppositeBase t := by
  have hu0 : 0 < u := lt_trans ht htu
  have hid : oppositeBase u - oppositeBase t
      = (t ^ 2 - u ^ 2) * (1 - t ^ 2 * u ^ 2) / (16 * t ^ 2 * u ^ 2) := by
    unfold oppositeBase
    field_simp [ne_of_gt ht, ne_of_gt hu0]
    ring
  have ht1 : t < 1 := lt_trans htu hu
  have h1 : t ^ 2 - u ^ 2 < 0 := by
    have := pow_lt_pow_left₀ htu ht.le (by norm_num : (2 : ℕ) ≠ 0)
    linarith
  have htu1 : t * u < 1 := by
    have := mul_le_mul_of_nonneg_left ht1.le hu0.le
    nlinarith
  have h2 : 0 < 1 - t ^ 2 * u ^ 2 := by
    have h3 : (t * u) ^ 2 < (1 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ htu1 (mul_nonneg ht.le hu0.le) (by norm_num : (2 : ℕ) ≠ 0)
    rw [mul_pow] at h3
    nlinarith
  have key : oppositeBase u - oppositeBase t < 0 := by
    rw [hid, div_lt_iff₀ (by positivity : 0 < 16 * t ^ 2 * u ^ 2)]
    have := mul_neg_of_neg_of_pos h1 h2
    nlinarith
  linarith

/-- Strict midpoint inequality for `t ↦ t ^ p` with `p > 1` on the positive reals
(strict convexity of the power function at the equal-weight midpoint). -/
theorem rpow_midpoint_lt {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hp : 1 < p) :
    2 * ((a + b) / 2) ^ p < a ^ p + b ^ p := by
  have h : (((1 : ℝ) / 2) • a + ((1 : ℝ) / 2) • b) ^ p
      < ((1 : ℝ) / 2) • a ^ p + ((1 : ℝ) / 2) • b ^ p :=
    (strictConvexOn_rpow hp).2 ha.le hb.le hab (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  have hm : (1 : ℝ) / 2 * a + 1 / 2 * b = (a + b) / 2 := by ring
  have h2 : 2 * ((1 : ℝ) / 2 * a + 1 / 2 * b) ^ p < a ^ p + b ^ p := by linarith
  rw [hm] at h2
  exact h2

/-- Strict midpoint convexity of the opposite terms for `s ≥ 14`. -/
theorem opp_strict {s x y : ℝ} (hs : 14 ≤ s) (hx : x ∈ criticalInterval) (hy : y ∈ criticalInterval)
    (hxy : x ≠ y) :
    2 * oppositeBase (diagonalMap x y) ^ (s / 2) < oppositeBase x ^ (s / 2) + oppositeBase y ^ (s / 2) := by
  have hx0 : 0 < x := criticalInterval_pos hx
  have hy0 : 0 < y := criticalInterval_pos hy
  have hp1 : 1 < s / 2 := by linarith
  have hA : 0 < oppositeBase x := Task_G4_1.oppositeBase_pos hx0
  have hB : 0 < oppositeBase y := Task_G4_1.oppositeBase_pos hy0
  -- Off the diagonal the two opposite bases differ (strict antitonicity on `I ⊂ (0, 1)`).
  have hne : oppositeBase x ≠ oppositeBase y := by
    intro heq
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact (oppositeBase_anti_strict hx0 hlt (criticalInterval_lt_one hy)).ne' heq
    · exact (oppositeBase_anti_strict hy0 hgt (criticalInterval_lt_one hx)).ne heq
  -- Strict convexity of `t ↦ t ^ (s / 2)` at the equal-weight midpoint.
  have hconv := rpow_midpoint_lt hA hB hne hp1
  -- Monotonicity of the power function and `2 * opp z ≤ opp x + opp y`.
  have hmid : oppositeBase (diagonalMap x y) ≤ (oppositeBase x + oppositeBase y) / 2 := by
    have := two_oppositeBase_le hx hy
    linarith
  have hz0 : 0 < oppositeBase (diagonalMap x y) :=
    Task_G4_1.oppositeBase_pos (criticalInterval_pos (diagonalMap_mem_criticalInterval hx hy))
  have hp0 : 0 ≤ s / 2 := (lt_trans zero_lt_one hp1).le
  have hmono : oppositeBase (diagonalMap x y) ^ (s / 2)
      ≤ ((oppositeBase x + oppositeBase y) / 2) ^ (s / 2) :=
    Real.rpow_le_rpow hz0.le hmid hp0
  linarith

/-- For a base `ρ ∈ (0, 1)` the powers `ρ ^ n` are eventually below `1 / 8`. -/
theorem pow_eventually_lt_eighth {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    ∃ N : ℕ, ∀ n ≥ N, ρ ^ n < 1 / 8 := by
  have ht : Filter.Tendsto (fun n : ℕ ↦ ρ ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1
  have hev := ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  rw [Filter.eventually_atTop] at hev
  exact hev

/-- For a positive base and a natural exponent, `b ^ (n / 2) = (√b) ^ n`. -/
theorem rpow_div_two_natCast_eq_sqrt_pow {b : ℝ} (hb : 0 < b) (n : ℕ) :
    b ^ ((n : ℝ) / 2) = Real.sqrt b ^ n := by
  rw [show ((n : ℝ) / 2) = (1 / 2 : ℝ) * (n : ℝ) by ring, Real.rpow_mul hb.le,
    ← Real.sqrt_eq_rpow, Real.rpow_natCast]

/-- For `0 < b < c` the powers `b ^ (n / 2)` are eventually below `(1 / 8) * c ^ (n / 2)`. -/
theorem rpow_div_two_eventually_lt {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (hbc : b < c) :
    ∃ N : ℕ, ∀ n ≥ N, b ^ ((n : ℝ) / 2) < (1 / 8) * c ^ ((n : ℝ) / 2) := by
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hr : Real.sqrt b / Real.sqrt c < 1 := (div_lt_one hsc).2 (Real.sqrt_lt_sqrt hb.le hbc)
  obtain ⟨N, hN⟩ := pow_eventually_lt_eighth (div_pos hsb hsc) hr
  refine ⟨N, fun n hn => ?_⟩
  rw [rpow_div_two_natCast_eq_sqrt_pow hb, rpow_div_two_natCast_eq_sqrt_pow hc,
    ← div_lt_iff₀ (pow_pos hsc n), ← div_pow]
  exact hN n hn

/-- Off the diagonal the other-pair difference is negative at some integer exponent above `16`. -/
theorem hDiff_large_neg {x y : ℝ} (hx : x ∈ criticalInterval) (hy : y ∈ criticalInterval)
    (hxy : x ≠ y) : ∃ n : ℕ, 16 < (n : ℝ) ∧ hDiff (n : ℝ) x y < 0 := by
  have hz : diagonalMap x y ∈ criticalInterval := diagonalMap_mem_criticalInterval hx hy
  have hzpos : 0 < diagonalMap x y := criticalInterval_pos hz
  have hcx : 0 < crossBase x y := crossBase_pos (criticalInterval_pos hx)
  have hc : 0 < crossBase (diagonalMap x y) (diagonalMap x y) := crossBase_pos hzpos
  have hclt : 1 / 2 < crossBase (diagonalMap x y) (diagonalMap x y) := crossBase_gt_half hz hz
  have hpx : 0 < poleBase x := poleBase_pos x
  have hpy : 0 < poleBase y := poleBase_pos y
  have hpz : 0 < poleBase (diagonalMap x y) := poleBase_pos _
  obtain ⟨N₁, hN₁⟩ := rpow_div_two_eventually_lt hpx hc (lt_trans (poleBase_lt_half hx) hclt)
  obtain ⟨N₂, hN₂⟩ := rpow_div_two_eventually_lt hpy hc (lt_trans (poleBase_lt_half hy) hclt)
  obtain ⟨N₃, hN₃⟩ := rpow_div_two_eventually_lt hcx hc (crossBase_lt_of_ne hx hy hxy)
  refine ⟨17 + N₁ + N₂ + N₃, ?_, ?_⟩
  · have h17 : (16 : ℕ) < 17 + N₁ + N₂ + N₃ := by omega
    exact_mod_cast h17
  · have hn₁ : N₁ ≤ 17 + N₁ + N₂ + N₃ := by omega
    have hn₂ : N₂ ≤ 17 + N₁ + N₂ + N₃ := by omega
    have hn₃ : N₃ ≤ 17 + N₁ + N₂ + N₃ := by omega
    have h₁ := hN₁ _ hn₁
    have h₂ := hN₂ _ hn₂
    have h₃ := hN₃ _ hn₃
    have hcpos : 0 < crossBase (diagonalMap x y) (diagonalMap x y) ^
        (((17 + N₁ + N₂ + N₃ : ℕ) : ℝ) / 2) := Real.rpow_pos_of_pos hc _
    have hpz0 : 0 ≤ poleBase (diagonalMap x y) ^
        (((17 + N₁ + N₂ + N₃ : ℕ) : ℝ) / 2) := (Real.rpow_pos_of_pos hpz _).le
    simp only [hDiff, otherPairEnergy]
    linarith

/-- The other-pair energy is symmetric in its two parameters. -/
theorem otherPairEnergy_comm (s x y : ℝ) : otherPairEnergy s x y = otherPairEnergy s y x := by
  unfold otherPairEnergy
  rw [crossBase_comm]
  ring

/-- The other-pair difference is symmetric in `x, y`. -/
theorem hDiff_symm (s x y : ℝ) : hDiff s x y = hDiff s y x := by
  unfold hDiff
  rw [diagonalMap_comm x y, otherPairEnergy_comm s x y]

/-- The other-pair difference is nonnegative for `s ∈ [14, 16]` off the diagonal. -/
theorem hDiff_nonneg {s x y : ℝ} (hx : x ∈ criticalInterval) (hy : y ∈ criticalInterval)
    (hxy : x ≠ y) (hs14 : 14 ≤ s) (hs16 : s ≤ 16) : 0 ≤ hDiff s x y := by
  by_contra hs
  -- The G4-7 signs at `14` and `16` force `14 < s < 16`.
  have hs14' : 14 < s := by
    refine lt_of_le_of_ne hs14 (fun h => ?_)
    subst h
    have h14 := H14.strict hx hy hxy
    unfold hDiff at hs
    linarith
  have hs16' : s < 16 := by
    refine lt_of_le_of_ne hs16 (fun h => ?_)
    subst h
    have h16 := H16.strict hx hy hxy
    unfold hDiff at hs
    linarith
  obtain ⟨n, hn16, hn⟩ := hDiff_large_neg hx hy hxy
  have hs' : hDiff s x y < 0 := lt_of_not_ge hs
  -- The contradiction, under the ordering `x ≤ y` needed for `bases_mono`.
  have key : ∀ x y : ℝ, x ∈ criticalInterval → y ∈ criticalInterval → x ≠ y → x ≤ y →
      hDiff s x y < 0 → hDiff (n : ℝ) x y < 0 → False := by
    intro x y hx hy hxy hle hs hn
    -- The sample `2 < 14 < s < 16 < n` is strictly increasing.
    have hsamp : StrictMono ((![2, 14, s, 16, (n : ℝ)]) : Fin 5 → ℝ) := by
      have sample_key : ∀ r : ℝ, 16 < r → StrictMono ((![2, 14, s, 16, r]) : Fin 5 → ℝ) := by
        intro r hr i j hij
        fin_cases i <;> fin_cases j
        all_goals norm_num at hij
        all_goals norm_num
        all_goals linarith
      exact sample_key _ hn16
    -- Signs `− + − + −` along the sample `2 < 14 < s < 16 < n`.
    have halt : ∀ i : Fin 4,
        (∑ j, coeffs j * (bases x y j) ^ ((![2, 14, s, 16, (n : ℝ)]) : Fin 5 → ℝ) i.castSucc) *
        (∑ j, coeffs j * (bases x y j) ^ ((![2, 14, s, 16, (n : ℝ)]) : Fin 5 → ℝ) i.succ) < 0 := by
      intro i
      simp only [sum_eq]
      have h2 : hDiff 2 x y < 0 := by
        unfold hDiff
        linarith [H2_strict hx hy hxy]
      have h14 : 0 < hDiff 14 x y := by
        unfold hDiff
        linarith [H14.strict hx hy hxy]
      have h16 : 0 < hDiff 16 x y := by
        unfold hDiff
        linarith [H16.strict hx hy hxy]
      fin_cases i <;> norm_num
      · exact mul_neg_of_neg_of_pos h2 h14
      · exact mul_neg_of_pos_of_neg h14 hs
      · exact mul_neg_of_neg_of_pos hs h16
      · exact mul_neg_of_pos_of_neg h16 hn
    have hle' := exponentialSum_signChanges_le (bases x y) coeffs (bases_pos hx hy)
      (bases_mono hx hy hle) coeffs_ne_zero ((![2, 14, s, 16, (n : ℝ)]) : Fin 5 → ℝ) hsamp halt
    rw [coeffs_signVariations] at hle'
    norm_num at hle'
  -- `hDiff` is symmetric, so we may assume `x ≤ y`.
  rcases le_total x y with h | h
  · exact key x y hx hy hxy h hs' hn
  · rw [hDiff_symm] at hs' hn
    exact key y x hy hx (Ne.symm hxy) h hs' hn

theorem proof : G4_2 := by
  intro s hs x hx y hy
  obtain ⟨hs14, hs16⟩ := Set.mem_Icc.mp hs
  refine ⟨diagonalMap_mem_criticalInterval hx hy, ?_⟩
  intro hxy
  have hz := diagonalMap_mem_criticalInterval hx hy
  have hxpos : 0 < x := criticalInterval_pos hx
  have hypos : 0 < y := criticalInterval_pos hy
  have hzpos : 0 < diagonalMap x y := criticalInterval_pos hz
  have hspos : 0 < s := lt_of_lt_of_le (by norm_num) hs14
  -- `diagonalEnergy s z = axisEnergy s z z` is definitional; rewrite both sides by `axis_formula`.
  have hd : diagonalEnergy s (diagonalMap x y) = axisEnergy s (diagonalMap x y) (diagonalMap x y) := rfl
  rw [hd, axis_energy s x y hspos hxpos hypos,
    axis_energy s (diagonalMap x y) (diagonalMap x y) hspos hzpos hzpos]
  have hopp := opp_strict hs14 hx hy hxy
  have hnn := hDiff_nonneg hx hy hxy hs14 hs16
  unfold hDiff at hnn
  linarith

end FivePointEnergy.Tasks.G4.Task_G4_2

-- Local axiom audit (the project's `verify_task.py` repeats this on the delivered module).
#print axioms FivePointEnergy.Tasks.G4.Task_G4_2.proof
