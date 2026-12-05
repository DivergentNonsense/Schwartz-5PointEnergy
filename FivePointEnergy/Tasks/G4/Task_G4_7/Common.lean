module

public import FivePointEnergy.TaskStatements.G4
public import FivePointEnergy.Tasks.G4.Task_G4_1
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G4-7: shared certificates for the Critical I signs (Schwartz v4 §7.1, Lemmas 7.1–7.4)

Common material of `Task_G4_7`, `Task_G4_7/H14` and `Task_G4_7/H16`, following the
mean-and-squared-deviation route of the execution notes (G4-7, 单变量有理证书).

With `m = (x + y) / 2`, `d = (x - y) / 2`, `w = d ^ 2`, `T = 1 / 128 ^ 2`, one has
`diagonalMap x y = m + 2 * w`, `m ∈ I`, `0 ≤ w ≤ T`.  Writing `a`, `b`, `c` for `oppositeBase`,
`poleBase`, `crossBase`:

* `a x + a y ≥ 2 * a m` (an exact remainder identity) and `a` is decreasing on `(0, 1]`, so
  `2 * a z ≤ a x + a y` for `z = diagonalMap x y`;
* `8 * z ^ 2 * (m ^ 2 + w) * (c z z - c x y) = w * P m w` with a polynomial `P` that is positive
  on `I × [0, ∞)` and bounded by `Pplus L U` on `[L, U] × [0, T]`; hence `c x y ≤ c z z ≤ c m m`,
  strictly off the diagonal;
* `2 * (b x + b y - 2 * b z) = w * (1 - 4 * m - 4 * w)`, hence the exponent-2 difference is
  nonpositive and strictly negative off the diagonal;
* for an integer exponent `n ≥ 1`, a cell theorem `Δ H_{2 n} ≥ w * B n L U` on `m ∈ [L, U] ⊆ I`,
  stated with the convexity remainder of `b ^ n` as a hypothesis; the certificate modules
  `H14`/`H16` discharge it for `n = 7, 8` and check `B n L U > 0` on their grids, and
  `cell_cover` turns the grids into a cover of `I`.
-/

@[expose] public section

noncomputable section

namespace FivePointEnergy.Tasks.G4.Task_G4_7.Common

open FivePointEnergy (criticalInterval)
open FivePointEnergy.TaskStatements.G4 (oppositeBase poleBase crossBase otherPairEnergy)
open FivePointEnergy.Contracts (diagonalMap)
open FivePointEnergy.Tasks.G4.Task_G4_1 (diagonalMap_mem_criticalInterval crossBase_self poleBase_pos
  crossBase_pos)

/-! ### Integer exponents -/

/-- The other-pair energy with an integer exponent `n`; `energyN n = otherPairEnergy (2 * n)`. -/
def energyN (n : ℕ) (x y : ℝ) : ℝ :=
  2 * poleBase x ^ n + 2 * poleBase y ^ n + 4 * crossBase x y ^ n

theorem otherPairEnergy_two_mul (n : ℕ) (x y : ℝ) : otherPairEnergy (2 * n) x y = energyN n x y := by
  unfold otherPairEnergy energyN
  have h : (2 : ℝ) * ((n : ℕ) : ℝ) / 2 = ((n : ℕ) : ℝ) := by ring
  rw [h, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]

theorem otherPairEnergy_two (x y : ℝ) : otherPairEnergy 2 x y = energyN 1 x y := by
  have h := otherPairEnergy_two_mul 1 x y
  norm_num at h
  exact h

theorem otherPairEnergy_fourteen (x y : ℝ) : otherPairEnergy 14 x y = energyN 7 x y := by
  have h := otherPairEnergy_two_mul 7 x y
  norm_num at h
  exact h

theorem otherPairEnergy_sixteen (x y : ℝ) : otherPairEnergy 16 x y = energyN 8 x y := by
  have h := otherPairEnergy_two_mul 8 x y
  norm_num at h
  exact h

/-! ### The critical interval, the mean and the deviation -/

theorem criticalInterval_bounds {t : ℝ} (ht : t ∈ criticalInterval) : 55 / 64 ≤ t ∧ t ≤ 56 / 64 :=
  Set.mem_Icc.mp ht

theorem criticalInterval_pos {t : ℝ} (ht : t ∈ criticalInterval) : 0 < t :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 55 / 64) (criticalInterval_bounds ht).1

theorem criticalInterval_lt_one {t : ℝ} (ht : t ∈ criticalInterval) : t < 1 :=
  lt_of_le_of_lt (criticalInterval_bounds ht).2 (by norm_num : (56 : ℝ) / 64 < 1)

theorem sq_lt_one_of_lt_one {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : t ^ 2 < 1 := by
  nlinarith [mul_lt_mul_of_pos_left h1 h0]

theorem mid_mem {x y : ℝ} (hx : x ∈ criticalInterval) (hy : y ∈ criticalInterval) :
    (x + y) / 2 ∈ criticalInterval := by
  obtain ⟨a, b⟩ := criticalInterval_bounds hx
  obtain ⟨c, d⟩ := criticalInterval_bounds hy
  exact Set.mem_Icc.mpr ⟨by linarith, by linarith⟩

/-- `diagonalMap x y = m + 2 w`. -/
theorem diagonalMap_eq (x y : ℝ) :
    diagonalMap x y = (x + y) / 2 + 2 * ((x - y) / 2) ^ 2 := by
  unfold diagonalMap
  ring

theorem sqdev_le {x y : ℝ} (hx : x ∈ criticalInterval) (hy : y ∈ criticalInterval) :
    ((x - y) / 2) ^ 2 ≤ 1 / 128 ^ 2 := by
  obtain ⟨a, b⟩ := criticalInterval_bounds hx
  obtain ⟨c, d⟩ := criticalInterval_bounds hy
  have h3 : |x - y| ≤ 1 / 64 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h4 : |(x - y) / 2| ≤ 1 / 128 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have : (1 / 64 : ℝ) / 2 = 1 / 128 := by ring
    rw [← this]
    linarith
  calc ((x - y) / 2) ^ 2 = |(x - y) / 2| ^ 2 := (sq_abs _).symm
    _ ≤ (1 / 128) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h4 2
    _ = 1 / 128 ^ 2 := by simp

/-! ### The elementary bounds `b < 1 / 2` and `c > 1 / 2` -/

theorem poleBase_lt_half {t : ℝ} (ht : t ∈ criticalInterval) : poleBase t < 1 / 2 := by
  have hsq := sq_lt_one_of_lt_one (criticalInterval_pos ht) (criticalInterval_lt_one ht)
  unfold poleBase
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 4)]
  nlinarith

theorem crossBase_sub_half {x y : ℝ} (hx : 0 < x) :
    crossBase x y - 1 / 2 = (1 - x ^ 2) * (1 - y ^ 2) / (4 * (x ^ 2 + y ^ 2)) := by
  unfold crossBase
  field_simp
  ring

theorem crossBase_gt_half {x y : ℝ} (hx : x ∈ criticalInterval) (hy : y ∈ criticalInterval) :
    1 / 2 < crossBase x y := by
  have hx0 := criticalInterval_pos hx
  have hx2 := sq_lt_one_of_lt_one hx0 (criticalInterval_lt_one hx)
  have hy2 := sq_lt_one_of_lt_one (criticalInterval_pos hy) (criticalInterval_lt_one hy)
  have hnum : 0 < (1 - x ^ 2) * (1 - y ^ 2) := mul_pos (by linarith) (by linarith)
  have hden : 0 < 4 * (x ^ 2 + y ^ 2) := by positivity
  rw [← sub_pos, crossBase_sub_half hx0, lt_div_iff₀ hden]
  simpa using hnum

/-! ### The opposite term -/

theorem oppositeBase_mid_identity (m d : ℝ) (hm : m ≠ 0) (hx : m + d ≠ 0) (hy : m - d ≠ 0) :
    oppositeBase (m + d) + oppositeBase (m - d) - 2 * oppositeBase m
      = d ^ 2 / 8 * (1 + (3 * m ^ 2 - d ^ 2) / ((m + d) ^ 2 * (m - d) ^ 2 * m ^ 2)) := by
  unfold oppositeBase
  field_simp [hm, hx, hy]
  ring

/-- Midpoint convexity of the opposite base, in mean/deviation coordinates. -/
theorem two_oppositeBase_mid_le' {m d : ℝ} (hm : 0 < m) (hx : 0 < m + d) (hy : 0 < m - d) :
    2 * oppositeBase m ≤ oppositeBase (m + d) + oppositeBase (m - d) := by
  rw [← sub_nonneg, oppositeBase_mid_identity m d (ne_of_gt hm) (ne_of_gt hx) (ne_of_gt hy)]
  have h3 : 0 < 1 + (3 * m ^ 2 - d ^ 2) / ((m + d) ^ 2 * (m - d) ^ 2 * m ^ 2) := by
    have h2 : 3 * m ^ 2 - d ^ 2 = 2 * m ^ 2 + (m + d) * (m - d) := by ring
    rw [h2]
    have : 0 ≤ (2 * m ^ 2 + (m + d) * (m - d)) / ((m + d) ^ 2 * (m - d) ^ 2 * m ^ 2) := by
      positivity
    linarith
  exact mul_nonneg (by positivity) h3.le

/-- Midpoint convexity of the opposite base:  x + a y ≥ 2 a ((x+y)/2) for x, y > 0. -/
theorem two_oppositeBase_mid_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    2 * oppositeBase ((x + y) / 2) ≤ oppositeBase x + oppositeBase y := by
  have hm : 0 < (x + y) / 2 := by linarith
  have h := two_oppositeBase_mid_le' hm (by rw [show (x + y) / 2 + (x - y) / 2 = x from by ring]; exact hx)
    (by rw [show (x + y) / 2 - (x - y) / 2 = y from by ring]; exact hy)
  rw [show (x + y) / 2 + (x - y) / 2 = x from by ring,
    show (x + y) / 2 - (x - y) / 2 = y from by ring] at h
  exact h
/-- The opposite base is decreasing on `(0, 1]`. -/
theorem oppositeBase_anti {t u : ℝ} (ht : 0 < t) (htu : t ≤ u) (hu : u ≤ 1) :
    oppositeBase u ≤ oppositeBase t := by
  have hu0 : 0 < u := lt_of_lt_of_le ht htu
  have hid : oppositeBase t - oppositeBase u
      = (t ^ 2 - u ^ 2) * (t ^ 2 * u ^ 2 - 1) / (16 * t ^ 2 * u ^ 2) := by
    unfold oppositeBase
    field_simp [ne_of_gt ht, ne_of_gt hu0]
    ring
  rw [← sub_nonneg, hid]
  have h1 : t ^ 2 - u ^ 2 ≤ 0 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr htu) (show 0 ≤ u + t by linarith)]
  have htu1 : t * u ≤ 1 := by
    have : t * u ≤ t * 1 := mul_le_mul_of_nonneg_left hu ht.le
    linarith
  have h2 : t ^ 2 * u ^ 2 - 1 ≤ 0 := by
    have : (t * u) ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (mul_nonneg ht.le hu0.le) htu1 2
    nlinarith
  have := mul_nonneg (neg_nonneg.mpr h1) (neg_nonneg.mpr h2)
  simpa only [neg_mul_neg] using div_nonneg this (by positivity)

/-- `2 * a z ≤ a x + a y` for `x, y ∈ I`, `z = diagonalMap x y`. -/
theorem two_oppositeBase_le {x y : ℝ} (hx : x ∈ criticalInterval) (hy : y ∈ criticalInterval) :
    2 * oppositeBase (diagonalMap x y) ≤ oppositeBase x + oppositeBase y := by
  have hm := mid_mem hx hy
  have hm0 := criticalInterval_pos hm
  have hzm : (x + y) / 2 ≤ diagonalMap x y := by
    rw [diagonalMap_eq]
    have := sq_nonneg ((x - y) / 2)
    linarith
  have h1 := oppositeBase_anti hm0 hzm
    (criticalInterval_lt_one (diagonalMap_mem_criticalInterval hx hy)).le
  have h2 := two_oppositeBase_mid_le (criticalInterval_pos hx) (criticalInterval_pos hy)
  linarith

/-! ### The cross-chord order -/

/-- The polynomial `P` of the cross-chord identity. -/
def P (m w : ℝ) : ℝ :=
  4 * m ^ 5 + 3 * m ^ 4 - 4 * m + 1 + (20 * m ^ 4 + 16 * m ^ 3 - m ^ 2 - 4) * w
    + (32 * m ^ 3 + 32 * m ^ 2 - 4 * m) * w ^ 2 + (16 * m ^ 2 + 32 * m - 4) * w ^ 3 + 16 * w ^ 4

/-- `P` is positive on `I × [0, ∞)`: its first two coefficients exceed `1` and `16`. -/
theorem P_pos {m w : ℝ} (hm : m ∈ criticalInterval) (hw0 : 0 ≤ w) : 0 < P m w := by
  obtain ⟨hml, hmu⟩ := criticalInterval_bounds hm
  have hp0 : (0 : ℝ) < 55 / 64 := by norm_num
  have p2 : (55 / 64) ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hp0.le hml 2
  have p3 : (55 / 64) ^ 3 ≤ m ^ 3 := pow_le_pow_left₀ hp0.le hml 3
  have p4 : (55 / 64) ^ 4 ≤ m ^ 4 := pow_le_pow_left₀ hp0.le hml 4
  have p5 : (55 / 64) ^ 5 ≤ m ^ 5 := pow_le_pow_left₀ hp0.le hml 5
  have q2 : m ^ 2 ≤ (56 / 64) ^ 2 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ m) hmu 2
  have c0 : (1 : ℝ) < 4 * (55 / 64) ^ 5 + 3 * (55 / 64) ^ 4 - 4 * (56 / 64) + 1 := by norm_num
  have c1 : (16 : ℝ) < 20 * (55 / 64) ^ 4 + 16 * (55 / 64) ^ 3 - (56 / 64) ^ 2 - 4 := by norm_num
  have c2 : (0 : ℝ) < 32 * (55 / 64) ^ 3 + 32 * (55 / 64) ^ 2 - 4 * (56 / 64) := by norm_num
  have c3 : (0 : ℝ) < 16 * (55 / 64) ^ 2 + 32 * (55 / 64) - 4 := by norm_num
  have h0 : 0 < 4 * m ^ 5 + 3 * m ^ 4 - 4 * m + 1 := by linarith
  have h1 : 0 ≤ 20 * m ^ 4 + 16 * m ^ 3 - m ^ 2 - 4 := by nlinarith
  have h2 : 0 ≤ 32 * m ^ 3 + 32 * m ^ 2 - 4 * m := by linarith
  have h3 : 0 ≤ 16 * m ^ 2 + 32 * m - 4 := by linarith
  unfold P
  have t1 : 0 ≤ (20 * m ^ 4 + 16 * m ^ 3 - m ^ 2 - 4) * w := mul_nonneg h1 hw0
  have t2 : 0 ≤ (32 * m ^ 3 + 32 * m ^ 2 - 4 * m) * w ^ 2 := mul_nonneg h2 (sq_nonneg w)
  have t3 : 0 ≤ (16 * m ^ 2 + 32 * m - 4) * w ^ 3 := mul_nonneg h3 (pow_nonneg hw0 3)
  have t4 : 0 ≤ 16 * w ^ 4 := by positivity
  linarith

/-- The cross-chord identity in mean/deviation coordinates, with `z = m + 2 d ^ 2`. -/
theorem crossBase_diff_identity (m d : ℝ) (hx : m + d ≠ 0) (hz : m + 2 * d ^ 2 ≠ 0) :
    8 * (m + 2 * d ^ 2) ^ 2 * (m ^ 2 + d ^ 2)
        * (crossBase (m + 2 * d ^ 2) (m + 2 * d ^ 2) - crossBase (m + d) (m - d))
      = d ^ 2 * P m (d ^ 2) := by
  have hsum : (m + d) ^ 2 + (m - d) ^ 2 ≠ 0 := by
    have : (m + d) ^ 2 + (m - d) ^ 2 = 2 * (m ^ 2 + d ^ 2) := by ring
    intro h
    apply hx
    nlinarith [sq_nonneg (m + d), sq_nonneg (m - d)]
  unfold crossBase P
  field_simp [hx, hz]
  ring
/-- The denominator of the cross-chord quotient is positive on I × I. -/
theorem crossDenom_pos {x y : ℝ} (hx : x ∈ criticalInterval) (hy : y ∈ criticalInterval) :
    0 < 8 * diagonalMap x y ^ 2 * (((x + y) / 2) ^ 2 + ((x - y) / 2) ^ 2) := by
  have hz := sq_pos_of_pos (criticalInterval_pos (diagonalMap_mem_criticalInterval hx hy))
  have hm2 : (0 : ℝ) < ((x + y) / 2) ^ 2 := sq_pos_of_pos (criticalInterval_pos (mid_mem hx hy))
  have hsum : (0 : ℝ) < ((x + y) / 2) ^ 2 + ((x - y) / 2) ^ 2 := by
    linarith [sq_nonneg ((x - y) / 2)]
  exact mul_pos (mul_pos (by norm_num) hz) hsum

/-- The cross-chord difference as an exact quotient. -/
theorem crossBase_diff_eq {x y : ℝ} (hx : x ∈ criticalInterval) (hy : y ∈ criticalInterval) :
    crossBase (diagonalMap x y) (diagonalMap x y) - crossBase x y
      = ((x - y) / 2) ^ 2 * P ((x + y) / 2) (((x - y) / 2) ^ 2)
          / (8 * diagonalMap x y ^ 2 * (((x + y) / 2) ^ 2 + ((x - y) / 2) ^ 2)) := by
  have hx0 := criticalInterval_pos hx
  have hy0 := criticalInterval_pos hy
  have hz0 := criticalInterval_pos (diagonalMap_mem_criticalInterval hx hy)
  have hx' : (x + y) / 2 + (x - y) / 2 = x := by ring
  have hy' : (x + y) / 2 - (x - y) / 2 = y := by ring
  have h := crossBase_diff_identity ((x + y) / 2) ((x - y) / 2)
    (by rw [hx']; exact ne_of_gt hx0) (by rw [← diagonalMap_eq]; exact ne_of_gt hz0)
  rw [hx', hy', ← diagonalMap_eq] at h
  have hden := crossDenom_pos hx hy
  rw [eq_div_iff (ne_of_gt hden)]
  linarith [h]
theorem crossBase_le {x y : ℝ} (hx : x ∈ criticalInterval) (hy : y ∈ criticalInterval) :
    crossBase x y ≤ crossBase (diagonalMap x y) (diagonalMap x y) := by
  rw [← sub_nonneg, crossBase_diff_eq hx hy]
  exact div_nonneg (mul_nonneg (sq_nonneg _) (P_pos (mid_mem hx hy) (sq_nonneg _)).le)
    (crossDenom_pos hx hy).le

theorem crossBase_lt_of_ne {x y : ℝ} (hx : x ∈ criticalInterval) (hy : y ∈ criticalInterval)
    (hxy : x ≠ y) : crossBase x y < crossBase (diagonalMap x y) (diagonalMap x y) := by
  have hw : 0 < ((x - y) / 2) ^ 2 := by
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)]
  rw [← sub_pos, crossBase_diff_eq hx hy]
  exact div_pos (mul_pos hw (P_pos (mid_mem hx hy) hw.le)) (crossDenom_pos hx hy)

/-- The diagonal cross base is decreasing along `I`: `c m m ≤ c L L` for `L ≤ m` in `I`. -/
theorem crossBase_diag_le {L m : ℝ} (hL0 : 0 < L) (hLm : L ≤ m) (hm1 : m ≤ 1) :
    crossBase m m ≤ crossBase L L := by
  rw [crossBase_self, crossBase_self]
  have := oppositeBase_anti hL0 hLm hm1
  linarith

/-! ### The exponent 2 -/

theorem poleBase_diff_identity (x y : ℝ) :
    2 * (poleBase x + poleBase y - 2 * poleBase (diagonalMap x y))
      = ((x - y) / 2) ^ 2 * (1 - 4 * ((x + y) / 2) - 4 * ((x - y) / 2) ^ 2) := by
  unfold poleBase diagonalMap
  ring

/-- `Δ H₂ = 2 (b x + b y - 2 b z) - 4 (c z z - c x y)`. -/
theorem energyN_one_decomp (x y : ℝ) :
    energyN 1 x y - energyN 1 (diagonalMap x y) (diagonalMap x y)
      = 2 * (poleBase x + poleBase y - 2 * poleBase (diagonalMap x y))
        - 4 * (crossBase (diagonalMap x y) (diagonalMap x y) - crossBase x y) := by
  unfold energyN
  ring

theorem energyN_one_nonpos {x y : ℝ} (hx : x ∈ criticalInterval) (hy : y ∈ criticalInterval) :
    energyN 1 x y - energyN 1 (diagonalMap x y) (diagonalMap x y) ≤ 0 := by
  have hml := (criticalInterval_bounds (mid_mem hx hy)).1
  have hw0 : 0 ≤ ((x - y) / 2) ^ 2 := sq_nonneg _
  rw [energyN_one_decomp, poleBase_diff_identity]
  have hneg : ((x - y) / 2) ^ 2 * (1 - 4 * ((x + y) / 2) - 4 * ((x - y) / 2) ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hw0 (by nlinarith)
  have hsub : 0 ≤ 4 * (crossBase (diagonalMap x y) (diagonalMap x y) - crossBase x y) := by
    linarith [crossBase_le hx hy]
  linarith

theorem energyN_one_neg_of_ne {x y : ℝ} (hx : x ∈ criticalInterval) (hy : y ∈ criticalInterval)
    (hxy : x ≠ y) : energyN 1 x y - energyN 1 (diagonalMap x y) (diagonalMap x y) < 0 := by
  have hml := (criticalInterval_bounds (mid_mem hx hy)).1
  have hw : 0 < ((x - y) / 2) ^ 2 := by
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)]
  rw [energyN_one_decomp, poleBase_diff_identity]
  have hneg : ((x - y) / 2) ^ 2 * (1 - 4 * ((x + y) / 2) - 4 * ((x - y) / 2) ^ 2) < 0 :=
    mul_neg_of_pos_of_neg hw (by nlinarith)
  have hsub : 0 ≤ 4 * (crossBase (diagonalMap x y) (diagonalMap x y) - crossBase x y) := by
    linarith [crossBase_le hx hy]
  linarith

/-! ### The high-order cell theorem -/

/-- The half-width bound `T = 1 / 128 ^ 2`. -/
def T : ℝ := 1 / 128 ^ 2

/-- The upper bound `P⁺ (L, U)` of `P m w` on `m ∈ [L, U]`, `w ∈ [0, T]`. -/
def Pplus (L U : ℝ) : ℝ :=
  4 * U ^ 5 + 3 * U ^ 4 - 4 * L + 1 + (20 * U ^ 4 + 16 * U ^ 3) * T
    + (32 * U ^ 3 + 32 * U ^ 2) * T ^ 2 + (16 * U ^ 2 + 32 * U) * T ^ 3 + 16 * T ^ 4

/-- `F'` for `F t = poleBase t ^ n`. -/
def Fp (n : ℕ) (t : ℝ) : ℝ := (n : ℝ) * t * poleBase t ^ (n - 1) / 2

/-- `F''` for `F t = poleBase t ^ n`. -/
def Fpp (n : ℕ) (t : ℝ) : ℝ :=
  (n : ℝ) * poleBase t ^ (n - 1) / 2 + (n : ℝ) * ((n - 1 : ℕ) : ℝ) * t ^ 2 * poleBase t ^ (n - 2) / 4

/-- The cell constant: `Δ H_{2 n} ≥ w * B n L U` on `m ∈ [L, U]`. -/
def B (n : ℕ) (L U : ℝ) : ℝ :=
  2 * Fpp n L - 8 * Fp n (U + 2 * T) - 4 * (n : ℝ) * crossBase L L ^ (n - 1) * Pplus L U / (8 * L ^ 4)

theorem P_le_Pplus {m w L U : ℝ} (hm0 : 0 ≤ m) (hL : L ≤ m) (hm : m ≤ U) (hw0 : 0 ≤ w)
    (hwT : w ≤ T) : P m w ≤ Pplus L U := by
  have hU0 : 0 ≤ U := le_trans hm0 hm
  have p2 : m ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ hm0 hm 2
  have p3 : m ^ 3 ≤ U ^ 3 := pow_le_pow_left₀ hm0 hm 3
  have p4 : m ^ 4 ≤ U ^ 4 := pow_le_pow_left₀ hm0 hm 4
  have p5 : m ^ 5 ≤ U ^ 5 := pow_le_pow_left₀ hm0 hm 5
  have hT0 : 0 ≤ T := by
    unfold T
    positivity
  have e0 : 4 * m ^ 5 + 3 * m ^ 4 - 4 * m + 1 ≤ 4 * U ^ 5 + 3 * U ^ 4 - 4 * L + 1 := by linarith
  have e1a : (20 * m ^ 4 + 16 * m ^ 3) * w ≤ (20 * U ^ 4 + 16 * U ^ 3) * T := by
    have h1 : (20 * m ^ 4 + 16 * m ^ 3) * w ≤ (20 * U ^ 4 + 16 * U ^ 3) * w :=
      mul_le_mul_of_nonneg_right (by linarith) hw0
    have h2 : (20 * U ^ 4 + 16 * U ^ 3) * w ≤ (20 * U ^ 4 + 16 * U ^ 3) * T :=
      mul_le_mul_of_nonneg_left hwT (by positivity)
    linarith
  have e1b : (-m ^ 2 - 4) * w ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg m]) hw0
  have e1 : (20 * m ^ 4 + 16 * m ^ 3 - m ^ 2 - 4) * w ≤ (20 * U ^ 4 + 16 * U ^ 3) * T := by
    have : (20 * m ^ 4 + 16 * m ^ 3 - m ^ 2 - 4) * w
        = (20 * m ^ 4 + 16 * m ^ 3) * w + (-m ^ 2 - 4) * w := by ring
    linarith
  have hw2 : w ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hw0 hwT 2
  have e2a : (32 * m ^ 3 + 32 * m ^ 2) * w ^ 2 ≤ (32 * U ^ 3 + 32 * U ^ 2) * T ^ 2 := by
    have h1 : (32 * m ^ 3 + 32 * m ^ 2) * w ^ 2 ≤ (32 * U ^ 3 + 32 * U ^ 2) * w ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg w)
    have h2 : (32 * U ^ 3 + 32 * U ^ 2) * w ^ 2 ≤ (32 * U ^ 3 + 32 * U ^ 2) * T ^ 2 :=
      mul_le_mul_of_nonneg_left hw2 (by positivity)
    linarith
  have e2b : (-4 * m) * w ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg w)
  have e2 : (32 * m ^ 3 + 32 * m ^ 2 - 4 * m) * w ^ 2 ≤ (32 * U ^ 3 + 32 * U ^ 2) * T ^ 2 := by
    have : (32 * m ^ 3 + 32 * m ^ 2 - 4 * m) * w ^ 2
        = (32 * m ^ 3 + 32 * m ^ 2) * w ^ 2 + (-4 * m) * w ^ 2 := by ring
    linarith
  have hw3 : w ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ hw0 hwT 3
  have e3a : (16 * m ^ 2 + 32 * m) * w ^ 3 ≤ (16 * U ^ 2 + 32 * U) * T ^ 3 := by
    have h1 : (16 * m ^ 2 + 32 * m) * w ^ 3 ≤ (16 * U ^ 2 + 32 * U) * w ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hw0 3)
    have h2 : (16 * U ^ 2 + 32 * U) * w ^ 3 ≤ (16 * U ^ 2 + 32 * U) * T ^ 3 :=
      mul_le_mul_of_nonneg_left hw3 (by positivity)
    linarith
  have e3b : (-4) * w ^ 3 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by norm_num) (pow_nonneg hw0 3)
  have e3 : (16 * m ^ 2 + 32 * m - 4) * w ^ 3 ≤ (16 * U ^ 2 + 32 * U) * T ^ 3 := by
    have : (16 * m ^ 2 + 32 * m - 4) * w ^ 3 = (16 * m ^ 2 + 32 * m) * w ^ 3 + (-4) * w ^ 3 := by
      ring
    linarith
  have hw4 : w ^ 4 ≤ T ^ 4 := pow_le_pow_left₀ hw0 hwT 4
  have e4 : 16 * w ^ 4 ≤ 16 * T ^ 4 := by linarith
  unfold P Pplus
  linarith

/-! ### Monotonicity helpers -/

theorem poleBase_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : poleBase s ≤ poleBase t := by
  unfold poleBase
  have := pow_le_pow_left₀ hs hst 2
  linarith

theorem Fp_mono {n : ℕ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : Fp n s ≤ Fp n t := by
  unfold Fp
  have hb : poleBase s ^ (n - 1) ≤ poleBase t ^ (n - 1) :=
    pow_le_pow_left₀ (poleBase_pos s).le (poleBase_mono hs hst) (n - 1)
  have h1 : s * poleBase s ^ (n - 1) ≤ t * poleBase t ^ (n - 1) :=
    mul_le_mul hst hb (pow_nonneg (poleBase_pos s).le _) (show 0 ≤ t by linarith)
  have h2 : (n : ℝ) * (s * poleBase s ^ (n - 1)) ≤ (n : ℝ) * (t * poleBase t ^ (n - 1)) :=
    mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
  nlinarith

theorem Fpp_mono {n : ℕ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : Fpp n s ≤ Fpp n t := by
  unfold Fpp
  have hb1 : poleBase s ^ (n - 1) ≤ poleBase t ^ (n - 1) :=
    pow_le_pow_left₀ (poleBase_pos s).le (poleBase_mono hs hst) (n - 1)
  have hb2 : poleBase s ^ (n - 2) ≤ poleBase t ^ (n - 2) :=
    pow_le_pow_left₀ (poleBase_pos s).le (poleBase_mono hs hst) (n - 2)
  have hs2 : s ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs hst 2
  have h1 : s ^ 2 * poleBase s ^ (n - 2) ≤ t ^ 2 * poleBase t ^ (n - 2) :=
    mul_le_mul hs2 hb2 (pow_nonneg (poleBase_pos s).le _) (sq_nonneg t)
  have h0 : 0 ≤ (n : ℝ) * ((n - 1 : ℕ) : ℝ) := mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg _)
  have h2 : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (s ^ 2 * poleBase s ^ (n - 2))
      ≤ (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (t ^ 2 * poleBase t ^ (n - 2)) :=
    mul_le_mul_of_nonneg_left h1 h0
  nlinarith

theorem pow_sub_pow_le {u v : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) (n : ℕ) :
    u ^ (n + 1) - v ^ (n + 1) ≤ ((n + 1 : ℕ) : ℝ) * u ^ n * (u - v) := by
  induction n with
  | zero =>
      simp only [zero_add, Nat.cast_one, one_mul, pow_zero, pow_one]
      linarith [sub_nonneg.mpr hvu]
  | succ n ih =>
      have hu : 0 ≤ u := le_trans hv hvu
      have hvpow : v ^ (n + 1) ≤ u ^ (n + 1) := pow_le_pow_left₀ hv hvu (n + 1)
      have h1 : u ^ (n + 2) - v ^ (n + 2)
          = u * (u ^ (n + 1) - v ^ (n + 1)) + v ^ (n + 1) * (u - v) := by
        rw [pow_succ, pow_succ]
        ring
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_left ih hu
      have h3 := mul_le_mul_of_nonneg_right hvpow (sub_nonneg.mpr hvu)
      have h5 : u * u ^ n = u ^ (n + 1) := by rw [pow_succ]; ring
      have h4 : u * (((n + 1 : ℕ) : ℝ) * u ^ n * (u - v)) + u ^ (n + 1) * (u - v)
          = ((n + 1 + 1 : ℕ) : ℝ) * u ^ (n + 1) * (u - v) := by
        rw [← h5]
        push_cast
        ring
      linarith [h2, h3, h4]

/-- `u ^ n - v ^ n ≤ n u ^ (n - 1) (u - v)` for `0 ≤ v ≤ u`, `n ≥ 1`. -/
theorem pow_sub_pow_le' {u v : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) {n : ℕ} (hn : 1 ≤ n) :
    u ^ n - v ^ n ≤ (n : ℝ) * u ^ (n - 1) * (u - v) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [Nat.succ_sub_one]
  exact pow_sub_pow_le hv hvu k


/-- The tangent bound: `F (z) - F (m) ≤ 2 w F' (U + 2 T)` for `z = m + 2 w`, `m ≤ U`. -/
theorem poleBase_tangent_bound (n : ℕ) (hn : 1 ≤ n) {U m d : ℝ} (hm0 : 0 < m) (hmU : m ≤ U)
    (hd : d ^ 2 ≤ T) :
    poleBase (m + 2 * d ^ 2) ^ n - poleBase m ^ n ≤ 2 * d ^ 2 * Fp n (U + 2 * T) := by
  have hw0 : 0 ≤ d ^ 2 := sq_nonneg d
  have hT0 : 0 ≤ T := by
    unfold T
    positivity
  have hzm : m ≤ m + 2 * d ^ 2 := by linarith
  have hb := pow_sub_pow_le' (poleBase_pos m).le (poleBase_mono hm0.le hzm) hn
  have hmul : 0 ≤ (n : ℝ) * poleBase (m + 2 * d ^ 2) ^ (n - 1) :=
    mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (poleBase_pos _).le _)
  calc poleBase (m + 2 * d ^ 2) ^ n - poleBase m ^ n
      ≤ (n : ℝ) * poleBase (m + 2 * d ^ 2) ^ (n - 1) * (poleBase (m + 2 * d ^ 2) - poleBase m) :=
        hb
    _ = (n : ℝ) * poleBase (m + 2 * d ^ 2) ^ (n - 1) * (2 * d ^ 2 * (m + d ^ 2)) / 2 := by
        unfold poleBase
        ring
    _ ≤ (n : ℝ) * poleBase (m + 2 * d ^ 2) ^ (n - 1) * (2 * d ^ 2 * (m + 2 * T)) / 2 := by
        have hi : m + d ^ 2 ≤ m + 2 * T := by linarith
        have hstep := mul_le_mul_of_nonneg_left hi (show 0 ≤ 2 * d ^ 2 by positivity)
        have := mul_le_mul_of_nonneg_left hstep hmul
        linarith [this]
    _ ≤ (n : ℝ) * poleBase (m + 2 * T) ^ (n - 1) * (2 * d ^ 2 * (m + 2 * T)) / 2 := by
        have hpow : poleBase (m + 2 * d ^ 2) ^ (n - 1) ≤ poleBase (m + 2 * T) ^ (n - 1) :=
          pow_le_pow_left₀ (poleBase_pos _).le
            (poleBase_mono (show 0 ≤ m + 2 * d ^ 2 by positivity)
              (show m + 2 * d ^ 2 ≤ m + 2 * T by linarith)) (n - 1)
        have hnneg : 0 ≤ 2 * d ^ 2 * (m + 2 * T) := mul_nonneg (by positivity) (by linarith)
        have hmul2 := mul_le_mul_of_nonneg_right hpow hnneg
        nlinarith [hmul2]
    _ = 2 * d ^ 2 * Fp n (m + 2 * T) := by
        unfold Fp
        ring
    _ ≤ 2 * d ^ 2 * Fp n (U + 2 * T) :=
        mul_le_mul_of_nonneg_left
          (Fp_mono (n := n) (show 0 ≤ m + 2 * T by linarith)
            (show m + 2 * T ≤ U + 2 * T by linarith)) (by positivity)

/-- The cross-chord difference is at most `w P⁺ L U / (8 L ^ 4)`. -/
theorem crossBase_diff_le {L U m d : ℝ} (hL0 : 0 < L) (hLm : L ≤ m) (hmU : m ≤ U)
    (hL : 55 / 64 ≤ L) (hU : U ≤ 56 / 64) (hx0 : 0 < m + d) (hz0 : 0 < m + 2 * d ^ 2)
    (hd : d ^ 2 ≤ T) :
    crossBase (m + 2 * d ^ 2) (m + 2 * d ^ 2) - crossBase (m + d) (m - d)
      ≤ d ^ 2 * Pplus L U / (8 * L ^ 4) := by
  have hm0 : 0 < m := lt_of_lt_of_le hL0 hLm
  have hw0 : 0 ≤ d ^ 2 := sq_nonneg d
  have hmI : m ∈ criticalInterval := Set.mem_Icc.mpr ⟨le_trans hL hLm, le_trans hmU hU⟩
  have hid := crossBase_diff_identity m d (ne_of_gt hx0) (ne_of_gt hz0)
  have hden : 0 < 8 * (m + 2 * d ^ 2) ^ 2 * (m ^ 2 + d ^ 2) := by
    nlinarith [sq_pos_of_pos hz0, sq_pos_of_pos hm0]
  have hcd_eq : crossBase (m + 2 * d ^ 2) (m + 2 * d ^ 2) - crossBase (m + d) (m - d)
      = d ^ 2 * P m (d ^ 2) / (8 * (m + 2 * d ^ 2) ^ 2 * (m ^ 2 + d ^ 2)) := by
    rw [eq_div_iff (ne_of_gt hden)]
    linarith [hid]
  rw [hcd_eq]
  have hP := P_le_Pplus hm0.le hLm hmU hw0 hd
  have hP0 : 0 ≤ d ^ 2 * P m (d ^ 2) := mul_nonneg hw0 (P_pos hmI hw0).le
  have hden2 : 8 * L ^ 4 ≤ 8 * (m + 2 * d ^ 2) ^ 2 * (m ^ 2 + d ^ 2) := by
    have hz2 : L ^ 2 ≤ (m + 2 * d ^ 2) ^ 2 :=
      pow_le_pow_left₀ hL0.le (show L ≤ m + 2 * d ^ 2 by linarith) 2
    have hm2 : L ^ 2 ≤ m ^ 2 + d ^ 2 := by
      have : L ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hL0.le hLm 2
      linarith
    nlinarith [mul_le_mul hz2 hm2 (sq_nonneg L) (sq_nonneg (m + 2 * d ^ 2))]
  calc d ^ 2 * P m (d ^ 2) / (8 * (m + 2 * d ^ 2) ^ 2 * (m ^ 2 + d ^ 2))
      ≤ d ^ 2 * P m (d ^ 2) / (8 * L ^ 4) := by
        apply (div_le_div_iff₀ (by positivity) (mul_pos (by norm_num) (pow_pos hL0 4))).2
        exact mul_le_mul_of_nonneg_left hden2 hP0
    _ ≤ d ^ 2 * Pplus L U / (8 * L ^ 4) :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hP hw0) (by positivity))

/-- The power difference of the cross bases, bounded by the secant estimate. -/
theorem crossBase_pow_le (n : ℕ) (hn : 1 ≤ n) {L U m d : ℝ} (hL0 : 0 < L) (hLm : L ≤ m)
    (hmU : m ≤ U) (hL : 55 / 64 ≤ L) (hU : U ≤ 56 / 64) (hx0 : 0 < m + d)
    (hz0 : 0 < m + 2 * d ^ 2) (hd : d ^ 2 ≤ T) :
    crossBase (m + 2 * d ^ 2) (m + 2 * d ^ 2) ^ n - crossBase (m + d) (m - d) ^ n
      ≤ (n : ℝ) * crossBase L L ^ (n - 1) * (d ^ 2 * Pplus L U / (8 * L ^ 4)) := by
  have hm0 : 0 < m := lt_of_lt_of_le hL0 hLm
  have hw0 : 0 ≤ d ^ 2 := sq_nonneg d
  have hmI : m ∈ criticalInterval := Set.mem_Icc.mpr ⟨le_trans hL hLm, le_trans hmU hU⟩
  have hd' : d ^ 2 ≤ (1 / 128) ^ 2 := by
    rw [div_pow, one_pow]
    exact hd
  have hcle : crossBase (m + d) (m - d) ≤ crossBase (m + 2 * d ^ 2) (m + 2 * d ^ 2) := by
    have hid := crossBase_diff_identity m d (ne_of_gt hx0) (ne_of_gt hz0)
    have hP := P_pos hmI hw0
    have hden : 0 < 8 * (m + 2 * d ^ 2) ^ 2 * (m ^ 2 + d ^ 2) := by
      nlinarith [sq_pos_of_pos hz0, sq_pos_of_pos hm0]
    have hnng : 0 ≤ d ^ 2 * P m (d ^ 2) := mul_nonneg hw0 hP.le
    have hprod : 0 ≤ 8 * (m + 2 * d ^ 2) ^ 2 * (m ^ 2 + d ^ 2)
        * (crossBase (m + 2 * d ^ 2) (m + 2 * d ^ 2) - crossBase (m + d) (m - d)) := by
      linarith [hid]
    linarith [nonneg_of_mul_nonneg_right hprod hden]
  have hcd := crossBase_diff_le hL0 hLm hmU hL hU hx0 hz0 hd
  have hb := pow_sub_pow_le' (crossBase_pos (y := m - d) hx0).le hcle hn
  have hcz : 0 < crossBase (m + 2 * d ^ 2) (m + 2 * d ^ 2) :=
    crossBase_pos (y := m + 2 * d ^ 2) hz0
  have hczL : crossBase (m + 2 * d ^ 2) (m + 2 * d ^ 2) ≤ crossBase L L := by
    have h1 : (56 : ℝ) / 64 + 2 * (1 / 128) ^ 2 < 1 := by norm_num
    exact crossBase_diag_le hL0 (show L ≤ m + 2 * d ^ 2 by linarith)
      (show m + 2 * d ^ 2 ≤ 1 by linarith)
  have hpow := pow_le_pow_left₀ hcz.le hczL (n - 1)
  have hnneg : 0 ≤ (n : ℝ) * crossBase L L ^ (n - 1) :=
    mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (crossBase_pos (x := L) hL0).le _)
  calc crossBase (m + 2 * d ^ 2) (m + 2 * d ^ 2) ^ n - crossBase (m + d) (m - d) ^ n
      ≤ (n : ℝ) * crossBase (m + 2 * d ^ 2) (m + 2 * d ^ 2) ^ (n - 1)
          * (crossBase (m + 2 * d ^ 2) (m + 2 * d ^ 2) - crossBase (m + d) (m - d)) := hb
    _ ≤ (n : ℝ) * crossBase L L ^ (n - 1)
          * (crossBase (m + 2 * d ^ 2) (m + 2 * d ^ 2) - crossBase (m + d) (m - d)) := by
        have := mul_le_mul_of_nonneg_right hpow (sub_nonneg.mpr hcle)
        nlinarith [this]
    _ ≤ (n : ℝ) * crossBase L L ^ (n - 1) * (d ^ 2 * Pplus L U / (8 * L ^ 4)) :=
        mul_le_mul_of_nonneg_left hcd hnneg

/-- The cell theorem: on `m ∈ [L, U] ⊆ I`, `d ^ 2 ≤ T`, the exponent-`n` difference is at least
`w * B n L U`, provided the convexity remainder of `poleBase ^ n` is nonnegative. -/
theorem delta_ge_cell (n : ℕ) (hn : 1 ≤ n)
    (hconv : ∀ m d : ℝ, 0 < m →
      Fpp n m * d ^ 2 ≤ poleBase (m + d) ^ n + poleBase (m - d) ^ n - 2 * poleBase m ^ n)
    {L U m d : ℝ} (hL : 55 / 64 ≤ L) (hLm : L ≤ m) (hmU : m ≤ U) (hU : U ≤ 56 / 64)
    (hd : d ^ 2 ≤ T) :
    d ^ 2 * B n L U
      ≤ energyN n (m + d) (m - d) - energyN n (m + 2 * d ^ 2) (m + 2 * d ^ 2) := by
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 55 / 64) hL
  have hm0 : 0 < m := lt_of_lt_of_le hL0 hLm
  have hw0 : 0 ≤ d ^ 2 := sq_nonneg d
  have hd' : d ^ 2 ≤ (1 / 128) ^ 2 := by
    rw [div_pow, one_pow]
    exact hd
  have hz0 : 0 < m + 2 * d ^ 2 := by linarith
  have hdabs : |d| ≤ 1 / 128 := by
    have h := sq_le_sq.mp hd'
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 128)] at h
    exact h
  have hx0 : 0 < m + d := by
    have : (0 : ℝ) < 55 / 64 - 1 / 128 := by norm_num
    linarith [(abs_le.mp hdabs).1, hL, hLm]
  have hy0 : 0 < m - d := by
    have : (0 : ℝ) < 55 / 64 - 1 / 128 := by norm_num
    linarith [(abs_le.mp hdabs).2, hL, hLm]
  have hdec : energyN n (m + d) (m - d) - energyN n (m + 2 * d ^ 2) (m + 2 * d ^ 2)
      = 2 * (poleBase (m + d) ^ n + poleBase (m - d) ^ n - 2 * poleBase m ^ n)
        - 4 * (poleBase (m + 2 * d ^ 2) ^ n - poleBase m ^ n)
        - 4 * (crossBase (m + 2 * d ^ 2) (m + 2 * d ^ 2) ^ n - crossBase (m + d) (m - d) ^ n) := by
    unfold energyN
    ring
  have h1 := hconv m d hm0
  have h1' : 2 * Fpp n L * d ^ 2
      ≤ 2 * (poleBase (m + d) ^ n + poleBase (m - d) ^ n - 2 * poleBase m ^ n) := by
    have := mul_le_mul_of_nonneg_right (Fpp_mono (n := n) hL0.le hLm) hw0
    linarith [this, h1]
  have h2 := poleBase_tangent_bound n hn hm0 hmU hd
  have h3 := crossBase_pow_le n hn hL0 hLm hmU hL hU hx0 hz0 hd
  have hwB : d ^ 2 * B n L U
      = d ^ 2 * (2 * Fpp n L) - d ^ 2 * (8 * Fp n (U + 2 * T))
        - d ^ 2 * (4 * (n : ℝ) * crossBase L L ^ (n - 1) * Pplus L U) / (8 * L ^ 4) := by
    unfold B
    ring
  have hR : 4 * ((n : ℝ) * crossBase L L ^ (n - 1) * (d ^ 2 * Pplus L U / (8 * L ^ 4)))
      = d ^ 2 * (4 * (n : ℝ) * crossBase L L ^ (n - 1) * Pplus L U) / (8 * L ^ 4) := by ring
  rw [hdec, hwB]
  linarith [h1', h2, h3, hR]

/-- The cell theorem in the original coordinates. -/
theorem delta_ge (n : ℕ) (hn : 1 ≤ n)
    (hconv : ∀ m d : ℝ, 0 < m →
      Fpp n m * d ^ 2 ≤ poleBase (m + d) ^ n + poleBase (m - d) ^ n - 2 * poleBase m ^ n)
    {L U : ℝ} (hL : 55 / 64 ≤ L) (_hLU : L ≤ U) (hU : U ≤ 56 / 64)
    {x y : ℝ} (hx : x ∈ criticalInterval) (hy : y ∈ criticalInterval)
    (hm : (x + y) / 2 ∈ Set.Icc L U) :
    ((x - y) / 2) ^ 2 * B n L U
      ≤ energyN n x y - energyN n (diagonalMap x y) (diagonalMap x y) := by
  obtain ⟨hLm, hmU⟩ := Set.mem_Icc.mp hm
  have h := delta_ge_cell n hn hconv hL hLm hmU hU (sqdev_le hx hy)
  rw [show (x + y) / 2 + (x - y) / 2 = x from by ring,
    show (x + y) / 2 - (x - y) / 2 = y from by ring, ← diagonalMap_eq] at h
  exact h

/-! ### Cells -/

/-- The closed cell `[cellLo N i, cellHi N i]` of the `N`-fold subdivision of `I`. -/
def cellLo (N i : ℕ) : ℝ := 55 / 64 + (i : ℝ) / (64 * (N : ℝ))

def cellHi (N i : ℕ) : ℝ := 55 / 64 + ((i + 1 : ℕ) : ℝ) / (64 * (N : ℝ))

theorem cellHi_last {N : ℕ} (hN : 0 < N) : cellHi N (N - 1) = 56 / 64 := by
  unfold cellHi
  rw [show (N - 1 + 1 : ℕ) = N by omega]
  have : ((N : ℝ) / (64 * (N : ℝ)) : ℝ) = 1 / 64 := by
    field_simp
  rw [this]
  ring

/-- The `N` closed cells cover `I` (endpoints included). -/
theorem cell_cover {N : ℕ} (hN : 0 < N) {m : ℝ} (hm : m ∈ criticalInterval) :
    ∃ i : ℕ, i < N ∧ m ∈ Set.Icc (cellLo N i) (cellHi N i) := by
  obtain ⟨hml, hmu⟩ := criticalInterval_bounds hm
  have hN0 : (0 : ℝ) < 64 * (N : ℝ) := by positivity
  have hfloor_le : ((⌊(m - 55 / 64) * (64 * (N : ℝ))⌋₊ : ℕ) : ℝ)
      ≤ (m - 55 / 64) * (64 * (N : ℝ)) :=
    Nat.floor_le (by positivity)
  have hfloor_lt : (m - 55 / 64) * (64 * (N : ℝ)) < ((⌊(m - 55 / 64) * (64 * (N : ℝ))⌋₊ : ℕ) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have lo_of (k : ℕ) (hk : (k : ℝ) ≤ (m - 55 / 64) * (64 * (N : ℝ))) : cellLo N k ≤ m := by
    unfold cellLo
    have : (k : ℝ) / (64 * (N : ℝ)) ≤ m - 55 / 64 := (div_le_iff₀ hN0).2 hk
    linarith
  have hi_of (k : ℕ) (hk : (m - 55 / 64) * (64 * (N : ℝ)) < (k : ℝ) + 1) : m ≤ cellHi N k := by
    unfold cellHi
    push_cast
    have h1 : (m - 55 / 64) * (64 * (N : ℝ)) / (64 * (N : ℝ)) < ((k : ℝ) + 1) / (64 * (N : ℝ)) :=
      (div_lt_div_iff_of_pos_right hN0).2 (by linarith)
    have h2 : (m - 55 / 64) * (64 * (N : ℝ)) / (64 * (N : ℝ)) = m - 55 / 64 := by
      field_simp
    linarith
  rcases Nat.lt_or_ge (N - 1) ⌊(m - 55 / 64) * (64 * (N : ℝ))⌋₊ with hbig | hsmall
  · refine ⟨N - 1, Nat.sub_lt hN one_pos, Set.mem_Icc.mpr ⟨lo_of _ ?_, ?_⟩⟩
    · exact le_trans (Nat.cast_le.mpr hbig.le) hfloor_le
    · exact le_trans hmu (le_of_eq (cellHi_last hN).symm)
  · have hklt : ⌊(m - 55 / 64) * (64 * (N : ℝ))⌋₊ < N := by omega
    exact ⟨⌊(m - 55 / 64) * (64 * (N : ℝ))⌋₊, hklt,
      Set.mem_Icc.mpr ⟨lo_of _ hfloor_le, hi_of _ hfloor_lt⟩⟩

end FivePointEnergy.Tasks.G4.Task_G4_7.Common

