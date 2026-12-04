module

public import FivePointEnergy.TaskStatements.G0
public import FivePointEnergy.Contracts.EndgameBridge
public import FivePointEnergy.Tasks.G4.Task_G4_10
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G0-P: the explicit competitor for the higher-order auxiliary potentials (Schwartz v4 Theorem 1.3)

Delivery for `FivePointEnergy.Tasks.G0.Task_G0_P.proof`, target path
`FivePointEnergy/Tasks/G0/Task_G0_P.lean`.

For every integer `k ≥ 7` the square pyramid `latitudeCompetitor k = pyramid t_k` with
`t_k = sqrt ((k - 1) / (k + 1))` is valid, is a pyramid, and has strictly lower `G k`-energy than the
triangular bipyramid. (The point `pyramid t_k 0` has height `1 - 2 / (1 + t_k ^ 2) = -1 / k`.)

## Method (执行说明 G0-P)

The chord table of `pyramid t` is potential-free, so it is reused from G4-10
(`pyramid_chord_table`, `crossBase_self`). With `t_k ^ 2 = (k - 1) / (k + 1)` the three inverse bases
are `4 - 4 / k ^ 2` (two base diagonals), `2 + 2 / k` (four north-pole chords) and `2 - 2 / k ^ 2`
(four base edges), hence
`E_{G_k}(P_k) = 2 (4 / k ^ 2) ^ k + 4 (2 - 2 / k) ^ k + 4 (2 + 2 / k ^ 2) ^ k`
while `E_{G_k}(T) = 6 · 2 ^ k + 3`.

- `k = 7, 8, 9`: exact rational certificates, decided by `norm_num`.
- `k ≥ 10`: dividing by `2 ^ k`, the three normalized terms are bounded uniformly by
  `(1 - 1 / k) ^ k ≤ exp (-1) ≤ 24 / 65 < 3 / 8` (Mathlib's `Real.one_sub_div_pow_le_exp_neg`
  and the first five terms of the exponential series),
  `(1 + 1 / k ^ 2) ^ k ≤ exp (1 / k) ≤ (1 - 1 / k) ⁻¹ ≤ (1 - 1 / 10) ⁻¹ = 10 / 9`
  (`Real.one_add_div_pow_le_exp`, `Real.exp_bound_div_one_sub_of_interval`) and
  `(2 / k ^ 2) ^ k ≤ (1 / 50) ^ 10`.
  With `2 (1 / 50) ^ 10 ≤ 1 / 18` the normalized energy is at most `3 / 2 + 40 / 9 + 1 / 18 = 6`,
  and `6 · 2 ^ k < 6 · 2 ^ k + 3`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FivePointEnergy.Tasks.G0.Task_G0_P

open FivePointEnergy.TaskStatements.G0 (latitudeCompetitor)
open FivePointEnergy.TaskStatements.G4 (oppositeBase poleBase crossBase)
open FivePointEnergy.Tasks.G4.Task_G4_10 (pyramidChords pyramid_chord_table crossBase_self)
open FivePointEnergy.Contracts (pyramid_valid_of_pos)

/-! ### The latitude parameter and the three inverse bases -/

/-- The latitude parameter `t_k = sqrt ((k - 1) / (k + 1))` of the competitor `latitudeCompetitor k`. -/
def latitudeParam (k : ℕ) : ℝ := Real.sqrt (((k : ℝ) - 1) / ((k : ℝ) + 1))

theorem latitudeParam_pos {k : ℕ} (hk : 2 ≤ k) : 0 < latitudeParam k := by
  unfold latitudeParam
  apply Real.sqrt_pos.2
  have hk2 : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  exact div_pos (by linarith) (by linarith)

theorem latitudeParam_sq {k : ℕ} (hk : 1 ≤ k) :
    (latitudeParam k) ^ 2 = ((k : ℝ) - 1) / ((k : ℝ) + 1) := by
  unfold latitudeParam
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact Real.sq_sqrt (div_nonneg (by linarith) (by linarith))

/-- Inverse opposite base: the two base diagonals have squared chord length `4 - 4 / k ^ 2`. -/
theorem oppositeBase_inv_latitudeParam {k : ℕ} (hk : 7 ≤ k) :
    (oppositeBase (latitudeParam k))⁻¹ = 4 - 4 / (k : ℝ) ^ 2 := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  have hk1' : (k : ℝ) - 1 ≠ 0 := by linarith
  have hkp : (k : ℝ) + 1 ≠ 0 := by linarith
  unfold oppositeBase
  rw [latitudeParam_sq (by omega), inv_div]
  field_simp [hk0, hk1', hkp]
  ring

/-- Inverse pole base: the four north-pole chords have squared chord length `2 + 2 / k`. -/
theorem poleBase_inv_latitudeParam {k : ℕ} (hk : 7 ≤ k) :
    (poleBase (latitudeParam k))⁻¹ = 2 + 2 / (k : ℝ) := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  have hkp : (k : ℝ) + 1 ≠ 0 := by linarith
  unfold poleBase
  rw [latitudeParam_sq (by omega), inv_div]
  field_simp [hk0, hkp]
  ring

/-- Inverse cross base: the four base edges have squared chord length `2 - 2 / k ^ 2`. -/
theorem crossBase_inv_latitudeParam {k : ℕ} (hk : 7 ≤ k) :
    (crossBase (latitudeParam k) (latitudeParam k))⁻¹ = 2 - 2 / (k : ℝ) ^ 2 := by
  rw [crossBase_self, mul_inv_rev, oppositeBase_inv_latitudeParam hk]
  ring

/-! ### The two energies -/

/-- The energy of the competitor: two base diagonals, four north-pole chords and four base edges. -/
theorem energy_latitudeCompetitor {k : ℕ} (hk : 7 ≤ k) :
    energy (G k) (latitudeCompetitor k) =
      2 * (4 / (k : ℝ) ^ 2) ^ k + 4 * (2 - 2 / (k : ℝ)) ^ k + 4 * (2 + 2 / (k : ℝ) ^ 2) ^ k := by
  have ht : 0 < latitudeParam k := latitudeParam_pos (by omega)
  have hgo : G k (oppositeBase (latitudeParam k))⁻¹ = (4 / (k : ℝ) ^ 2) ^ k := by
    unfold G
    rw [oppositeBase_inv_latitudeParam hk]
    ring
  have hgp : G k (poleBase (latitudeParam k))⁻¹ = (2 - 2 / (k : ℝ)) ^ k := by
    unfold G
    rw [poleBase_inv_latitudeParam hk]
    ring
  have hgc : G k (crossBase (latitudeParam k) (latitudeParam k))⁻¹ = (2 + 2 / (k : ℝ) ^ 2) ^ k := by
    unfold G
    rw [crossBase_inv_latitudeParam hk]
    ring
  change energy (G k) (pyramid (latitudeParam k)) = _
  simp only [energy, pyramid_chord_table _ ht, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [pyramidChords]
  rw [hgo, hgp, hgc]
  ring

/-- The energy of the triangular bipyramid under `G k`: six chords of squared length two and three of
length three. -/
theorem energy_tbp_G {k : ℕ} (hk : k ≠ 0) : energy (G k) tbp = 6 * 2 ^ k + 3 := by
  rw [energy_tbp]
  norm_num [G, zero_pow hk]

/-- Factor out `2 ^ k`: each of the three squared chord lengths is `2` times a normalized value. -/
theorem energy_latitudeCompetitor_norm {k : ℕ} :
    2 * (4 / (k : ℝ) ^ 2) ^ k + 4 * (2 - 2 / (k : ℝ)) ^ k + 4 * (2 + 2 / (k : ℝ) ^ 2) ^ k =
      (2 : ℝ) ^ k * (2 * (2 / (k : ℝ) ^ 2) ^ k + 4 * (1 - 1 / (k : ℝ)) ^ k +
        4 * (1 + 1 / (k : ℝ) ^ 2) ^ k) := by
  rw [show (4 : ℝ) / (k : ℝ) ^ 2 = 2 * (2 / (k : ℝ) ^ 2) by ring,
    show (2 : ℝ) - 2 / (k : ℝ) = 2 * (1 - 1 / (k : ℝ)) by ring,
    show (2 : ℝ) + 2 / (k : ℝ) ^ 2 = 2 * (1 + 1 / (k : ℝ) ^ 2) by ring,
    mul_pow, mul_pow, mul_pow]
  ring

/-! ### The small exponents `k = 7, 8, 9`: exact rational certificates -/

/-- For `k = 7, 8, 9` all three bases are rationals and the comparison is decided exactly. -/
theorem energy_latitudeCompetitor_lt_tbp_small {k : ℕ} (hk : k = 7 ∨ k = 8 ∨ k = 9) :
    energy (G k) (latitudeCompetitor k) < energy (G k) tbp := by
  rcases hk with rfl | rfl | rfl
  · rw [energy_latitudeCompetitor (by norm_num), energy_tbp_G (by norm_num)]
    norm_num
  · rw [energy_latitudeCompetitor (by norm_num), energy_tbp_G (by norm_num)]
    norm_num
  · rw [energy_latitudeCompetitor (by norm_num), energy_tbp_G (by norm_num)]
    norm_num

/-! ### The uniform exponential bounds for `k ≥ 10` -/

/-- `exp 1 ≥ 65 / 24`: the first five terms of the exponential series (`1 + 1 + 1/2 + 1/6 + 1/24`). -/
theorem exp_one_ge : (65 / 24 : ℝ) ≤ Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 5
  norm_num at h
  exact h

/-- Hence `exp (-1) ≤ 24 / 65`. -/
theorem exp_neg_one_le : Real.exp (-1) ≤ (24 / 65 : ℝ) := by
  calc Real.exp (-1) = 1 / Real.exp 1 := by rw [Real.exp_neg, one_div]
    _ ≤ 1 / (65 / 24 : ℝ) := one_div_le_one_div_of_le (by norm_num) exp_one_ge
    _ = 24 / 65 := by norm_num

/-- The north-pole term: `(1 - 1 / k) ^ k ≤ exp (-1) ≤ 24 / 65 < 3 / 8`. -/
theorem one_sub_inv_pow_lt {k : ℕ} (hk : 1 ≤ k) : (1 - 1 / (k : ℝ)) ^ k ≤ 3 / 8 := by
  have h1 : (1 - 1 / (k : ℝ)) ^ k ≤ Real.exp (-1) :=
    Real.one_sub_div_pow_le_exp_neg (n := k) (t := 1) (by exact_mod_cast hk)
  linarith [exp_neg_one_le]

/-- The base-edge term: `(1 + 1 / k ^ 2) ^ k ≤ exp (1 / k) ≤ (1 - 1 / k) ⁻¹ ≤ (1 - 1 / 10) ⁻¹ = 10 / 9`
for `k ≥ 10`. -/
theorem one_add_inv_sq_pow_le {k : ℕ} (hk : 10 ≤ k) : (1 + 1 / (k : ℝ) ^ 2) ^ k ≤ 10 / 9 := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hk0 : (0 : ℝ) < k := by linarith
  have hx : -(k : ℝ) ≤ 1 / (k : ℝ) := by
    have : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
    linarith
  have h := Real.one_add_div_pow_le_exp (m := k) (x := 1 / (k : ℝ)) hx
  have h1 : (1 + 1 / (k : ℝ) ^ 2) ^ k ≤ Real.exp (1 / (k : ℝ)) := by
    convert h using 1
    rw [div_div, sq]
  have h2 : Real.exp (1 / (k : ℝ)) ≤ 1 / (1 - 1 / (k : ℝ)) :=
    Real.exp_bound_div_one_sub_of_interval (by positivity) ((div_lt_one hk0).mpr hk1)
  have hinv : 1 / (k : ℝ) ≤ 1 / (10 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk)
  have h3 : 1 / (1 - 1 / (k : ℝ)) ≤ 1 / (1 - 1 / (10 : ℝ)) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [hinv])
  have h4 : 1 / (1 - 1 / (10 : ℝ)) = 10 / 9 := by norm_num
  calc (1 + 1 / (k : ℝ) ^ 2) ^ k ≤ Real.exp (1 / (k : ℝ)) := h1
    _ ≤ 1 / (1 - 1 / (k : ℝ)) := h2
    _ ≤ 1 / (1 - 1 / (10 : ℝ)) := h3
    _ = 10 / 9 := h4

/-- The base-diagonal term: `(2 / k ^ 2) ^ k ≤ (1 / 50) ^ 10` for `k ≥ 10`. -/
theorem two_div_sq_pow_le {k : ℕ} (hk : 10 ≤ k) : (2 / (k : ℝ) ^ 2) ^ k ≤ ((1 : ℝ) / 50) ^ 10 := by
  have hk10 : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (2 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / 50 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hq : (10 : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hk10 2
    linarith
  have hsplit : (2 / (k : ℝ) ^ 2) ^ k = (2 / (k : ℝ) ^ 2) ^ 10 * (2 / (k : ℝ) ^ 2) ^ (k - 10) := by
    rw [← pow_add, show 10 + (k - 10) = k by omega]
  rw [hsplit]
  calc (2 / (k : ℝ) ^ 2) ^ 10 * (2 / (k : ℝ) ^ 2) ^ (k - 10)
      ≤ ((1 : ℝ) / 50) ^ 10 * (2 / (k : ℝ) ^ 2) ^ (k - 10) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 10) (by positivity)
    _ ≤ ((1 : ℝ) / 50) ^ 10 * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) (h2.trans (by norm_num))) (by positivity)
    _ = ((1 : ℝ) / 50) ^ 10 := mul_one _

/-- The normalized energy `E_{G_k}(P_k) / 2 ^ k` is at most `6` for `k ≥ 10`. -/
theorem energy_latitudeCompetitor_norm_le_six {k : ℕ} (hk : 10 ≤ k) :
    2 * (2 / (k : ℝ) ^ 2) ^ k + 4 * (1 - 1 / (k : ℝ)) ^ k + 4 * (1 + 1 / (k : ℝ) ^ 2) ^ k ≤ 6 := by
  have hsmall : 2 * ((1 : ℝ) / 50) ^ 10 ≤ 1 / 18 := by norm_num
  linarith [one_sub_inv_pow_lt (k := k) (by omega), one_add_inv_sq_pow_le hk, two_div_sq_pow_le hk]

/-- For `k ≥ 10` the competitor beats the bipyramid by the uniform bounds. -/
theorem energy_latitudeCompetitor_lt_tbp_large {k : ℕ} (hk : 10 ≤ k) :
    energy (G k) (latitudeCompetitor k) < energy (G k) tbp := by
  have hE : energy (G k) (latitudeCompetitor k) ≤ 6 * 2 ^ k := by
    rw [energy_latitudeCompetitor (by omega), energy_latitudeCompetitor_norm]
    calc (2 : ℝ) ^ k * (2 * (2 / (k : ℝ) ^ 2) ^ k + 4 * (1 - 1 / (k : ℝ)) ^ k +
          4 * (1 + 1 / (k : ℝ) ^ 2) ^ k)
        ≤ (2 : ℝ) ^ k * 6 :=
          mul_le_mul_of_nonneg_left (energy_latitudeCompetitor_norm_le_six hk) (by positivity)
      _ = 6 * 2 ^ k := by ring
  rw [energy_tbp_G (by omega)]
  linarith [hE]

/-! ### The witness -/

theorem proof : FivePointEnergy.TaskStatements.G0.G0_P := by
  intro k hk
  have ht : 0 < latitudeParam k := latitudeParam_pos (by omega)
  refine ⟨show Valid (pyramid (latitudeParam k)) from pyramid_valid_of_pos ht,
    ⟨latitudeParam k, ht, ?_⟩, ?_⟩
  · exact ⟨LinearIsometryEquiv.refl ℝ E3, Equiv.refl (Fin 5), fun _ => rfl⟩
  · rcases lt_or_ge k 10 with hk10 | hk10
    · exact energy_latitudeCompetitor_lt_tbp_small (by omega)
    · exact energy_latitudeCompetitor_lt_tbp_large hk10

end FivePointEnergy.Tasks.G0.Task_G0_P

-- Local axiom audit (the project's `verify_task.py` repeats this on the delivered module).
#print axioms FivePointEnergy.Tasks.G0.Task_G0_P.proof
