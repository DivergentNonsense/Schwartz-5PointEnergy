module

public import FivePointEnergy.TaskStatements.G2
public import FivePointEnergy.Tasks.G2.Task_G2_N.Certificate
import FivePointEnergy.Tasks.G2.Task_G2_N.Taylor
import FivePointEnergy.Tasks.G2.Task_G2_5.Conditional
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # G2-N: the strict local comparison of the cubic potential (Schwartz v4 §3.7, §§5.2–5.5)

`proof : G2_N`: every configuration of `Ω₀` other than the centre has larger `G₃` energy than the
triangular bipyramid.

* `avatarEnergy_G3`: the local energy `E` of `G₃` is the sum of `northBase ^ 3` over the four
  planar points and `pairBase ^ 3` over the six pairs (G2-1).
* The centre certificate (`Certificate.lean`) evaluates the mixed partials at `ξ₀` exactly in
  `ℤ[√3]`. The seven first partials vanish, the Hessian is `(hessA + hessB √3) / 4` with
  `12 |v|² ≤ vᵀ H v`, and on every non-decreasing word the third and fourth partials are at
  most `400` and `4000`. Mixed partials of the analytic `E` are symmetric
  (`mixedPartial_comp_perm`), so non-decreasing words cover all words.
* `Powers123`'s weight bound gives `|∂ᴵE| ≤ 281984 · ∏_{j<5} 4(3 + j)` for every fifth partial
  on all of space.
* `center_lt_five` (Taylor's formula of order four along the segment) gives `E(ξ₀) < E(q)` on
  the closed cube, and `localStrict_of_cube` (G2-5) transfers it to `Ω₀`.

The paper scales `G₃` by three so that the constants of §5 apply. Here the Taylor argument is
run on `E` itself with the margin `12` (the least eigenvalue of `H` is about `14.01`); the terms
of order three to five then contribute at most `0.031 |v|²` against `6 |v|²`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FivePointEnergy.Tasks.G2.Task_G2_N

open FivePointEnergy FivePointEnergy.Contracts FivePointEnergy.TaskStatements.G2

theorem scaleK_eq : scaleK = 4 * (K4 : ℝ) := by
  norm_num [scaleK, Λ0, Ξ0, K4]

theorem scaleK_pos : 0 < scaleK := by
  unfold scaleK
  positivity

/-- Mixed partials of an analytic function are symmetric. -/
theorem mixedPartial_comp_perm {F : Coordinates → ℝ} (hF : ContDiff ℝ ⊤ F) {m : ℕ}
    (I : Fin m → Fin 7) (σ : Equiv.Perm (Fin m)) (q : Coordinates) :
    mixedPartial (I ∘ σ) F q = mixedPartial I F q :=
  hF.contDiffAt.iteratedFDeriv_comp_perm (fun j => coordDirection (I j)) σ

/-! ### The centre derivatives -/

theorem stationary (i : Fin 7) : mixedPartial (fun _ : Fin 1 => i) cubic tbpCenter = 0 := by
  have h := cubicVal_sound (fun _ : Fin 1 => i) (a := (0, 0)) (by simpa using stationary_check i)
  simp only [Int.cast_zero, zero_mul, add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left scaleK_pos.ne'

theorem hessian (i j : Fin 7) : mixedPartial ![i, j] cubic tbpCenter = hessEntry i j := by
  have h := cubicVal_sound ![i, j] (a := (hessA i j * K4, hessB i j * K4))
    (by simpa using hessian_check i j)
  rw [scaleK_eq] at h
  have hK : (4 * (K4 : ℝ)) ≠ 0 := by norm_num [K4]
  apply mul_left_cancel₀ hK
  rw [h]
  unfold hessEntry
  push_cast
  ring

/-- From the scaled value `A + B √3` of `K x` and `|A| + 2 |B| ≤ M K`, `|x| ≤ M`. -/
theorem abs_le_of_val {x : ℝ} {v : ℤ × ℤ} (h : scaleK * x = v.1 + v.2 * Real.sqrt 3) {M : ℕ}
    (hb : v.1.natAbs + 2 * v.2.natAbs ≤ M * (4 ^ 16 * 3 ^ 14)) : |x| ≤ M := by
  have hs : Real.sqrt 3 ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  set K : ℝ := scaleK with hKdef
  have hK : K = 4 ^ 16 * 3 ^ 14 := by norm_num [hKdef, scaleK, Λ0, Ξ0]
  have hpos : (0 : ℝ) < K := by rw [hK]; positivity
  have hb' : |(v.1 : ℝ)| + 2 * |(v.2 : ℝ)| ≤ M * K := by
    have := (Nat.cast_le (α := ℝ)).mpr hb
    rw [hK]
    push_cast [Nat.cast_natAbs, Int.cast_abs] at this ⊢
    linarith
  have hx : |x| * K = |(v.1 : ℝ) + v.2 * Real.sqrt 3| := by
    rw [← h, abs_mul, abs_of_pos hpos, mul_comm]
  have htri : |(v.1 : ℝ) + v.2 * Real.sqrt 3| ≤ |(v.1 : ℝ)| + 2 * |(v.2 : ℝ)| := by
    calc |(v.1 : ℝ) + v.2 * Real.sqrt 3| ≤ |(v.1 : ℝ)| + |(v.2 : ℝ) * Real.sqrt 3| :=
          abs_add_le _ _
      _ = |(v.1 : ℝ)| + |(v.2 : ℝ)| * Real.sqrt 3 := by rw [abs_mul, abs_of_nonneg hs0]
      _ ≤ |(v.1 : ℝ)| + 2 * |(v.2 : ℝ)| := by
          nlinarith [abs_nonneg (v.2 : ℝ)]
  have : |x| * K ≤ M * K := by linarith
  exact le_of_mul_le_mul_right this hpos

theorem third (I : Fin 3 → Fin 7) : |mixedPartial I cubic tbpCenter| ≤ 400 := by
  rw [← mixedPartial_comp_perm contDiff_cubic I (Tuple.sort I)]
  have hJ : Monotone (I ∘ Tuple.sort I) := Tuple.monotone_sort I
  have hc := third_check _ _ _ (hJ (show (0 : Fin 3) ≤ 1 by decide))
    (hJ (show (1 : Fin 3) ≤ 2 by decide))
  have hofn : List.ofFn (I ∘ Tuple.sort I) =
      [(I ∘ Tuple.sort I) 0, (I ∘ Tuple.sort I) 1, (I ∘ Tuple.sort I) 2] := by
    simp [List.ofFn_succ]
  unfold boundCheck at hc
  split at hc
  · rename_i v hv
    have h := cubicVal_sound (I ∘ Tuple.sort I) (a := v) (by rw [hofn]; exact hv)
    exact_mod_cast abs_le_of_val h (of_decide_eq_true hc)
  · exact absurd hc Bool.false_ne_true

theorem fourth (I : Fin 4 → Fin 7) : |mixedPartial I cubic tbpCenter| ≤ 4000 := by
  rw [← mixedPartial_comp_perm contDiff_cubic I (Tuple.sort I)]
  have hJ : Monotone (I ∘ Tuple.sort I) := Tuple.monotone_sort I
  have hc := fourth_check _ _ _ _ (hJ (show (0 : Fin 4) ≤ 1 by decide))
    (hJ (show (1 : Fin 4) ≤ 2 by decide)) (hJ (show (2 : Fin 4) ≤ 3 by decide))
  have hofn : List.ofFn (I ∘ Tuple.sort I) =
      [(I ∘ Tuple.sort I) 0, (I ∘ Tuple.sort I) 1, (I ∘ Tuple.sort I) 2,
        (I ∘ Tuple.sort I) 3] := by
    simp [List.ofFn_succ]
  unfold boundCheck at hc
  split at hc
  · rename_i v hv
    have h := cubicVal_sound (I ∘ Tuple.sort I) (a := v) (by rw [hofn]; exact hv)
    exact_mod_cast abs_le_of_val h (of_decide_eq_true hc)
  · exact absurd hc Bool.false_ne_true

theorem fifth (I : Fin 5 → Fin 7) (q : Coordinates) (_ : q ∈ localCube) :
    |mixedPartial I cubic q| ≤ 281984 * 2580480 := by
  have h := abs_mixedPartial_cubic_le I q
  have hp : ∏ j ∈ Finset.range 5, (4 * (3 + j) : ℝ) = 2580480 := by
    norm_num [Finset.prod_range_succ]
  rwa [hp] at h

theorem small :
    7 * (taylorScale * 400 / 6 + taylorScale ^ 2 * 4000 / 24 +
      taylorScale ^ 3 * (281984 * 2580480) / 120) < 12 / 2 := by
  rw [Task_G2_5.Conditional.taylorScale_eq]
  norm_num

/-- The strict comparison on the closed cube. -/
theorem cubic_lt {q : Coordinates} (hq : q ∈ localCube) (hne : q ≠ tbpCenter) :
    cubic tbpCenter < cubic q :=
  center_lt_five contDiff_cubic stationary
    (fun v => by simpa only [hessian] using hessian_margin v) third fourth fifth small hq hne

/-- G2-N: the strict `G₃` comparison on `Ω₀` away from the centre. -/
theorem proof : G2_N :=
  Task_G2_5.Conditional.localStrict_of_cube fun q hq hne => by
    rw [avatarEnergy_G3, avatarEnergy_G3]
    exact cubic_lt hq hne

end FivePointEnergy.Tasks.G2.Task_G2_N
