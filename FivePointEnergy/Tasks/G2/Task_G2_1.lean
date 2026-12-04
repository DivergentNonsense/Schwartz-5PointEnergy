module

public import FivePointEnergy.TaskStatements.G2
public import FivePointEnergy.Geometry.TBP
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G2-1: the pair formula, smoothness and the stationary centre (Schwartz v4 §5.2, §5.5)

Delivery for `FivePointEnergy.Tasks.G2.Task_G2_1.proof`, target path
`FivePointEnergy/Tasks/G2/Task_G2_1.lean`.

Equations (45)–(47) and (62)–(63) for the four computational potentials of
`LocalPotential`: the energy of the avatar of `q ∈ EuclideanSpace ℝ (Fin 7)` is the rational
function `rationalEnergy` (four north-pole terms and six finite pairs), it is smooth on the whole
coordinate space, and the triangular bipyramid `tbpCenter` is a stationary point in all seven
coordinates.

## Method

* `four_sub_chordSq_inverseStereo` and `four_sub_chordSq_inverseStereo_northPole`: with
  `D = 1 + a² + b²`, `E = 1 + c² + d²`, the squared chord of two planar points is
  `4((a-c)² + (b-d)²)/(DE)` and of a point and the north pole `4/D`, so the potential arguments
  `4 - r²` are `pairBase` and `northBase`. `energy_avatar` expands `energy` once with
  `Fin.sum_univ_castSucc` (the north pole has label `Fin.last 4`) into the common shape of
  `rationalEnergy`.
* Smoothness: each potential is a polynomial in `4 - u`; `northBase` and `pairBase` have
  denominators `D ≥ 1`, `DE ≥ 1`, so the finite sums are `ContDiff ℝ ⊤`.
* Stationarity (route (b) of 执行说明): `iteratedFDeriv_one_apply` and `fderiv_eq_deriv_line`
  reduce the first mixed partial to the derivative of `h ↦ E(ξ₀ + h eᵢ)` at `0`. For each of the
  seven coordinates the energy along the line is an explicit ten-term rational function of `h`
  (`norm_num` through `fromCoordinates`, `tbpCenter`, `coordDirection`); each term is
  differentiated by `hasDerivAt_northBase` / `hasDerivAt_pairBase` (quotient rule on
  affine paths) composed with the potential, and the ten derivatives cancel by `ring` since the
  centre value `4 - pairBase = 4 - northBase` is the squared chord length `2, 3, 4` of the pair.

Dependencies: only G0-1 (`Geometry/Stereographic.lean`, `Geometry/Regions.lean`) and
`Contracts.Auxiliary`. No undelivered task is used.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FivePointEnergy.Tasks.G2.Task_G2_1

open FivePointEnergy.TaskStatements.G2 (LocalPotential localEnergy rationalEnergy northBase
  pairBase mixedPartial coordDirection)
open FivePointEnergy.Contracts (avatarEnergy)

/-! ### The squared chord lengths as `4 - northBase` and `4 - pairBase` -/

/-- Squared chord of two planar points: `4 - pairBase`. -/
theorem four_sub_chordSq_inverseStereo (p q : Plane) :
    4 - chordSq (inverseStereo p) (inverseStereo q) = pairBase (p 0) (p 1) (q 0) (q 1) := by
  rw [chordSq_inverseStereo, dist_eq_norm, plane_sub_norm_sq, plane_norm_sq, plane_norm_sq,
    pairBase]
  field_simp
  ring

/-- Squared chord of a planar point and the north pole: `4 - northBase`. -/
theorem four_sub_chordSq_inverseStereo_northPole (p : Plane) :
    4 - chordSq (inverseStereo p) northPole = northBase (p 0) (p 1) := by
  rw [chordSq_inverseStereo_northPole, plane_norm_sq, northBase]
  field_simp
  ring

/-- Squared chord of two planar points as 4 - pairBase. -/
theorem chordSq_inverseStereo_pair (p q : Plane) :
    chordSq (inverseStereo p) (inverseStereo q) = 4 - pairBase (p 0) (p 1) (q 0) (q 1) := by
  linarith [four_sub_chordSq_inverseStereo p q]

/-- Squared chord of a planar point and the north pole as 4 - northBase. -/
theorem chordSq_inverseStereo_north (p : Plane) :
    chordSq (inverseStereo p) northPole = 4 - northBase (p 0) (p 1) := by
  linarith [four_sub_chordSq_inverseStereo_northPole p]

/-- The energy of an avatar as four north-pole terms and the six finite pairs (45)–(47). -/
theorem energy_avatar (F : ℝ → ℝ) (p : Fin 4 → Plane) :
    energy F (avatar p) =
      (∑ i : Fin 4, F (4 - northBase (p i 0) (p i 1))) +
        ∑ i : Fin 4, ∑ j : Fin 4,
          if i < j then F (4 - pairBase (p i 0) (p i 1) (p j 0) (p j 1)) else 0 := by
  rw [energy,
    Fin.sum_univ_castSucc
      (fun i : Fin 5 => ∑ j : Fin 5, if i < j then F (chordSq (avatar p i) (avatar p j)) else 0)]
  have hlast : (∑ j : Fin 5, if Fin.last 4 < j then F (chordSq (avatar p (Fin.last 4)) (avatar p j))
      else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => ite_eq_right (not_lt_of_ge j.le_last)
  rw [hlast, add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_castSucc]
  simp only [avatar_castSucc, avatar_last, Fin.castSucc_lt_castSucc_iff,
    ite_eq_left (Fin.castSucc_lt_last i), chordSq_inverseStereo_pair,
    chordSq_inverseStereo_north, add_comm]

/-! ### Smoothness -/

/-- Coordinate projections on EuclideanSpace ℝ (Fin 7) are smooth. -/
theorem contDiff_coord (i : Fin 7) : ContDiff ℝ ⊤ (fun q : Coordinates => q i) := by
  exact (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 7 => ℝ) i).contDiff

/-- The planar coordinates of romCoordinates q are coordinates of q or zero. -/
theorem contDiff_fromCoordinates (i : Fin 4) (j : Fin 2) :
    ContDiff ℝ ⊤ (fun q : Coordinates => fromCoordinates q i j) := by
  fin_cases i <;> fin_cases j <;>
    first
  | exact contDiff_coord _
  | exact contDiff_const

/-- The four computational potentials are polynomials in `4 - u`. -/
theorem contDiff_potential (a : LocalPotential) : ContDiff ℝ ⊤ a.potential := by
  have hG (k : ℕ) : ContDiff ℝ ⊤ (G k) := (contDiff_const.sub contDiff_id).pow k
  cases a
  · exact hG 4
  · exact (hG 5).sub (contDiff_const.mul (hG 1))
  · exact hG 6
  · exact (((hG 10).add (contDiff_const.mul (hG 5))).add (contDiff_const.mul (hG 2))).div_const 32

/-- The four computational potentials are differentiable everywhere. -/
theorem differentiable_potential (a : LocalPotential) : Differentiable ℝ a.potential :=
  (contDiff_potential a).differentiable (by simp)

/-- The denominator 1 + f² + g² of 
orthBase and of pairBase. -/
theorem contDiff_denL {f g : Coordinates → ℝ} (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) :
    ContDiff ℝ ⊤ (fun q => 1 + f q ^ 2 + g q ^ 2) :=
  (contDiff_const.add (hf.pow 2)).add (hg.pow 2)

/-- 
orthBase of smooth coordinates is smooth (denominator ≥ 1). -/
theorem contDiff_northBase {f g : Coordinates → ℝ} (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) :
    ContDiff ℝ ⊤ (fun q => northBase (f q) (g q)) := by
  unfold northBase
  exact ((contDiff_const).mul ((hf.pow 2).add (hg.pow 2))).div
    (contDiff_denL hf hg) (fun q => by positivity)

/-- pairBase of smooth coordinates is smooth (denominator ≥ 1). -/
theorem contDiff_pairBase {a b c d : Coordinates → ℝ} (ha : ContDiff ℝ ⊤ a) (hb : ContDiff ℝ ⊤ b)
    (hc : ContDiff ℝ ⊤ c) (hd : ContDiff ℝ ⊤ d) :
    ContDiff ℝ ⊤ (fun q => pairBase (a q) (b q) (c q) (d q)) := by
  have hN : ContDiff ℝ ⊤ (fun q =>
      1 + 2 * a q * c q + 2 * b q * d q + (a q ^ 2 + b q ^ 2) * (c q ^ 2 + d q ^ 2)) := by
    refine ((contDiff_const.add ((contDiff_const.mul ha).mul hc)).add
      ((contDiff_const.mul hb).mul hd)).add ?_
    exact ((ha.pow 2).add (hb.pow 2)).mul ((hc.pow 2).add (hd.pow 2))
  unfold pairBase
  exact (contDiff_const.mul hN).div ((contDiff_denL ha hb).mul (contDiff_denL hc hd))
    (fun q => by positivity)

/-- The rational pair formula is smooth on the whole coordinate space. -/
theorem contDiff_rationalEnergy (a : LocalPotential) : ContDiff ℝ ⊤ (rationalEnergy a) := by
  have hpot := contDiff_potential a
  have hcoord := contDiff_fromCoordinates
  unfold rationalEnergy
  refine ContDiff.add (ContDiff.sum fun i _ => ?_)
    (ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_)
  · exact hpot.comp (contDiff_const.sub (contDiff_northBase (hcoord i 0) (hcoord i 1)))
  · by_cases hij : i < j
    · simp only [ite_eq_left hij]
      exact hpot.comp (contDiff_const.sub
        (contDiff_pairBase (hcoord i 0) (hcoord i 1) (hcoord j 0) (hcoord j 1)))
    · simp only [ite_eq_right hij]
      exact contDiff_const

/-! ### The structure fields -/

/-- Equations (45)–(47): the energy in the seven free coordinates is the rational pair formula. -/
theorem localEnergy_eq_rationalEnergy (a : LocalPotential) (q : Coordinates) :
    localEnergy a q = rationalEnergy a q := by
  unfold localEnergy avatarEnergy rationalEnergy
  exact energy_avatar a.potential (fromCoordinates q)

/-- The energy is smooth on the whole coordinate space. -/
theorem smooth_localEnergy (a : LocalPotential) : ContDiff ℝ ⊤ (localEnergy a) := by
  have h : localEnergy a = rationalEnergy a := funext (localEnergy_eq_rationalEnergy a)
  rw [h]
  exact contDiff_rationalEnergy a

/-- The Fréchet derivative along a direction is the one-variable derivative of the line. -/
theorem fderiv_eq_deriv_line {F : Coordinates → ℝ} {q v : Coordinates}
    (h : DifferentiableAt ℝ F q) :
    fderiv ℝ F q v = deriv (fun h : ℝ => F (q + h • v)) 0 := by
  have hi : HasDerivAt (fun h : ℝ => q + h • v) v 0 := by
    exact ((hasDerivAt_const (0 : ℝ) q).fun_add ((hasDerivAt_id' 0).smul_const v)).congr_deriv
      (by simp)
  exact (HasFDerivAt.comp_hasDerivAt_of_eq (x := 0) h.hasFDerivAt hi (by simp)).deriv.symm

/-! ### Derivatives of the ten terms along a coordinate line -/

/-- The potential composed with `4 - B`, where `B` has derivative `b` at `0` and `4 - B 0 = u`. -/
theorem hasDerivAt_potential_sub' {F : ℝ → ℝ} (hF : Differentiable ℝ F) {B : ℝ → ℝ} {b u : ℝ}
    (hB : HasDerivAt B b 0) (hu : 4 - B 0 = u) :
    HasDerivAt (fun h => F (4 - B h)) (-deriv F u * b) 0 := by
  refine (HasDerivAt.comp (x := 0) (hF (4 - B 0)).hasDerivAt (hB.const_sub 4)).congr_deriv ?_
  rw [hu]
  ring

/-- Derivative of X² + Y², the numerator of 
orthBase. -/
theorem hasDerivAt_sqSum {X Y : ℝ → ℝ} {x' y' : ℝ} (hX : HasDerivAt X x' 0)
    (hY : HasDerivAt Y y' 0) :
    HasDerivAt (fun h => X h ^ 2 + Y h ^ 2) (2 * X 0 * x' + 2 * Y 0 * y') 0 :=
  ((hX.fun_pow 2).fun_add (hY.fun_pow 2)).congr_deriv
    (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one])

/-- Derivative of the linear denominator 1 + A² + B². -/
theorem hasDerivAt_denL {A B : ℝ → ℝ} {a' b' : ℝ} (hA : HasDerivAt A a' 0)
    (hB : HasDerivAt B b' 0) :
    HasDerivAt (fun h => 1 + A h ^ 2 + B h ^ 2) (2 * A 0 * a' + 2 * B 0 * b') 0 :=
  (((hasDerivAt_const 0 (1 : ℝ)).fun_add (hA.fun_pow 2)).fun_add (hB.fun_pow 2)).congr_deriv
    (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)

/-- Derivative of `northBase` along two curves: the quotient rule for `4S/(1 + S)`. -/
theorem hasDerivAt_northBase {X Y : ℝ → ℝ} {x' y' : ℝ} (hX : HasDerivAt X x' 0)
    (hY : HasDerivAt Y y' 0) :
    HasDerivAt (fun h => northBase (X h) (Y h))
      (8 * (X 0 * x' + Y 0 * y') / (1 + X 0 ^ 2 + Y 0 ^ 2) ^ 2) 0 := by
  have hs := hasDerivAt_sqSum hX hY
  have hden : 1 + X 0 ^ 2 + Y 0 ^ 2 ≠ 0 := by positivity
  have hdiv := (HasDerivAt.const_mul (4 : ℝ) hs).fun_div (hasDerivAt_denL hX hY) hden
  unfold northBase
  exact hdiv.congr_deriv (by ring)

/-- Derivative of the numerator 1 + 2AC + 2BD + (A² + B²)(C² + D²) of pairBase. -/
theorem hasDerivAt_pairNumer {A B C D : ℝ → ℝ} {a' b' c' d' : ℝ} (hA : HasDerivAt A a' 0)
    (hB : HasDerivAt B b' 0) (hC : HasDerivAt C c' 0) (hD : HasDerivAt D d' 0) :
    HasDerivAt
      (fun h => 1 + 2 * A h * C h + 2 * B h * D h + (A h ^ 2 + B h ^ 2) * (C h ^ 2 + D h ^ 2))
      (2 * a' * C 0 + 2 * A 0 * c' + (2 * b' * D 0 + 2 * B 0 * d') +
        ((2 * A 0 * a' + 2 * B 0 * b') * (C 0 ^ 2 + D 0 ^ 2) +
          (A 0 ^ 2 + B 0 ^ 2) * (2 * C 0 * c' + 2 * D 0 * d'))) 0 := by
  have h1 : HasDerivAt (fun h => 2 * A h * C h) (2 * a' * C 0 + 2 * A 0 * c') 0 :=
    ((HasDerivAt.const_mul (2 : ℝ) hA).fun_mul hC).congr_deriv (by ring)
  have h2 : HasDerivAt (fun h => 2 * B h * D h) (2 * b' * D 0 + 2 * B 0 * d') 0 :=
    ((HasDerivAt.const_mul (2 : ℝ) hB).fun_mul hD).congr_deriv (by ring)
  have h34 : HasDerivAt (fun h => (A h ^ 2 + B h ^ 2) * (C h ^ 2 + D h ^ 2))
      ((2 * A 0 * a' + 2 * B 0 * b') * (C 0 ^ 2 + D 0 ^ 2) +
        (A 0 ^ 2 + B 0 ^ 2) * (2 * C 0 * c' + 2 * D 0 * d')) 0 :=
    ((hasDerivAt_sqSum hA hB).fun_mul (hasDerivAt_sqSum hC hD)).congr_deriv (by ring)
  exact ((((hasDerivAt_const 0 (1 : ℝ)).fun_add h1).fun_add h2).fun_add h34).congr_deriv (by ring)

/-- Derivative of `pairBase` along four curves: the quotient rule for `4N/(DE)`. -/
theorem hasDerivAt_pairBase {A B C D : ℝ → ℝ} {a' b' c' d' : ℝ} (hA : HasDerivAt A a' 0)
    (hB : HasDerivAt B b' 0) (hC : HasDerivAt C c' 0) (hD : HasDerivAt D d' 0) :
    HasDerivAt (fun h => pairBase (A h) (B h) (C h) (D h))
      (4 * ((2 * a' * C 0 + 2 * A 0 * c' + (2 * b' * D 0 + 2 * B 0 * d') +
            (2 * A 0 * a' + 2 * B 0 * b') * (C 0 ^ 2 + D 0 ^ 2) +
            (A 0 ^ 2 + B 0 ^ 2) * (2 * C 0 * c' + 2 * D 0 * d'))
           * ((1 + A 0 ^ 2 + B 0 ^ 2) * (1 + C 0 ^ 2 + D 0 ^ 2))
          - (1 + 2 * A 0 * C 0 + 2 * B 0 * D 0 + (A 0 ^ 2 + B 0 ^ 2) * (C 0 ^ 2 + D 0 ^ 2)) *
            ((2 * A 0 * a' + 2 * B 0 * b') * (1 + C 0 ^ 2 + D 0 ^ 2) +
              (1 + A 0 ^ 2 + B 0 ^ 2) * (2 * C 0 * c' + 2 * D 0 * d')))
        / ((1 + A 0 ^ 2 + B 0 ^ 2) * (1 + C 0 ^ 2 + D 0 ^ 2)) ^ 2) 0 := by
  have hN := hasDerivAt_pairNumer hA hB hC hD
  have hL := hasDerivAt_denL hA hB
  have hR := hasDerivAt_denL hC hD
  have hDE : HasDerivAt (fun h => (1 + A h ^ 2 + B h ^ 2) * (1 + C h ^ 2 + D h ^ 2))
      ((2 * A 0 * a' + 2 * B 0 * b') * (1 + C 0 ^ 2 + D 0 ^ 2) +
        (1 + A 0 ^ 2 + B 0 ^ 2) * (2 * C 0 * c' + 2 * D 0 * d')) 0 :=
    (hL.fun_mul hR).congr_deriv (by ring)
  have hden : (1 + A 0 ^ 2 + B 0 ^ 2) * (1 + C 0 ^ 2 + D 0 ^ 2) ≠ 0 := by positivity
  unfold pairBase
  exact ((HasDerivAt.const_mul (4 : ℝ) hN).fun_div hDE hden).congr_deriv (by ring)

/-! ### Common one-variable derivatives -/

theorem hasDerivAt_const_zero : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0 := hasDerivAt_const _ _

theorem hasDerivAt_negSqrt : HasDerivAt (fun _ : ℝ => -(Real.sqrt 3 / 3)) 0 0 :=
  hasDerivAt_const _ _

theorem hasDerivAt_sqrt : HasDerivAt (fun _ : ℝ => Real.sqrt 3 / 3) 0 0 := hasDerivAt_const _ _

theorem hasDerivAt_negOne : HasDerivAt (fun _ : ℝ => (-1 : ℝ)) 0 0 := hasDerivAt_const _ _

theorem hasDerivAt_one : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 0 := hasDerivAt_const _ _

theorem hasDerivAt_id_zero : HasDerivAt (fun h : ℝ => h) 1 0 := hasDerivAt_id' 0

theorem hasDerivAt_one_add : HasDerivAt (fun h : ℝ => 1 + h) 1 0 :=
  (hasDerivAt_one.fun_add hasDerivAt_id_zero).congr_deriv (by norm_num)

theorem hasDerivAt_negOne_add : HasDerivAt (fun h : ℝ => -1 + h) 1 0 :=
  (hasDerivAt_negOne.fun_add hasDerivAt_id_zero).congr_deriv (by norm_num)

theorem hasDerivAt_negSqrt_add : HasDerivAt (fun h : ℝ => -(Real.sqrt 3 / 3) + h) 1 0 :=
  (hasDerivAt_negSqrt.fun_add hasDerivAt_id_zero).congr_deriv (by norm_num)

theorem hasDerivAt_sqrt_add : HasDerivAt (fun h : ℝ => Real.sqrt 3 / 3 + h) 1 0 :=
  (hasDerivAt_sqrt.fun_add hasDerivAt_id_zero).congr_deriv (by norm_num)

/-! ### Powers of `√3` -/

theorem sq_sqrt3 : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)

/-- Powers of √3 reduce two at a time. -/
theorem pow_succ_sqrt3 (n : ℕ) : Real.sqrt 3 ^ (n + 2) = 3 * Real.sqrt 3 ^ n := by
  rw [pow_add, sq_sqrt3, mul_comm]

/-- √3 ^ 3 = 3√3; fed to 
linarith together with sq_sqrt3. -/
theorem pow3_sqrt3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
  rw [show (3 : ℕ) = 1 + 2 by norm_num, pow_succ_sqrt3, pow_one]

/-- The square of the equatorial coordinate magnitude √3/3. -/
theorem sq_sqrt3_div3 : (Real.sqrt 3 / 3) ^ 2 = (1 : ℝ) / 3 := by
  rw [div_pow, sq_sqrt3]
  norm_num

/-- The same for its negative. -/
theorem sq_negSqrt : (-(Real.sqrt 3 / 3)) ^ 2 = (1 : ℝ) / 3 := by
  rw [neg_sq, sq_sqrt3_div3]

/-! ### The centre values `4 - northBase` and `4 - pairBase` (the squared chord lengths) -/

theorem northBase_one : 4 - northBase (1 + 0) 0 = 2 := by norm_num [northBase]

theorem northBase_negOne : 4 - northBase (-1 + 0) 0 = 2 := by norm_num [northBase]

theorem northBase_negOne_h : 4 - northBase (-1) 0 = 2 := by norm_num [northBase]

theorem northBase_negSqrt : 4 - northBase 0 (-(Real.sqrt 3 / 3) + 0) = 3 := by
  simp only [northBase, add_zero, sq_negSqrt]
  ring

theorem northBase_sqrt : 4 - northBase 0 (Real.sqrt 3 / 3 + 0) = 3 := by
  simp only [northBase, add_zero, sq_sqrt3_div3]
  ring

theorem northBase_h_sqrt : 4 - northBase 0 (Real.sqrt 3 / 3) = 3 := by
  simp only [northBase, sq_sqrt3_div3]
  ring

theorem northBase_h_negSqrt : 4 - northBase 0 (-(Real.sqrt 3 / 3)) = 3 := by
  simp only [northBase, sq_negSqrt]
  ring

theorem pairBase_one_negSqrt : 4 - pairBase (1 + 0) 0 0 (-(Real.sqrt 3 / 3)) = 2 := by
  unfold pairBase
  simp only [sq_negSqrt]
  ring

theorem pairBase_one_sqrt : 4 - pairBase (1 + 0) 0 0 (Real.sqrt 3 / 3) = 2 := by
  unfold pairBase
  simp only [sq_sqrt3_div3]
  ring

theorem pairBase_one_negOne : 4 - pairBase (1 + 0) 0 (-1) 0 = 4 := by
  unfold pairBase
  ring

theorem pairBase_h_negOne : 4 - pairBase 1 0 (-1) 0 = 4 := by
  unfold pairBase
  ring

theorem pairBase_h_negSqrt : 4 - pairBase 1 0 0 (-(Real.sqrt 3 / 3)) = 2 := by
  unfold pairBase
  simp only [sq_negSqrt]
  ring

theorem pairBase_h_sqrt : 4 - pairBase 1 0 0 (Real.sqrt 3 / 3) = 2 := by
  unfold pairBase
  simp only [sq_sqrt3_div3]
  ring

theorem pairBase_negOne_sqrt : 4 - pairBase (-1) 0 0 (Real.sqrt 3 / 3) = 2 := by
  unfold pairBase
  simp only [sq_sqrt3_div3]
  ring

theorem pairBase_negSqrt_negOne : 4 - pairBase 0 (-(Real.sqrt 3 / 3)) (-1) 0 = 2 := by
  unfold pairBase
  simp only [sq_negSqrt]
  ring

/-- The antipodal equatorial pair `(0, -√3/3) – (0, √3/3)` has squared chord length `3`. -/
theorem pairBase_negSqrt_sqrt : 4 - pairBase 0 (-(Real.sqrt 3 / 3)) 0 (Real.sqrt 3 / 3) = 3 := by
  unfold pairBase
  simp only [sq_negSqrt, sq_sqrt3_div3]
  field_simp
  nlinarith [sq_sqrt3, pow3_sqrt3]

/-- Once the energy along the coordinate line is explicit and has derivative `0` at `0`,
the mixed partial vanishes. -/
theorem stationary_of_line (a : LocalPotential) (i : Fin 7) {E : ℝ → ℝ} {c : ℝ}
    (hE : (fun h : ℝ => localEnergy a (tbpCenter + h • coordDirection i)) = E)
    (hD : HasDerivAt E c 0) (hc : c = 0) :
    mixedPartial (fun _ : Fin 1 => i) (localEnergy a) tbpCenter = 0 := by
  simp only [mixedPartial, iteratedFDeriv_one_apply]
  rw [fderiv_eq_deriv_line ((smooth_localEnergy a).differentiable (by simp) tbpCenter), hE,
    hD.deriv, hc]

/-! ### Coordinate 0: the point `(1, 0)` moves to `(1 + h, 0)` -/

theorem energy_line_0 (a : LocalPotential) :
    (fun h : ℝ => localEnergy a (tbpCenter + h • coordDirection 0)) =
    fun h : ℝ =>
      a.potential (4 - northBase (1 + h) 0) +
      a.potential (4 - pairBase (1 + h) 0 0 (-(Real.sqrt 3 / 3))) +
      a.potential (4 - pairBase (1 + h) 0 (-1) 0) +
      a.potential (4 - pairBase (1 + h) 0 0 (Real.sqrt 3 / 3)) +
      (a.potential (4 - northBase 0 (-(Real.sqrt 3 / 3))) +
        a.potential (4 - northBase (-1) 0) + a.potential (4 - northBase 0 (Real.sqrt 3 / 3)) +
        a.potential (4 - pairBase 0 (-(Real.sqrt 3 / 3)) (-1) 0) +
        a.potential (4 - pairBase 0 (-(Real.sqrt 3 / 3)) 0 (Real.sqrt 3 / 3)) +
        a.potential (4 - pairBase (-1) 0 0 (Real.sqrt 3 / 3))) := by
  funext h
  rw [localEnergy_eq_rationalEnergy]
  simp only [rationalEnergy, Fin.sum_univ_castSucc, Fin.sum_univ_zero]
  norm_num [fromCoordinates, tbpCenter, coordDirection, PiLp.toLp_apply, PiLp.add_apply,
    PiLp.smul_apply, PiLp.toLp_single, PiLp.single_apply]
  ring

theorem stationary_coord_0 (a : LocalPotential) :
    mixedPartial (fun _ : Fin 1 => (0 : Fin 7)) (localEnergy a) tbpCenter = 0 := by
  have hpot : Differentiable ℝ a.potential := differentiable_potential a
  have bn : HasDerivAt (fun h : ℝ => northBase (1 + h) 0) 2 0 :=
    (hasDerivAt_northBase hasDerivAt_one_add hasDerivAt_const_zero).congr_deriv (by norm_num)
  have dn : HasDerivAt (fun h : ℝ => a.potential (4 - northBase (1 + h) 0))
      (-deriv a.potential 2 * 2) 0 :=
    hasDerivAt_potential_sub' hpot bn northBase_one
  have b1 : HasDerivAt (fun h : ℝ => pairBase (1 + h) 0 0 (-(Real.sqrt 3 / 3))) (-1) 0 :=
    (hasDerivAt_pairBase hasDerivAt_one_add hasDerivAt_const_zero hasDerivAt_const_zero
      hasDerivAt_negSqrt).congr_deriv (by simp only [sq_negSqrt]; ring)
  have d1 : HasDerivAt (fun h : ℝ => a.potential (4 - pairBase (1 + h) 0 0 (-(Real.sqrt 3 / 3))))
      (-deriv a.potential 2 * -1) 0 :=
    hasDerivAt_potential_sub' hpot b1 pairBase_one_negSqrt
  have b2 : HasDerivAt (fun h : ℝ => pairBase (1 + h) 0 (-1) 0) 0 0 :=
    (hasDerivAt_pairBase hasDerivAt_one_add hasDerivAt_const_zero hasDerivAt_negOne
      hasDerivAt_const_zero).congr_deriv (by ring)
  have d2 : HasDerivAt (fun h : ℝ => a.potential (4 - pairBase (1 + h) 0 (-1) 0))
      (-deriv a.potential 4 * 0) 0 :=
    hasDerivAt_potential_sub' hpot b2 pairBase_one_negOne
  have b3 : HasDerivAt (fun h : ℝ => pairBase (1 + h) 0 0 (Real.sqrt 3 / 3)) (-1) 0 :=
    (hasDerivAt_pairBase hasDerivAt_one_add hasDerivAt_const_zero hasDerivAt_const_zero
      hasDerivAt_sqrt).congr_deriv (by simp only [sq_sqrt3_div3]; ring)
  have d3 : HasDerivAt (fun h : ℝ => a.potential (4 - pairBase (1 + h) 0 0 (Real.sqrt 3 / 3)))
      (-deriv a.potential 2 * -1) 0 :=
    hasDerivAt_potential_sub' hpot b3 pairBase_one_sqrt
  have dc : HasDerivAt (fun _ : ℝ =>
      a.potential (4 - northBase 0 (-(Real.sqrt 3 / 3))) +
      a.potential (4 - northBase (-1) 0) + a.potential (4 - northBase 0 (Real.sqrt 3 / 3)) +
      a.potential (4 - pairBase 0 (-(Real.sqrt 3 / 3)) (-1) 0) +
      a.potential (4 - pairBase 0 (-(Real.sqrt 3 / 3)) 0 (Real.sqrt 3 / 3)) +
      a.potential (4 - pairBase (-1) 0 0 (Real.sqrt 3 / 3))) 0 0 := hasDerivAt_const _ _
  have hD : HasDerivAt
      (fun h : ℝ =>
        a.potential (4 - northBase (1 + h) 0) +
        a.potential (4 - pairBase (1 + h) 0 0 (-(Real.sqrt 3 / 3))) +
        a.potential (4 - pairBase (1 + h) 0 (-1) 0) +
        a.potential (4 - pairBase (1 + h) 0 0 (Real.sqrt 3 / 3)) +
        (a.potential (4 - northBase 0 (-(Real.sqrt 3 / 3))) +
          a.potential (4 - northBase (-1) 0) + a.potential (4 - northBase 0 (Real.sqrt 3 / 3)) +
          a.potential (4 - pairBase 0 (-(Real.sqrt 3 / 3)) (-1) 0) +
          a.potential (4 - pairBase 0 (-(Real.sqrt 3 / 3)) 0 (Real.sqrt 3 / 3)) +
          a.potential (4 - pairBase (-1) 0 0 (Real.sqrt 3 / 3))))
      (-deriv a.potential 2 * 2 + -deriv a.potential 2 * -1 + -deriv a.potential 4 * 0 +
        -deriv a.potential 2 * -1 + 0) 0 :=
    ((((dn.add d1).add d2).add d3).add dc)
  exact stationary_of_line a 0 (energy_line_0 a) hD (by ring)

/-! ### Coordinate 1: the point `(0, -√3/3)` moves to `(h, -√3/3)` -/

theorem energy_line_1 (a : LocalPotential) :
    (fun h : ℝ => localEnergy a (tbpCenter + h • coordDirection 1)) =
    fun h : ℝ =>
      a.potential (4 - northBase h (-(Real.sqrt 3 / 3))) +
      a.potential (4 - pairBase 1 0 h (-(Real.sqrt 3 / 3))) +
      a.potential (4 - pairBase h (-(Real.sqrt 3 / 3)) (-1) 0) +
      a.potential (4 - pairBase h (-(Real.sqrt 3 / 3)) 0 (Real.sqrt 3 / 3)) +
      (a.potential (4 - northBase 1 0) + a.potential (4 - northBase (-1) 0) +
        a.potential (4 - northBase 0 (Real.sqrt 3 / 3)) +
        a.potential (4 - pairBase 1 0 (-1) 0) + a.potential (4 - pairBase 1 0 0 (Real.sqrt 3 / 3)) +
        a.potential (4 - pairBase (-1) 0 0 (Real.sqrt 3 / 3))) := by
  funext h
  rw [localEnergy_eq_rationalEnergy]
  simp only [rationalEnergy, Fin.sum_univ_castSucc, Fin.sum_univ_zero]
  norm_num [fromCoordinates, tbpCenter, coordDirection, PiLp.toLp_apply, PiLp.add_apply,
    PiLp.smul_apply, PiLp.toLp_single, PiLp.single_apply]
  ring

theorem stationary_coord_1 (a : LocalPotential) :
    mixedPartial (fun _ : Fin 1 => (1 : Fin 7)) (localEnergy a) tbpCenter = 0 := by
  have hpot : Differentiable ℝ a.potential := differentiable_potential a
  have bn : HasDerivAt (fun h : ℝ => northBase h (-(Real.sqrt 3 / 3))) 0 0 :=
    (hasDerivAt_northBase hasDerivAt_id_zero hasDerivAt_negSqrt).congr_deriv (by ring)
  have dn : HasDerivAt (fun h : ℝ => a.potential (4 - northBase h (-(Real.sqrt 3 / 3))))
      (-deriv a.potential 3 * 0) 0 :=
    hasDerivAt_potential_sub' hpot bn northBase_h_negSqrt
  have b1 : HasDerivAt (fun h : ℝ => pairBase 1 0 h (-(Real.sqrt 3 / 3))) 3 0 :=
    (hasDerivAt_pairBase hasDerivAt_one hasDerivAt_const_zero hasDerivAt_id_zero
      hasDerivAt_negSqrt).congr_deriv (by simp only [sq_negSqrt]; ring)
  have d1 : HasDerivAt (fun h : ℝ => a.potential (4 - pairBase 1 0 h (-(Real.sqrt 3 / 3))))
      (-deriv a.potential 2 * 3) 0 :=
    hasDerivAt_potential_sub' hpot b1 pairBase_h_negSqrt
  have b2 : HasDerivAt (fun h : ℝ => pairBase h (-(Real.sqrt 3 / 3)) (-1) 0) (-3) 0 :=
    (hasDerivAt_pairBase hasDerivAt_id_zero hasDerivAt_negSqrt hasDerivAt_negOne
      hasDerivAt_const_zero).congr_deriv (by simp only [sq_negSqrt]; ring)
  have d2 : HasDerivAt (fun h : ℝ => a.potential (4 - pairBase h (-(Real.sqrt 3 / 3)) (-1) 0))
      (-deriv a.potential 2 * -3) 0 :=
    hasDerivAt_potential_sub' hpot b2 pairBase_negSqrt_negOne
  have b3 : HasDerivAt (fun h : ℝ => pairBase h (-(Real.sqrt 3 / 3)) 0 (Real.sqrt 3 / 3)) 0 0 :=
    (hasDerivAt_pairBase hasDerivAt_id_zero hasDerivAt_negSqrt hasDerivAt_const_zero
      hasDerivAt_sqrt).congr_deriv (by ring)
  have d3 : HasDerivAt
      (fun h : ℝ => a.potential (4 - pairBase h (-(Real.sqrt 3 / 3)) 0 (Real.sqrt 3 / 3)))
      (-deriv a.potential 3 * 0) 0 :=
    hasDerivAt_potential_sub' hpot b3 pairBase_negSqrt_sqrt
  have dc : HasDerivAt (fun _ : ℝ =>
      a.potential (4 - northBase 1 0) + a.potential (4 - northBase (-1) 0) +
      a.potential (4 - northBase 0 (Real.sqrt 3 / 3)) +
      a.potential (4 - pairBase 1 0 (-1) 0) + a.potential (4 - pairBase 1 0 0 (Real.sqrt 3 / 3)) +
      a.potential (4 - pairBase (-1) 0 0 (Real.sqrt 3 / 3))) 0 0 := hasDerivAt_const _ _
  have hD : HasDerivAt
      (fun h : ℝ =>
        a.potential (4 - northBase h (-(Real.sqrt 3 / 3))) +
        a.potential (4 - pairBase 1 0 h (-(Real.sqrt 3 / 3))) +
        a.potential (4 - pairBase h (-(Real.sqrt 3 / 3)) (-1) 0) +
        a.potential (4 - pairBase h (-(Real.sqrt 3 / 3)) 0 (Real.sqrt 3 / 3)) +
        (a.potential (4 - northBase 1 0) + a.potential (4 - northBase (-1) 0) +
          a.potential (4 - northBase 0 (Real.sqrt 3 / 3)) +
          a.potential (4 - pairBase 1 0 (-1) 0) +
          a.potential (4 - pairBase 1 0 0 (Real.sqrt 3 / 3)) +
          a.potential (4 - pairBase (-1) 0 0 (Real.sqrt 3 / 3))))
      (-deriv a.potential 3 * 0 + -deriv a.potential 2 * 3 + -deriv a.potential 2 * -3 +
        -deriv a.potential 3 * 0 + 0) 0 :=
    ((((dn.add d1).add d2).add d3).add dc)
  exact stationary_of_line a 1 (energy_line_1 a) hD (by ring)

/-! ### Coordinate 2: the point `(0, -√3/3)` moves to `(0, -√3/3 + h)` -/

theorem energy_line_2 (a : LocalPotential) :
    (fun h : ℝ => localEnergy a (tbpCenter + h • coordDirection 2)) =
    fun h : ℝ =>
      a.potential (4 - northBase 0 (-(Real.sqrt 3 / 3) + h)) +
      a.potential (4 - pairBase 1 0 0 (-(Real.sqrt 3 / 3) + h)) +
      a.potential (4 - pairBase 0 (-(Real.sqrt 3 / 3) + h) (-1) 0) +
      a.potential (4 - pairBase 0 (-(Real.sqrt 3 / 3) + h) 0 (Real.sqrt 3 / 3)) +
      (a.potential (4 - northBase 1 0) + a.potential (4 - northBase (-1) 0) +
        a.potential (4 - northBase 0 (Real.sqrt 3 / 3)) +
        a.potential (4 - pairBase 1 0 (-1) 0) + a.potential (4 - pairBase 1 0 0 (Real.sqrt 3 / 3)) +
        a.potential (4 - pairBase (-1) 0 0 (Real.sqrt 3 / 3))) := by
  funext h
  rw [localEnergy_eq_rationalEnergy]
  simp only [rationalEnergy, Fin.sum_univ_castSucc, Fin.sum_univ_zero]
  norm_num [fromCoordinates, tbpCenter, coordDirection, PiLp.toLp_apply, PiLp.add_apply,
    PiLp.smul_apply, PiLp.toLp_single, PiLp.single_apply]
  ring

theorem stationary_coord_2 (a : LocalPotential) :
    mixedPartial (fun _ : Fin 1 => (2 : Fin 7)) (localEnergy a) tbpCenter = 0 := by
  have hpot : Differentiable ℝ a.potential := differentiable_potential a
  have bn : HasDerivAt (fun h : ℝ => northBase 0 (-(Real.sqrt 3 / 3) + h))
      (-(3 * Real.sqrt 3 / 2)) 0 :=
    (hasDerivAt_northBase hasDerivAt_const_zero hasDerivAt_negSqrt_add).congr_deriv
      (by simp only [add_zero, sq_negSqrt]; ring)
  have dn : HasDerivAt (fun h : ℝ => a.potential (4 - northBase 0 (-(Real.sqrt 3 / 3) + h)))
      (-deriv a.potential 3 * -(3 * Real.sqrt 3 / 2)) 0 :=
    hasDerivAt_potential_sub' hpot bn northBase_negSqrt
  have b1 : HasDerivAt (fun h : ℝ => pairBase 1 0 0 (-(Real.sqrt 3 / 3) + h)) 0 0 :=
    (hasDerivAt_pairBase hasDerivAt_one hasDerivAt_const_zero hasDerivAt_const_zero
      hasDerivAt_negSqrt_add).congr_deriv (by simp only [add_zero, sq_negSqrt]; ring)
  have d1 : HasDerivAt (fun h : ℝ => a.potential (4 - pairBase 1 0 0 (-(Real.sqrt 3 / 3) + h)))
      (-deriv a.potential 2 * 0) 0 :=
    hasDerivAt_potential_sub' hpot b1 (by simp only [add_zero]; exact pairBase_h_negSqrt)
  have b2 : HasDerivAt (fun h : ℝ => pairBase 0 (-(Real.sqrt 3 / 3) + h) (-1) 0) 0 0 :=
    (hasDerivAt_pairBase hasDerivAt_const_zero hasDerivAt_negSqrt_add hasDerivAt_negOne
      hasDerivAt_const_zero).congr_deriv (by simp only [add_zero, sq_negSqrt]; ring)
  have d2 : HasDerivAt (fun h : ℝ => a.potential (4 - pairBase 0 (-(Real.sqrt 3 / 3) + h) (-1) 0))
      (-deriv a.potential 2 * 0) 0 :=
    hasDerivAt_potential_sub' hpot b2 (by simp only [add_zero]; exact pairBase_negSqrt_negOne)
  have b3 : HasDerivAt (fun h : ℝ => pairBase 0 (-(Real.sqrt 3 / 3) + h) 0 (Real.sqrt 3 / 3))
      (3 * Real.sqrt 3 / 2) 0 :=
    (hasDerivAt_pairBase hasDerivAt_const_zero hasDerivAt_negSqrt_add hasDerivAt_const_zero
      hasDerivAt_sqrt).congr_deriv
      (by simp only [add_zero, sq_negSqrt, sq_sqrt3_div3]; field_simp;
          nlinarith [sq_sqrt3, pow3_sqrt3])
  have d3 : HasDerivAt
      (fun h : ℝ => a.potential (4 - pairBase 0 (-(Real.sqrt 3 / 3) + h) 0 (Real.sqrt 3 / 3)))
      (-deriv a.potential 3 * (3 * Real.sqrt 3 / 2)) 0 :=
    hasDerivAt_potential_sub' hpot b3 (by simp only [add_zero]; exact pairBase_negSqrt_sqrt)
  have dc : HasDerivAt (fun _ : ℝ =>
      a.potential (4 - northBase 1 0) + a.potential (4 - northBase (-1) 0) +
      a.potential (4 - northBase 0 (Real.sqrt 3 / 3)) +
      a.potential (4 - pairBase 1 0 (-1) 0) + a.potential (4 - pairBase 1 0 0 (Real.sqrt 3 / 3)) +
      a.potential (4 - pairBase (-1) 0 0 (Real.sqrt 3 / 3))) 0 0 := hasDerivAt_const _ _
  have hD : HasDerivAt
      (fun h : ℝ =>
        a.potential (4 - northBase 0 (-(Real.sqrt 3 / 3) + h)) +
        a.potential (4 - pairBase 1 0 0 (-(Real.sqrt 3 / 3) + h)) +
        a.potential (4 - pairBase 0 (-(Real.sqrt 3 / 3) + h) (-1) 0) +
        a.potential (4 - pairBase 0 (-(Real.sqrt 3 / 3) + h) 0 (Real.sqrt 3 / 3)) +
        (a.potential (4 - northBase 1 0) + a.potential (4 - northBase (-1) 0) +
          a.potential (4 - northBase 0 (Real.sqrt 3 / 3)) +
          a.potential (4 - pairBase 1 0 (-1) 0) +
          a.potential (4 - pairBase 1 0 0 (Real.sqrt 3 / 3)) +
          a.potential (4 - pairBase (-1) 0 0 (Real.sqrt 3 / 3))))
      (-deriv a.potential 3 * -(3 * Real.sqrt 3 / 2) + -deriv a.potential 2 * 0 +
        -deriv a.potential 2 * 0 + -deriv a.potential 3 * (3 * Real.sqrt 3 / 2) + 0) 0 :=
    ((((dn.add d1).add d2).add d3).add dc)
  exact stationary_of_line a 2 (energy_line_2 a) hD (by ring)

/-! ### Coordinate 3: the point `(-1, 0)` moves to `(-1 + h, 0)` -/

theorem energy_line_3 (a : LocalPotential) :
    (fun h : ℝ => localEnergy a (tbpCenter + h • coordDirection 3)) =
    fun h : ℝ =>
      a.potential (4 - northBase (-1 + h) 0) +
      a.potential (4 - pairBase 1 0 (-1 + h) 0) +
      a.potential (4 - pairBase 0 (-(Real.sqrt 3 / 3)) (-1 + h) 0) +
      a.potential (4 - pairBase (-1 + h) 0 0 (Real.sqrt 3 / 3)) +
      (a.potential (4 - northBase 1 0) + a.potential (4 - northBase 0 (-(Real.sqrt 3 / 3))) +
        a.potential (4 - northBase 0 (Real.sqrt 3 / 3)) +
        a.potential (4 - pairBase 1 0 0 (-(Real.sqrt 3 / 3))) +
        a.potential (4 - pairBase 1 0 0 (Real.sqrt 3 / 3)) +
        a.potential (4 - pairBase 0 (-(Real.sqrt 3 / 3)) 0 (Real.sqrt 3 / 3))) := by
  funext h
  rw [localEnergy_eq_rationalEnergy]
  simp only [rationalEnergy, Fin.sum_univ_castSucc, Fin.sum_univ_zero]
  norm_num [fromCoordinates, tbpCenter, coordDirection, PiLp.toLp_apply, PiLp.add_apply,
    PiLp.smul_apply, PiLp.toLp_single, PiLp.single_apply]
  ring

theorem stationary_coord_3 (a : LocalPotential) :
    mixedPartial (fun _ : Fin 1 => (3 : Fin 7)) (localEnergy a) tbpCenter = 0 := by
  have hpot : Differentiable ℝ a.potential := differentiable_potential a
  have bn : HasDerivAt (fun h : ℝ => northBase (-1 + h) 0) (-2) 0 :=
    (hasDerivAt_northBase hasDerivAt_negOne_add hasDerivAt_const_zero).congr_deriv (by norm_num)
  have dn : HasDerivAt (fun h : ℝ => a.potential (4 - northBase (-1 + h) 0))
      (-deriv a.potential 2 * -2) 0 :=
    hasDerivAt_potential_sub' hpot bn northBase_negOne
  have b1 : HasDerivAt (fun h : ℝ => pairBase 1 0 (-1 + h) 0) 0 0 :=
    (hasDerivAt_pairBase hasDerivAt_one hasDerivAt_const_zero hasDerivAt_negOne_add
      hasDerivAt_const_zero).congr_deriv (by ring)
  have d1 : HasDerivAt (fun h : ℝ => a.potential (4 - pairBase 1 0 (-1 + h) 0))
      (-deriv a.potential 4 * 0) 0 :=
    hasDerivAt_potential_sub' hpot b1 (by simp only [add_zero]; exact pairBase_h_negOne)
  have b2 : HasDerivAt (fun h : ℝ => pairBase 0 (-(Real.sqrt 3 / 3)) (-1 + h) 0) 1 0 :=
    (hasDerivAt_pairBase hasDerivAt_const_zero hasDerivAt_negSqrt hasDerivAt_negOne_add
      hasDerivAt_const_zero).congr_deriv (by simp only [add_zero, sq_negSqrt]; ring)
  have d2 : HasDerivAt (fun h : ℝ => a.potential (4 - pairBase 0 (-(Real.sqrt 3 / 3)) (-1 + h) 0))
      (-deriv a.potential 2 * 1) 0 :=
    hasDerivAt_potential_sub' hpot b2 (by simp only [add_zero]; exact pairBase_negSqrt_negOne)
  have b3 : HasDerivAt (fun h : ℝ => pairBase (-1 + h) 0 0 (Real.sqrt 3 / 3)) 1 0 :=
    (hasDerivAt_pairBase hasDerivAt_negOne_add hasDerivAt_const_zero hasDerivAt_const_zero
      hasDerivAt_sqrt).congr_deriv (by simp only [sq_sqrt3_div3]; ring)
  have d3 : HasDerivAt (fun h : ℝ => a.potential (4 - pairBase (-1 + h) 0 0 (Real.sqrt 3 / 3)))
      (-deriv a.potential 2 * 1) 0 :=
    hasDerivAt_potential_sub' hpot b3 (by simp only [add_zero]; exact pairBase_negOne_sqrt)
  have dc : HasDerivAt (fun _ : ℝ =>
      a.potential (4 - northBase 1 0) + a.potential (4 - northBase 0 (-(Real.sqrt 3 / 3))) +
      a.potential (4 - northBase 0 (Real.sqrt 3 / 3)) +
      a.potential (4 - pairBase 1 0 0 (-(Real.sqrt 3 / 3))) +
      a.potential (4 - pairBase 1 0 0 (Real.sqrt 3 / 3)) +
      a.potential (4 - pairBase 0 (-(Real.sqrt 3 / 3)) 0 (Real.sqrt 3 / 3))) 0 0 :=
    hasDerivAt_const _ _
  have hD : HasDerivAt
      (fun h : ℝ =>
        a.potential (4 - northBase (-1 + h) 0) +
        a.potential (4 - pairBase 1 0 (-1 + h) 0) +
        a.potential (4 - pairBase 0 (-(Real.sqrt 3 / 3)) (-1 + h) 0) +
        a.potential (4 - pairBase (-1 + h) 0 0 (Real.sqrt 3 / 3)) +
        (a.potential (4 - northBase 1 0) + a.potential (4 - northBase 0 (-(Real.sqrt 3 / 3))) +
          a.potential (4 - northBase 0 (Real.sqrt 3 / 3)) +
          a.potential (4 - pairBase 1 0 0 (-(Real.sqrt 3 / 3))) +
          a.potential (4 - pairBase 1 0 0 (Real.sqrt 3 / 3)) +
          a.potential (4 - pairBase 0 (-(Real.sqrt 3 / 3)) 0 (Real.sqrt 3 / 3))))
      (-deriv a.potential 2 * -2 + -deriv a.potential 4 * 0 + -deriv a.potential 2 * 1 +
        -deriv a.potential 2 * 1 + 0) 0 :=
    ((((dn.add d1).add d2).add d3).add dc)
  exact stationary_of_line a 3 (energy_line_3 a) hD (by ring)

/-! ### Coordinate 4: the point `(-1, 0)` moves to `(-1, h)` -/

theorem energy_line_4 (a : LocalPotential) :
    (fun h : ℝ => localEnergy a (tbpCenter + h • coordDirection 4)) =
    fun h : ℝ =>
      a.potential (4 - northBase (-1) h) +
      a.potential (4 - pairBase 1 0 (-1) h) +
      a.potential (4 - pairBase 0 (-(Real.sqrt 3 / 3)) (-1) h) +
      a.potential (4 - pairBase (-1) h 0 (Real.sqrt 3 / 3)) +
      (a.potential (4 - northBase 1 0) + a.potential (4 - northBase 0 (-(Real.sqrt 3 / 3))) +
        a.potential (4 - northBase 0 (Real.sqrt 3 / 3)) +
        a.potential (4 - pairBase 1 0 0 (-(Real.sqrt 3 / 3))) +
        a.potential (4 - pairBase 1 0 0 (Real.sqrt 3 / 3)) +
        a.potential (4 - pairBase 0 (-(Real.sqrt 3 / 3)) 0 (Real.sqrt 3 / 3))) := by
  funext h
  rw [localEnergy_eq_rationalEnergy]
  simp only [rationalEnergy, Fin.sum_univ_castSucc, Fin.sum_univ_zero]
  norm_num [fromCoordinates, tbpCenter, coordDirection, PiLp.toLp_apply, PiLp.add_apply,
    PiLp.smul_apply, PiLp.toLp_single, PiLp.single_apply]
  ring

theorem stationary_coord_4 (a : LocalPotential) :
    mixedPartial (fun _ : Fin 1 => (4 : Fin 7)) (localEnergy a) tbpCenter = 0 := by
  have hpot : Differentiable ℝ a.potential := differentiable_potential a
  have bn : HasDerivAt (fun h : ℝ => northBase (-1) h) 0 0 :=
    (hasDerivAt_northBase hasDerivAt_negOne hasDerivAt_id_zero).congr_deriv (by norm_num)
  have dn : HasDerivAt (fun h : ℝ => a.potential (4 - northBase (-1) h))
      (-deriv a.potential 2 * 0) 0 :=
    hasDerivAt_potential_sub' hpot bn northBase_negOne_h
  have b1 : HasDerivAt (fun h : ℝ => pairBase 1 0 (-1) h) 0 0 :=
    (hasDerivAt_pairBase hasDerivAt_one hasDerivAt_const_zero hasDerivAt_negOne
      hasDerivAt_id_zero).congr_deriv (by ring)
  have d1 : HasDerivAt (fun h : ℝ => a.potential (4 - pairBase 1 0 (-1) h))
      (-deriv a.potential 4 * 0) 0 :=
    hasDerivAt_potential_sub' hpot b1 pairBase_h_negOne
  have b2 : HasDerivAt (fun h : ℝ => pairBase 0 (-(Real.sqrt 3 / 3)) (-1) h) (-Real.sqrt 3) 0 :=
    (hasDerivAt_pairBase hasDerivAt_const_zero hasDerivAt_negSqrt hasDerivAt_negOne
      hasDerivAt_id_zero).congr_deriv (by simp only [sq_negSqrt]; ring)
  have d2 : HasDerivAt (fun h : ℝ => a.potential (4 - pairBase 0 (-(Real.sqrt 3 / 3)) (-1) h))
      (-deriv a.potential 2 * -Real.sqrt 3) 0 :=
    hasDerivAt_potential_sub' hpot b2 pairBase_negSqrt_negOne
  have b3 : HasDerivAt (fun h : ℝ => pairBase (-1) h 0 (Real.sqrt 3 / 3)) (Real.sqrt 3) 0 :=
    (hasDerivAt_pairBase hasDerivAt_negOne hasDerivAt_id_zero hasDerivAt_const_zero
      hasDerivAt_sqrt).congr_deriv (by simp only [sq_sqrt3_div3]; ring)
  have d3 : HasDerivAt (fun h : ℝ => a.potential (4 - pairBase (-1) h 0 (Real.sqrt 3 / 3)))
      (-deriv a.potential 2 * Real.sqrt 3) 0 :=
    hasDerivAt_potential_sub' hpot b3 pairBase_negOne_sqrt
  have dc : HasDerivAt (fun _ : ℝ =>
      a.potential (4 - northBase 1 0) + a.potential (4 - northBase 0 (-(Real.sqrt 3 / 3))) +
      a.potential (4 - northBase 0 (Real.sqrt 3 / 3)) +
      a.potential (4 - pairBase 1 0 0 (-(Real.sqrt 3 / 3))) +
      a.potential (4 - pairBase 1 0 0 (Real.sqrt 3 / 3)) +
      a.potential (4 - pairBase 0 (-(Real.sqrt 3 / 3)) 0 (Real.sqrt 3 / 3))) 0 0 :=
    hasDerivAt_const _ _
  have hD : HasDerivAt
      (fun h : ℝ =>
        a.potential (4 - northBase (-1) h) +
        a.potential (4 - pairBase 1 0 (-1) h) +
        a.potential (4 - pairBase 0 (-(Real.sqrt 3 / 3)) (-1) h) +
        a.potential (4 - pairBase (-1) h 0 (Real.sqrt 3 / 3)) +
        (a.potential (4 - northBase 1 0) + a.potential (4 - northBase 0 (-(Real.sqrt 3 / 3))) +
          a.potential (4 - northBase 0 (Real.sqrt 3 / 3)) +
          a.potential (4 - pairBase 1 0 0 (-(Real.sqrt 3 / 3))) +
          a.potential (4 - pairBase 1 0 0 (Real.sqrt 3 / 3)) +
          a.potential (4 - pairBase 0 (-(Real.sqrt 3 / 3)) 0 (Real.sqrt 3 / 3))))
      (-deriv a.potential 2 * 0 + -deriv a.potential 4 * 0 + -deriv a.potential 2 * -Real.sqrt 3 +
        -deriv a.potential 2 * Real.sqrt 3 + 0) 0 :=
    ((((dn.add d1).add d2).add d3).add dc)
  exact stationary_of_line a 4 (energy_line_4 a) hD (by ring)

/-! ### Coordinate 5: the point `(0, √3/3)` moves to `(h, √3/3)` -/

theorem energy_line_5 (a : LocalPotential) :
    (fun h : ℝ => localEnergy a (tbpCenter + h • coordDirection 5)) =
    fun h : ℝ =>
      a.potential (4 - northBase h (Real.sqrt 3 / 3)) +
      a.potential (4 - pairBase 1 0 h (Real.sqrt 3 / 3)) +
      a.potential (4 - pairBase (-1) 0 h (Real.sqrt 3 / 3)) +
      a.potential (4 - pairBase 0 (-(Real.sqrt 3 / 3)) h (Real.sqrt 3 / 3)) +
      (a.potential (4 - northBase 1 0) + a.potential (4 - northBase 0 (-(Real.sqrt 3 / 3))) +
        a.potential (4 - northBase (-1) 0) +
        a.potential (4 - pairBase 1 0 0 (-(Real.sqrt 3 / 3))) +
        a.potential (4 - pairBase 1 0 (-1) 0) +
        a.potential (4 - pairBase 0 (-(Real.sqrt 3 / 3)) (-1) 0)) := by
  funext h
  rw [localEnergy_eq_rationalEnergy]
  simp only [rationalEnergy, Fin.sum_univ_castSucc, Fin.sum_univ_zero]
  norm_num [fromCoordinates, tbpCenter, coordDirection, PiLp.toLp_apply, PiLp.add_apply,
    PiLp.smul_apply, PiLp.toLp_single, PiLp.single_apply]
  ring

theorem stationary_coord_5 (a : LocalPotential) :
    mixedPartial (fun _ : Fin 1 => (5 : Fin 7)) (localEnergy a) tbpCenter = 0 := by
  have hpot : Differentiable ℝ a.potential := differentiable_potential a
  have bn : HasDerivAt (fun h : ℝ => northBase h (Real.sqrt 3 / 3)) 0 0 :=
    (hasDerivAt_northBase hasDerivAt_id_zero hasDerivAt_sqrt).congr_deriv (by ring)
  have dn : HasDerivAt (fun h : ℝ => a.potential (4 - northBase h (Real.sqrt 3 / 3)))
      (-deriv a.potential 3 * 0) 0 :=
    hasDerivAt_potential_sub' hpot bn northBase_h_sqrt
  have b1 : HasDerivAt (fun h : ℝ => pairBase 1 0 h (Real.sqrt 3 / 3)) 3 0 :=
    (hasDerivAt_pairBase hasDerivAt_one hasDerivAt_const_zero hasDerivAt_id_zero
      hasDerivAt_sqrt).congr_deriv (by simp only [sq_sqrt3_div3]; ring)
  have d1 : HasDerivAt (fun h : ℝ => a.potential (4 - pairBase 1 0 h (Real.sqrt 3 / 3)))
      (-deriv a.potential 2 * 3) 0 :=
    hasDerivAt_potential_sub' hpot b1 pairBase_h_sqrt
  have b2 : HasDerivAt (fun h : ℝ => pairBase (-1) 0 h (Real.sqrt 3 / 3)) (-3) 0 :=
    (hasDerivAt_pairBase hasDerivAt_negOne hasDerivAt_const_zero hasDerivAt_id_zero
      hasDerivAt_sqrt).congr_deriv (by simp only [sq_sqrt3_div3]; ring)
  have d2 : HasDerivAt (fun h : ℝ => a.potential (4 - pairBase (-1) 0 h (Real.sqrt 3 / 3)))
      (-deriv a.potential 2 * -3) 0 :=
    hasDerivAt_potential_sub' hpot b2 pairBase_negOne_sqrt
  have b3 : HasDerivAt (fun h : ℝ => pairBase 0 (-(Real.sqrt 3 / 3)) h (Real.sqrt 3 / 3)) 0 0 :=
    (hasDerivAt_pairBase hasDerivAt_const_zero hasDerivAt_negSqrt hasDerivAt_id_zero
      hasDerivAt_sqrt).congr_deriv (by ring)
  have d3 : HasDerivAt
      (fun h : ℝ => a.potential (4 - pairBase 0 (-(Real.sqrt 3 / 3)) h (Real.sqrt 3 / 3)))
      (-deriv a.potential 3 * 0) 0 :=
    hasDerivAt_potential_sub' hpot b3 pairBase_negSqrt_sqrt
  have dc : HasDerivAt (fun _ : ℝ =>
      a.potential (4 - northBase 1 0) + a.potential (4 - northBase 0 (-(Real.sqrt 3 / 3))) +
      a.potential (4 - northBase (-1) 0) +
      a.potential (4 - pairBase 1 0 0 (-(Real.sqrt 3 / 3))) +
      a.potential (4 - pairBase 1 0 (-1) 0) +
      a.potential (4 - pairBase 0 (-(Real.sqrt 3 / 3)) (-1) 0)) 0 0 := hasDerivAt_const _ _
  have hD : HasDerivAt
      (fun h : ℝ =>
        a.potential (4 - northBase h (Real.sqrt 3 / 3)) +
        a.potential (4 - pairBase 1 0 h (Real.sqrt 3 / 3)) +
        a.potential (4 - pairBase (-1) 0 h (Real.sqrt 3 / 3)) +
        a.potential (4 - pairBase 0 (-(Real.sqrt 3 / 3)) h (Real.sqrt 3 / 3)) +
        (a.potential (4 - northBase 1 0) + a.potential (4 - northBase 0 (-(Real.sqrt 3 / 3))) +
          a.potential (4 - northBase (-1) 0) +
          a.potential (4 - pairBase 1 0 0 (-(Real.sqrt 3 / 3))) +
          a.potential (4 - pairBase 1 0 (-1) 0) +
          a.potential (4 - pairBase 0 (-(Real.sqrt 3 / 3)) (-1) 0)))
      (-deriv a.potential 3 * 0 + -deriv a.potential 2 * 3 + -deriv a.potential 2 * -3 +
        -deriv a.potential 3 * 0 + 0) 0 :=
    ((((dn.add d1).add d2).add d3).add dc)
  exact stationary_of_line a 5 (energy_line_5 a) hD (by ring)

/-! ### Coordinate 6: the point `(0, √3/3)` moves to `(0, √3/3 + h)` -/

theorem energy_line_6 (a : LocalPotential) :
    (fun h : ℝ => localEnergy a (tbpCenter + h • coordDirection 6)) =
    fun h : ℝ =>
      a.potential (4 - northBase 0 (Real.sqrt 3 / 3 + h)) +
      a.potential (4 - pairBase 1 0 0 (Real.sqrt 3 / 3 + h)) +
      a.potential (4 - pairBase (-1) 0 0 (Real.sqrt 3 / 3 + h)) +
      a.potential (4 - pairBase 0 (-(Real.sqrt 3 / 3)) 0 (Real.sqrt 3 / 3 + h)) +
      (a.potential (4 - northBase 1 0) + a.potential (4 - northBase 0 (-(Real.sqrt 3 / 3))) +
        a.potential (4 - northBase (-1) 0) +
        a.potential (4 - pairBase 1 0 0 (-(Real.sqrt 3 / 3))) +
        a.potential (4 - pairBase 1 0 (-1) 0) +
        a.potential (4 - pairBase 0 (-(Real.sqrt 3 / 3)) (-1) 0)) := by
  funext h
  rw [localEnergy_eq_rationalEnergy]
  simp only [rationalEnergy, Fin.sum_univ_castSucc, Fin.sum_univ_zero]
  norm_num [fromCoordinates, tbpCenter, coordDirection, PiLp.toLp_apply, PiLp.add_apply,
    PiLp.smul_apply, PiLp.toLp_single, PiLp.single_apply]
  ring

theorem stationary_coord_6 (a : LocalPotential) :
    mixedPartial (fun _ : Fin 1 => (6 : Fin 7)) (localEnergy a) tbpCenter = 0 := by
  have hpot : Differentiable ℝ a.potential := differentiable_potential a
  have bn : HasDerivAt (fun h : ℝ => northBase 0 (Real.sqrt 3 / 3 + h)) (3 * Real.sqrt 3 / 2) 0 :=
    (hasDerivAt_northBase hasDerivAt_const_zero hasDerivAt_sqrt_add).congr_deriv
      (by simp only [add_zero, sq_sqrt3_div3]; ring)
  have dn : HasDerivAt (fun h : ℝ => a.potential (4 - northBase 0 (Real.sqrt 3 / 3 + h)))
      (-deriv a.potential 3 * (3 * Real.sqrt 3 / 2)) 0 :=
    hasDerivAt_potential_sub' hpot bn northBase_sqrt
  have b1 : HasDerivAt (fun h : ℝ => pairBase 1 0 0 (Real.sqrt 3 / 3 + h)) 0 0 :=
    (hasDerivAt_pairBase hasDerivAt_one hasDerivAt_const_zero hasDerivAt_const_zero
      hasDerivAt_sqrt_add).congr_deriv (by simp only [add_zero, sq_sqrt3_div3]; ring)
  have d1 : HasDerivAt (fun h : ℝ => a.potential (4 - pairBase 1 0 0 (Real.sqrt 3 / 3 + h)))
      (-deriv a.potential 2 * 0) 0 :=
    hasDerivAt_potential_sub' hpot b1 (by simp only [add_zero]; exact pairBase_h_sqrt)
  have b2 : HasDerivAt (fun h : ℝ => pairBase (-1) 0 0 (Real.sqrt 3 / 3 + h)) 0 0 :=
    (hasDerivAt_pairBase hasDerivAt_negOne hasDerivAt_const_zero hasDerivAt_const_zero
      hasDerivAt_sqrt_add).congr_deriv (by simp only [add_zero, sq_sqrt3_div3]; ring)
  have d2 : HasDerivAt (fun h : ℝ => a.potential (4 - pairBase (-1) 0 0 (Real.sqrt 3 / 3 + h)))
      (-deriv a.potential 2 * 0) 0 :=
    hasDerivAt_potential_sub' hpot b2 (by simp only [add_zero]; exact pairBase_negOne_sqrt)
  have b3 : HasDerivAt (fun h : ℝ => pairBase 0 (-(Real.sqrt 3 / 3)) 0 (Real.sqrt 3 / 3 + h))
      (-(3 * Real.sqrt 3 / 2)) 0 :=
    (hasDerivAt_pairBase hasDerivAt_const_zero hasDerivAt_negSqrt hasDerivAt_const_zero
      hasDerivAt_sqrt_add).congr_deriv
      (by simp only [add_zero, sq_negSqrt, sq_sqrt3_div3]; field_simp;
          nlinarith [sq_sqrt3, pow3_sqrt3])
  have d3 : HasDerivAt
      (fun h : ℝ => a.potential (4 - pairBase 0 (-(Real.sqrt 3 / 3)) 0 (Real.sqrt 3 / 3 + h)))
      (-deriv a.potential 3 * -(3 * Real.sqrt 3 / 2)) 0 :=
    hasDerivAt_potential_sub' hpot b3 (by simp only [add_zero]; exact pairBase_negSqrt_sqrt)
  have dc : HasDerivAt (fun _ : ℝ =>
      a.potential (4 - northBase 1 0) + a.potential (4 - northBase 0 (-(Real.sqrt 3 / 3))) +
      a.potential (4 - northBase (-1) 0) +
      a.potential (4 - pairBase 1 0 0 (-(Real.sqrt 3 / 3))) +
      a.potential (4 - pairBase 1 0 (-1) 0) +
      a.potential (4 - pairBase 0 (-(Real.sqrt 3 / 3)) (-1) 0)) 0 0 := hasDerivAt_const _ _
  have hD : HasDerivAt
      (fun h : ℝ =>
        a.potential (4 - northBase 0 (Real.sqrt 3 / 3 + h)) +
        a.potential (4 - pairBase 1 0 0 (Real.sqrt 3 / 3 + h)) +
        a.potential (4 - pairBase (-1) 0 0 (Real.sqrt 3 / 3 + h)) +
        a.potential (4 - pairBase 0 (-(Real.sqrt 3 / 3)) 0 (Real.sqrt 3 / 3 + h)) +
        (a.potential (4 - northBase 1 0) + a.potential (4 - northBase 0 (-(Real.sqrt 3 / 3))) +
          a.potential (4 - northBase (-1) 0) +
          a.potential (4 - pairBase 1 0 0 (-(Real.sqrt 3 / 3))) +
          a.potential (4 - pairBase 1 0 (-1) 0) +
          a.potential (4 - pairBase 0 (-(Real.sqrt 3 / 3)) (-1) 0)))
      (-deriv a.potential 3 * (3 * Real.sqrt 3 / 2) + -deriv a.potential 2 * 0 +
        -deriv a.potential 2 * 0 + -deriv a.potential 3 * -(3 * Real.sqrt 3 / 2) + 0) 0 :=
    ((((dn.add d1).add d2).add d3).add dc)
  exact stationary_of_line a 6 (energy_line_6 a) hD (by ring)

/-! ### The structure -/

/-- Equations (45)–(47), smoothness, and the stationary centre. -/
theorem proof : FivePointEnergy.TaskStatements.G2.G2_1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact localEnergy_eq_rationalEnergy
  · exact smooth_localEnergy
  · intro a i
    fin_cases i
    exacts [stationary_coord_0 a, stationary_coord_1 a, stationary_coord_2 a,
      stationary_coord_3 a, stationary_coord_4 a, stationary_coord_5 a, stationary_coord_6 a]

end FivePointEnergy.Tasks.G2.Task_G2_1

-- Local axiom audit (the project's `verify_task.py` repeats this on the delivered module).
#print axioms FivePointEnergy.Tasks.G2.Task_G2_1.proof
