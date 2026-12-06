module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace FivePointEnergy.Tasks.G6.FrameDeterminant

open scoped Matrix InnerProductSpace

noncomputable section

abbrev Triple := Fin 3 → ℝ

private theorem dot_decompose (e u q r : Triple)
    (he : e ⬝ᵥ e = 1) (hu : u ⬝ᵥ u = 1) (heu : e ⬝ᵥ u = 0) :
    let v := e ⨯₃ u
    q ⬝ᵥ r = (q ⬝ᵥ e) * (r ⬝ᵥ e) + (q ⬝ᵥ u) * (r ⬝ᵥ u) +
      (q ⬝ᵥ v) * (r ⬝ᵥ v) := by
  let v := e ⨯₃ u
  have hue : u ⬝ᵥ e = 0 := (dotProduct_comm u e).trans heu
  have hvv : v ⬝ᵥ v = 1 := by
    change (e ⨯₃ u) ⬝ᵥ (e ⨯₃ u) = 1
    rw [cross_dot_cross, he, hu, heu, hue]
    norm_num
  have hve : v ⨯₃ e = u := by
    change (e ⨯₃ u) ⨯₃ e = u
    rw [cross_cross_eq_smul_sub_smul, he, hue, one_smul, zero_smul, sub_zero]
  have hvu : v ⨯₃ u = -e := by
    change (e ⨯₃ u) ⨯₃ u = -e
    rw [cross_cross_eq_smul_sub_smul, heu, hu, zero_smul, one_smul, zero_sub]
  have hq : q ⨯₃ v = (q ⬝ᵥ u) • e - (e ⬝ᵥ q) • u :=
    cross_cross_eq_smul_sub_smul' q e u
  have hvq : v ⨯₃ (q ⨯₃ v) = q - (q ⬝ᵥ v) • v := by
    rw [cross_cross_eq_smul_sub_smul', hvv, one_smul]
  have heq : q = (q ⬝ᵥ e) • e + (q ⬝ᵥ u) • u + (q ⬝ᵥ v) • v := by
    rw [hq, map_sub, map_smul, map_smul, hve, hvu, smul_neg, sub_neg_eq_add,
      ← dotProduct_comm q e] at hvq
    rw [add_comm ((q ⬝ᵥ u) • u)] at hvq
    exact (eq_sub_iff_add_eq.mp hvq).symm
  change q ⬝ᵥ r = _
  conv_lhs => rw [heq]
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_comm e r, dotProduct_comm u r, dotProduct_comm v r]

private def pairDet (e q r : Triple) : ℝ :=
  (q ⬝ᵥ q - (q ⬝ᵥ e)^2) * (r ⬝ᵥ r - (r ⬝ᵥ e)^2) -
    (q ⬝ᵥ r - (q ⬝ᵥ e) * (r ⬝ᵥ e))^2

private theorem pairDet_eq (e u q r : Triple)
    (he : e ⬝ᵥ e = 1) (hu : u ⬝ᵥ u = 1) (heu : e ⬝ᵥ u = 0) :
    let v := e ⨯₃ u
    pairDet e q r = ((q ⬝ᵥ u) * (r ⬝ᵥ v) - (r ⬝ᵥ u) * (q ⬝ᵥ v))^2 := by
  dsimp only [pairDet]
  rw [dot_decompose e u q q he hu heu, dot_decompose e u r r he hu heu,
    dot_decompose e u q r he hu heu]
  ring

def directionalSum (x y z u : Triple) : ℝ :=
  (x ⬝ᵥ u)^2 + (y ⬝ᵥ u)^2 + (z ⬝ᵥ u)^2

def projectedDet (e x y z : Triple) : ℝ :=
  pairDet e x y + pairDet e x z + pairDet e y z

theorem frame_of_determinant_unit (e u x y z : Triple) (f : ℝ)
    (he : e ⬝ᵥ e = 1) (hu : u ⬝ᵥ u = 1) (heu : e ⬝ᵥ u = 0)
    (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hz : z ⬝ᵥ z = 1)
    (hf : f ≤ 3/2) (hd : f * (3 - f) ≤ projectedDet e x y z) :
    f ≤ directionalSum x y z u := by
  let v := e ⨯₃ u
  let a := directionalSum x y z u
  let c := directionalSum x y z v
  have hdecomp : a + c + directionalSum x y z e = 3 := by
    have hx' := dot_decompose e u x x he hu heu
    have hy' := dot_decompose e u y y he hu heu
    have hz' := dot_decompose e u z z he hu heu
    change (x ⬝ᵥ x) = _ + _ + (x ⬝ᵥ v) * (x ⬝ᵥ v) at hx'
    change (y ⬝ᵥ y) = _ + _ + (y ⬝ᵥ v) * (y ⬝ᵥ v) at hy'
    change (z ⬝ᵥ z) = _ + _ + (z ⬝ᵥ v) * (z ⬝ᵥ v) at hz'
    dsimp only [a, c, directionalSum]
    nlinarith only [hx, hy, hz, hx', hy', hz']
  have ha : 0 ≤ a := by unfold a directionalSum; positivity
  have hsum : a + c ≤ 3 := by
    have he' : 0 ≤ directionalSum x y z e := by unfold directionalSum; positivity
    linarith only [hdecomp, he']
  have hdet : projectedDet e x y z ≤ a * c := by
    unfold projectedDet
    rw [pairDet_eq e u x y he hu heu, pairDet_eq e u x z he hu heu, pairDet_eq e u y z he hu heu]
    change ((x ⬝ᵥ u) * (y ⬝ᵥ v) - (y ⬝ᵥ u) * (x ⬝ᵥ v))^2 +
      ((x ⬝ᵥ u) * (z ⬝ᵥ v) - (z ⬝ᵥ u) * (x ⬝ᵥ v))^2 +
      ((y ⬝ᵥ u) * (z ⬝ᵥ v) - (z ⬝ᵥ u) * (y ⬝ᵥ v))^2 ≤ _
    dsimp only [a, c, directionalSum]
    nlinarith only [sq_nonneg ((x ⬝ᵥ u)*(x ⬝ᵥ v) + (y ⬝ᵥ u)*(y ⬝ᵥ v) + (z ⬝ᵥ u)*(z ⬝ᵥ v))]
  have hupp : a*c ≤ a*(3-a) := mul_le_mul_of_nonneg_left (by linarith only [hsum]) ha
  by_contra! h
  change a < f at h
  have hpos := mul_pos (sub_pos.mpr h) (show 0 < 3-f-a by linarith only [h, hf])
  have hin := (hd.trans hdet).trans hupp
  nlinarith only [hpos, hin]


theorem frame_of_determinant (e u x y z : Triple) (f : ℝ)
    (he : e ⬝ᵥ e = 1) (heu : e ⬝ᵥ u = 0)
    (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hz : z ⬝ᵥ z = 1)
    (hf : f ≤ 3/2) (hd : f * (3 - f) ≤ projectedDet e x y z) :
    f * (u ⬝ᵥ u) ≤ directionalSum x y z u := by
  by_cases h : u ⬝ᵥ u = 0
  · rw [h, mul_zero]
    unfold directionalSum
    positivity
  have hn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  let t : ℝ := Real.sqrt (u ⬝ᵥ u)
  have ht : t ≠ 0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne hn fun heq => h heq.symm)).ne'
  have hsq : t^2 = u ⬝ᵥ u := Real.sq_sqrt hn
  let w : Triple := t⁻¹ • u
  have hw : w ⬝ᵥ w = 1 := by
    simp only [w, dotProduct_smul, smul_dotProduct, smul_eq_mul, ← hsq]
    field_simp
  have hew : e ⬝ᵥ w = 0 := by simp [w, dotProduct_smul, heu]
  have hbound := frame_of_determinant_unit e w x y z f he hw hew hx hy hz hf hd
  have hscale : directionalSum x y z w * t^2 = directionalSum x y z u := by
    simp only [directionalSum, w, dotProduct_smul, smul_eq_mul]
    field_simp
  have hscaled := mul_le_mul_of_nonneg_right hbound (sq_nonneg t)
  rw [hscale, hsq] at hscaled
  exact hscaled

abbrev Space := EuclideanSpace ℝ (Fin 3)

private theorem dot_ofLp (x y : Space) :
    WithLp.ofLp x ⬝ᵥ WithLp.ofLp y = ⟪x, y⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

@[expose] def projectedPairDet (e x y : Space) : ℝ :=
  (‖x‖^2 - ⟪x, e⟫_ℝ^2) * (‖y‖^2 - ⟪y, e⟫_ℝ^2) -
    (⟪x, y⟫_ℝ - ⟪x, e⟫_ℝ * ⟪y, e⟫_ℝ)^2

private theorem projectedPairDet_eq (e x y : Space) :
    pairDet (WithLp.ofLp e) (WithLp.ofLp x) (WithLp.ofLp y) = projectedPairDet e x y := by
  simp only [pairDet, projectedPairDet, dot_ofLp, real_inner_self_eq_norm_sq]

theorem frame_of_determinant_euclidean (e u x y z : Space) (f : ℝ)
    (he : ‖e‖ = 1) (heu : ⟪e, u⟫_ℝ = 0)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hf : f ≤ 3/2) (hd : f * (3 - f) ≤ projectedPairDet e x y +
      projectedPairDet e x z + projectedPairDet e y z) :
    f * ‖u‖^2 ≤ ⟪x, u⟫_ℝ^2 + ⟪y, u⟫_ℝ^2 + ⟪z, u⟫_ℝ^2 := by
  have unit (q : Space) (hq : ‖q‖ = 1) : WithLp.ofLp q ⬝ᵥ WithLp.ofLp q = 1 := by
    simp [dot_ofLp, hq]
  have hd' : f * (3 - f) ≤ projectedDet (WithLp.ofLp e) (WithLp.ofLp x)
      (WithLp.ofLp y) (WithLp.ofLp z) := by
    simpa only [projectedDet, projectedPairDet_eq] using hd
  simpa only [dot_ofLp, real_inner_self_eq_norm_sq, directionalSum] using
    frame_of_determinant (WithLp.ofLp e) (WithLp.ofLp u) (WithLp.ofLp x) (WithLp.ofLp y)
      (WithLp.ofLp z) f (unit e he) (by simpa only [dot_ofLp] using heu)
      (unit x hx) (unit y hy) (unit z hz) hf hd'

end

end FivePointEnergy.Tasks.G6.FrameDeterminant
