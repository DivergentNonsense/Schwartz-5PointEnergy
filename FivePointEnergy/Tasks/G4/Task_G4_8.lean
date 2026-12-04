module

public import FivePointEnergy.TaskStatements.G4
import FivePointEnergy.Shared.PowerLogBounds
import FivePointEnergy.Tasks.G4.Task_G4_5_Core
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp

/-! # G4-8: the exponent second derivative in Schwartz's Lemma 7.5 -/

@[expose] public section

noncomputable section

namespace FivePointEnergy.Tasks.G4.Task_G4_8

open FivePointEnergy FivePointEnergy.Contracts FivePointEnergy.TaskStatements.G4
open FivePointEnergy.Tasks.G4.Task_G4_1
open FivePointEnergy.Tasks.G4.Task_G4_5
open Filter Set

/-- The second derivative of one Riesz term expressed using its chord length. -/
private def chordSecond (s d : ℝ) : ℝ := d ^ (-s) * Real.log d ^ 2

private theorem chordSecond_antitone_exponent {s t d : ℝ} (hd : 1 ≤ d) (hst : s ≤ t) :
    chordSecond t d ≤ chordSecond s d :=
  mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hd (neg_le_neg hst)) (sq_nonneg _)

private theorem hasDerivAt_chordSecond (s : ℝ) {d : ℝ} (hd : 0 < d) :
    HasDerivAt (chordSecond s)
      (d ^ (-s - 1) * Real.log d * (2 - s * Real.log d)) d := by
  have hpow := Real.hasDerivAt_rpow_const (p := -s) (Or.inl hd.ne')
  have hlog := (Real.hasDerivAt_log hd.ne').pow 2
  convert hpow.mul hlog using 1
  · rfl
  · have hshift : d ^ (-s) = d ^ (-s - 1) * d := by
      rw [Real.rpow_sub_one hd.ne']
      exact (div_mul_cancel₀ _ hd.ne').symm
    rw [hshift]
    simp only [Pi.pow_apply]
    field_simp
    ring

private theorem log_thirteen_tenths_ge : (3 / 13 : ℝ) ≤ Real.log (13 / 10) := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (13 / 10)⁻¹ by norm_num)
  rw [Real.log_inv] at h
  norm_num at h
  linarith

private theorem chordSecond_antitone_chord {s : ℝ} (hs : 13 ≤ s) :
    AntitoneOn (chordSecond s) (Ici (13 / 10 : ℝ)) := by
  have differentiable (d : ℝ) (hd : d ∈ Ici (13 / 10 : ℝ)) :
      DifferentiableAt ℝ (chordSecond s) d :=
    (hasDerivAt_chordSecond s (lt_of_lt_of_le (by norm_num) hd)).differentiableAt
  refine antitoneOn_of_deriv_nonpos (convex_Ici _) ?_ ?_ ?_
  · exact fun d hd => (differentiable d hd).continuousAt.continuousWithinAt
  · exact fun d hd => (differentiable d (interior_subset hd)).differentiableWithinAt
  · intro d hd
    have hmin : (13 / 10 : ℝ) ≤ d := interior_subset hd
    have hdpos : 0 < d := lt_of_lt_of_le (by norm_num) hmin
    have hlog := log_thirteen_tenths_ge.trans (Real.log_le_log (by norm_num) hmin)
    have hlog_nonneg : 0 ≤ Real.log d := le_trans (by norm_num) hlog
    have hprod : (13 : ℝ) * (3 / 13) ≤ s * Real.log d :=
      mul_le_mul hs hlog (by norm_num) (by linarith)
    rw [(hasDerivAt_chordSecond s hdpos).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (Real.rpow_nonneg hdpos.le _) hlog_nonneg) (by linarith)

private theorem endpoint_of_pow_bound {d k : ℝ} (hd : 0 < d) (hk : 0 < k)
    (h : k * Real.log d ^ 2 < d ^ (13 : ℕ)) :
    chordSecond 13 d < 1 / k := by
  unfold chordSecond
  rw [Real.rpow_neg hd.le, show (13 : ℝ) = ((13 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, inv_mul_eq_div]
  exact (div_lt_div_iff₀ (pow_pos hd _) hk).mpr (by simpa [mul_comm] using h)

private theorem endpoint_thirteen_tenths : chordSecond 13 (13 / 10) < 1 / 440 := by
  have enclosure := logCheck_sound (x := 13/10) (n := 16) (lo := 0)
    (hi := 2623643/10000000) (by decide +kernel)
  have hlog : Real.log (13 / 10 : ℝ) ≤ 2623643 / 10000000 := by
    simpa using enclosure.2
  have hsq := pow_le_pow_left₀ (Real.log_nonneg (by norm_num)) hlog 2
  apply endpoint_of_pow_bound (by norm_num) (by norm_num)
  calc
    440 * Real.log (13 / 10) ^ 2 ≤ 440 * (2623643 / 10000000 : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ < (13 / 10 : ℝ) ^ (13 : ℕ) := by norm_num

private theorem sqrt_endpoint {m k B : ℝ} (hm : 1 ≤ m) (hk : 0 < k)
    (hlog : Real.log m ≤ B) (hcert : (k * (B / 2) ^ 2) ^ 2 < m ^ (13 : ℕ)) :
    chordSecond 13 (√m) < 1 / k := by
  have hmpos : 0 < m := zero_lt_one.trans_le hm
  have hd : 0 < √m := Real.sqrt_pos.2 hmpos
  have hnonneg : 0 ≤ Real.log (√m) := by
    rw [Real.log_sqrt hmpos.le]
    exact div_nonneg (Real.log_nonneg hm) (by norm_num)
  have hupper : Real.log (√m) ≤ B / 2 := by
    rw [Real.log_sqrt hmpos.le]
    exact div_le_div_of_nonneg_right hlog (by norm_num)
  have hpow : (√m ^ (13 : ℕ)) ^ 2 = m ^ (13 : ℕ) := by
    rw [← pow_mul, show (13 * 2 : ℕ) = 2 * 13 by decide, pow_mul, Real.sq_sqrt hmpos.le]
  rw [← hpow] at hcert
  apply endpoint_of_pow_bound hd hk
  calc
    k * Real.log (√m) ^ 2 ≤ k * (B / 2) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnonneg hupper 2) hk.le
    _ < √m ^ (13 : ℕ) :=
      (sq_lt_sq₀ (mul_nonneg hk.le (sq_nonneg _)) (pow_nonneg hd.le _)).mp hcert

private theorem endpoint_sqrt_two : chordSecond 13 (√2) < 1 / 753 := by
  have enclosure := logCheck_sound (x := 2) (n := 16) (lo := 0)
    (hi := 69315/100000) (by decide +kernel)
  exact sqrt_endpoint (B := 69315 / 100000) (by norm_num) (by norm_num)
    (by simpa using enclosure.2) (by norm_num)

private theorem endpoint_sqrt_three : chordSecond 13 (√3) < 1 / 4184 := by
  have enclosure := logCheck_sound (x := 3) (n := 16) (lo := 0)
    (hi := 109862/100000) (by decide +kernel)
  exact sqrt_endpoint (B := 109862 / 100000) (by norm_num) (by norm_num)
    (by simpa using enclosure.2) (by norm_num)

/-- The second derivative in the inverse squared chord coordinate used by G4-1. -/
private def baseSecond (s q : ℝ) : ℝ := q ^ (s / 2) * (1 / 2 * Real.log q) ^ 2

private theorem baseSecond_nonneg (s : ℝ) {q : ℝ} (hq : 0 < q) :
    0 ≤ baseSecond s q :=
  mul_nonneg (Real.rpow_nonneg hq.le _) (sq_nonneg _)

private theorem baseSecond_eq_chordSecond (s : ℝ) {q : ℝ} (hq : 0 < q) :
    baseSecond s q = chordSecond s (√q⁻¹) := by
  let d := √q⁻¹
  have hd : 0 < d := Real.sqrt_pos.2 (inv_pos.mpr hq)
  have hd_sq : d ^ 2 = q⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hq.le)
  have hq_eq : q = (d ^ 2)⁻¹ := by rw [hd_sq, inv_inv]
  have hpow : (d ^ 2)⁻¹ ^ (s / 2) = d ^ (-s) := by
    rw [Real.inv_rpow (sq_nonneg d), ← Real.rpow_natCast,
      ← Real.rpow_mul hd.le, ← Real.rpow_neg hd.le]
    congr 1
    ring
  have hlog : Real.log ((d ^ 2)⁻¹) = -(2 * Real.log d) := by
    rw [Real.log_inv, Real.log_pow]
    norm_num
  change baseSecond s q = chordSecond s d
  unfold baseSecond chordSecond
  rw [hq_eq, hpow, hlog]
  ring

private theorem baseSecond_lt {s q d limit : ℝ} (hs : 13 ≤ s) (hq : 0 < q)
    (hd : (13 / 10 : ℝ) ≤ d) (hbase : q * d ^ 2 ≤ 1)
    (hend : chordSecond 13 d < limit) :
    baseSecond s q < limit := by
  have hd_nonneg : 0 ≤ d := le_trans (by norm_num) hd
  have hd_le : d ≤ √q⁻¹ := by
    rw [Real.le_sqrt hd_nonneg (inv_nonneg.mpr hq.le), ← one_div]
    exact (le_div_iff₀ hq).mpr (by simpa [mul_comm] using hbase)
  rw [baseSecond_eq_chordSecond s hq]
  have hd_one : 1 ≤ √q⁻¹ := le_trans (by norm_num) (hd.trans hd_le)
  exact (chordSecond_antitone_exponent hd_one hs).trans_lt
    ((chordSecond_antitone_chord (by norm_num : (13 : ℝ) ≤ 13)
      hd (hd.trans hd_le) hd_le).trans_lt hend)

private theorem baseSecond_lt_cross {s q : ℝ} (hs : 13 ≤ s) (hq : 0 < q)
    (h : q ≤ 100 / 169) : baseSecond s q < 1 / 440 :=
  baseSecond_lt hs hq (by norm_num) (by nlinarith only [h]) endpoint_thirteen_tenths

private theorem thirteen_tenths_le_sqrt {m : ℝ} (hm : 2 ≤ m) : (13 / 10 : ℝ) ≤ √m := by
  rw [Real.le_sqrt (by norm_num) (by linarith)]
  linarith

private theorem baseSecond_lt_pole {s q : ℝ} (hs : 13 ≤ s) (hq : 0 < q)
    (h : q ≤ 1 / 2) : baseSecond s q < 1 / 753 :=
  baseSecond_lt hs hq (thirteen_tenths_le_sqrt le_rfl)
    (by rw [Real.sq_sqrt (by norm_num)]; linarith) endpoint_sqrt_two

private theorem baseSecond_lt_opposite {s q : ℝ} (hs : 13 ≤ s) (hq : 0 < q)
    (h : q ≤ 1 / 3) : baseSecond s q < 1 / 4184 :=
  baseSecond_lt hs hq (thirteen_tenths_le_sqrt (by norm_num))
    (by rw [Real.sq_sqrt (by norm_num)]; linarith) endpoint_sqrt_three

private theorem oppositeBase_le_third {x : ℝ} (hx : x ∈ broadInterval) :
    oppositeBase x ≤ 1 / 3 := by
  exact (oppositeBase_antitone (by norm_num) hx.1 hx.2).trans
    (by norm_num [oppositeBase])

private theorem poleBase_le_half {x : ℝ} (hx : x ∈ broadInterval) :
    poleBase x ≤ 1 / 2 :=
  (poleBase_mono (broadInterval_pos hx) hx.2).trans (by norm_num [poleBase])

private theorem crossBase_antitone_left {x z y : ℝ} (hx : 0 < x) (hxz : x ≤ z)
    (hy : 0 ≤ y) (hy_one : y ≤ 1) :
    crossBase z y ≤ crossBase x y := by
  have hz := hx.trans_le hxz
  have hsq := pow_le_pow_left₀ hx.le hxz 2
  have hy_sq : y ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hy hy_one 2
  unfold crossBase
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hprod : 0 ≤ 4 * (1 + y ^ 2) * (z ^ 2 - x ^ 2) * (1 - y ^ 2) :=
    mul_nonneg
      (mul_nonneg (by positivity) (sub_nonneg.mpr hsq)) (sub_nonneg.mpr hy_sq)
  linarith only [hprod, show
    4 * (1 + y ^ 2) * (z ^ 2 - x ^ 2) * (1 - y ^ 2) =
      (1 + x ^ 2) * (1 + y ^ 2) * (4 * (z ^ 2 + y ^ 2)) -
      (1 + z ^ 2) * (1 + y ^ 2) * (4 * (x ^ 2 + y ^ 2)) by ring]

private theorem crossBase_le {x y : ℝ} (hx : x ∈ broadInterval) (hy : y ∈ broadInterval) :
    crossBase x y ≤ 100 / 169 := by
  calc
    crossBase x y ≤ crossBase (43 / 64) y :=
      crossBase_antitone_left (by norm_num) hx.1 (broadInterval_pos hy).le hy.2
    _ = crossBase y (43 / 64) := crossBase_comm _ _
    _ ≤ crossBase (43 / 64) (43 / 64) :=
      crossBase_antitone_left (by norm_num) hy.1 (by norm_num) (by norm_num)
    _ ≤ 100 / 169 := by norm_num [crossBase]

private def axisTerms (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  f (oppositeBase x) + f (oppositeBase y) + 2 * f (poleBase x) + 2 * f (poleBase y) +
    4 * f (crossBase x y)

private def tbpTerms (f : ℝ → ℝ) : ℝ :=
  6 * f (1 / 2) + 3 * f (1 / 3) + f (1 / 4)

/-- Differentiate the two weighted sums without changing the multiplicity of any chord class. -/
private theorem hasDerivAt_termDifference {x y s : ℝ} (hx : 0 < x) (hy : 0 < y)
    {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (h : ∀ q, 0 < q → HasDerivAt (fun u ↦ f u q) (g q) s) :
    HasDerivAt (fun u ↦ axisTerms (f u) x y - tbpTerms (f u))
      (axisTerms g x y - tbpTerms g) s := by
  have hox := h _ (oppositeBase_pos hx)
  have hoy := h _ (oppositeBase_pos hy)
  have hpx := (h _ (poleBase_pos x)).const_mul 2
  have hpy := (h _ (poleBase_pos y)).const_mul 2
  have hcross := (h _ (crossBase_pos (y := y) hx)).const_mul 4
  have htwo := (h (1 / 2) (by norm_num)).const_mul 6
  have hthree := (h (1 / 3) (by norm_num)).const_mul 3
  have hfour := h (1 / 4) (by norm_num)
  exact ((((hox.add hoy).add hpx).add hpy).add hcross).sub ((htwo.add hthree).add hfour)

private def baseFirst (s q : ℝ) : ℝ := q ^ (s / 2) * (1 / 2 * Real.log q)

private theorem deriv_theta {s x y : ℝ} (hs : 0 < s) (hx : 0 < x) (hy : 0 < y) :
    deriv (fun u ↦ theta u x y) s =
      axisTerms (baseFirst s) x y - tbpTerms (baseFirst s) := by
  have hd := hasDerivAt_termDifference hx hy (s := s)
    (f := fun u q ↦ q ^ (u / 2)) (g := baseFirst s)
    (fun _ hq ↦ hasDerivAt_rpow_half hq)
  have heq : (fun u ↦ theta u x y) =ᶠ[nhds s]
      (fun u ↦ axisTerms (fun q ↦ q ^ (u / 2)) x y -
        tbpTerms (fun q ↦ q ^ (u / 2))) := by
    filter_upwards [Ioi_mem_nhds hs] with u hu
    rw [theta, axis_energy u x y hu hx hy, tbp_energy_riesz u hu]
    unfold axisTerms tbpTerms otherPairEnergy
    ring
  exact (hd.congr_of_eventuallyEq heq).deriv

private theorem thetaSS_eq {s x y : ℝ} (hs : 0 < s) (hx : 0 < x) (hy : 0 < y) :
    thetaSS s x y = axisTerms (baseSecond s) x y - tbpTerms (baseSecond s) := by
  have hd := hasDerivAt_termDifference hx hy (s := s) (f := baseFirst) (g := baseSecond s)
    (fun q hq ↦ by
      have h := (hasDerivAt_rpow_half (s := s) hq).mul_const (1 / 2 * Real.log q)
      simpa only [baseFirst, baseSecond, pow_two, mul_assoc] using h)
  have heq : (fun u ↦ deriv (fun v ↦ theta v x y) u) =ᶠ[nhds s]
      (fun u ↦ axisTerms (baseFirst u) x y - tbpTerms (baseFirst u)) := by
    filter_upwards [Ioi_mem_nhds hs] with u hu
    exact deriv_theta hu hx hy
  exact (hd.congr_of_eventuallyEq heq).deriv

/-- The absolute bound on the actual second derivative holds on the entire closed box. -/
theorem proof : G4_8 := by
  intro s hs x hx y hy
  have hxpos := broadInterval_pos hx
  have hypos := broadInterval_pos hy
  have hspos : 0 < s := lt_of_lt_of_le (by norm_num) hs.1
  rw [thetaSS_eq hspos hxpos hypos, abs_le]
  have hox := baseSecond_lt_opposite hs.1 (oppositeBase_pos hxpos) (oppositeBase_le_third hx)
  have hoy := baseSecond_lt_opposite hs.1 (oppositeBase_pos hypos) (oppositeBase_le_third hy)
  have hpx := baseSecond_lt_pole hs.1 (poleBase_pos x) (poleBase_le_half hx)
  have hpy := baseSecond_lt_pole hs.1 (poleBase_pos y) (poleBase_le_half hy)
  have hcross := baseSecond_lt_cross hs.1 (crossBase_pos hxpos) (crossBase_le hx hy)
  have htwo := baseSecond_lt_pole hs.1 (q := 1 / 2) (by norm_num) le_rfl
  have hthree := baseSecond_lt_opposite hs.1 (q := 1 / 3) (by norm_num) le_rfl
  have hfour := baseSecond_lt_opposite hs.1 (q := 1 / 4) (by norm_num) (by norm_num)
  have axis_nonneg : 0 ≤ axisTerms (baseSecond s) x y := by
    unfold axisTerms
    have := baseSecond_nonneg s (oppositeBase_pos hxpos)
    have := baseSecond_nonneg s (oppositeBase_pos hypos)
    have := baseSecond_nonneg s (poleBase_pos x)
    have := baseSecond_nonneg s (poleBase_pos y)
    have := baseSecond_nonneg s (crossBase_pos (y := y) hxpos)
    linarith
  have tbp_nonneg : 0 ≤ tbpTerms (baseSecond s) := by
    unfold tbpTerms
    have := baseSecond_nonneg s (q := 1 / 2) (by norm_num)
    have := baseSecond_nonneg s (q := 1 / 3) (by norm_num)
    have := baseSecond_nonneg s (q := 1 / 4) (by norm_num)
    linarith
  have axis_upper : axisTerms (baseSecond s) x y < 1 / 64 := by
    unfold axisTerms
    linarith only [hox, hoy, hpx, hpy, hcross]
  have tbp_upper : tbpTerms (baseSecond s) < 1 / 64 := by
    unfold tbpTerms
    linarith only [htwo, hthree, hfour]
  exact ⟨by linarith only [axis_nonneg, tbp_upper],
    by linarith only [tbp_nonneg, axis_upper]⟩

end FivePointEnergy.Tasks.G4.Task_G4_8
