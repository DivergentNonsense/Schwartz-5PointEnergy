module

public import FivePointEnergy.Tasks.G4.Task_G4_3.C31
import FivePointEnergy.Tasks.G4.Task_G4_5_Core

/-! The spatial part of Schwartz v4, Lemma 7.5 (C3). -/

@[expose] public section

noncomputable section

namespace FivePointEnergy.Tasks.G4.Task_G4_3.SpatialBounds

open FivePointEnergy FivePointEnergy.Contracts FivePointEnergy.TaskStatements.G4
open C31

private theorem opposite_bounds {x : ℝ} (hx : x ∈ broadInterval) :
    oppositeBase x ≤ 1 / 3 ∧ |oppositeD x| ≤ 1 / 2 ∧
      (3 + x ^ 4) / (8 * x ^ 4) ≤ 2 := by
  have hxPos := Task_G4_1.broadInterval_pos hx
  have h3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 43 / 64) hx.1 3
  have h4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 43 / 64) hx.1 4
  have hrec : 1 / (8 * x ^ 3) ≤ (1 : ℝ) / 2 :=
    (div_le_iff₀ (by positivity)).mpr (by norm_num at h3 ⊢; linarith)
  refine ⟨(Task_G4_5.oppositeBase_antitone (by norm_num) hx.1 hx.2).trans
    (by norm_num [oppositeBase]), abs_le.mpr ⟨?_, ?_⟩, ?_⟩
  · unfold oppositeD
    linarith
  · unfold oppositeD
    have h : 0 ≤ 1 / (8 * x ^ 3) := by positivity
    linarith [hx.2]
  · apply (div_le_iff₀ (by positivity)).mpr
    norm_num at h4
    linarith

private theorem cross_bounds {x y : ℝ} (hx : x ∈ broadInterval)
    (hy : y ∈ broadInterval) :
    crossBase x y ≤ 3 / 5 ∧ |crossDx x y| ≤ 1 / 3 ∧ crossDxx x y ≤ 1 / 2 := by
  let m : ℝ := 43 / 64
  let r : ℝ := x ^ 2 + y ^ 2
  have hm : 0 < m := by norm_num [m]
  have hxPos := Task_G4_1.broadInterval_pos hx
  have hyPos := Task_G4_1.broadInterval_pos hy
  have hr : 0 < r := by dsimp [r]; positivity
  have hx2 : m ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hm.le hx.1 2
  have hy2 : m ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hm.le hy.1 2
  have hy4 : m ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ hm.le hy.1 4
  have hx21 : x ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hxPos.le hx.2 2
  have hy21 : y ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hyPos.le hy.2 2
  have hy41 : y ^ 4 ≤ 1 := by simpa using pow_le_pow_left₀ hyPos.le hy.2 4
  refine ⟨?_, ?_, ?_⟩
  · change (1 + x ^ 2) * (1 + y ^ 2) / (4 * r) ≤ 3 / 5
    have hprod : (1 - x ^ 2) * (1 - y ^ 2) ≤ (1 - m ^ 2) * (1 - m ^ 2) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have hnum : (1 - m ^ 2) * (1 - m ^ 2) ≤ (2 / 5 : ℝ) * (2 * m ^ 2) := by
      norm_num [m]
    apply (div_le_iff₀ (by positivity)).mpr
    dsimp [r]
    have hnum' := hprod.trans hnum
    norm_num [m] at hnum' hx2 hy2
    nlinarith only [hnum', hx2, hy2]
  · have hsign : crossDx x y ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hxPos.le
        (sub_nonpos.mpr hy41)) (by positivity)
    rw [abs_of_nonpos hsign]
    change -(x * (y ^ 4 - 1) / (2 * r ^ 2)) ≤ 1 / 3
    rw [← neg_div]
    have hxy : m ^ 3 ≤ x * y ^ 2 := by
      calc
        m ^ 3 = m * m ^ 2 := by ring
        _ ≤ x * y ^ 2 := mul_le_mul hx.1 hy2 (by positivity) hxPos.le
    have hrat : 1 - m ^ 4 ≤ (8 / 3 : ℝ) * m ^ 3 := by norm_num [m]
    have hcoef : 1 - y ^ 4 ≤ (8 / 3 : ℝ) * (x * y ^ 2) := by
      norm_num [m] at hy4 hrat hxy
      nlinarith only [hy4, hrat, hxy]
    have hmul := mul_le_mul_of_nonneg_left hcoef hxPos.le
    apply (div_le_iff₀ (by positivity)).mpr
    dsimp [r]
    nlinarith only [hmul, sq_nonneg (x ^ 2 - y ^ 2)]
  · change (1 - y ^ 4) * (3 * x ^ 2 - y ^ 2) / (2 * r ^ 3) ≤ 1 / 2
    have hrat : (1 : ℝ) ≤ 5 * m ^ 4 := by norm_num [m]
    have hcoef : 1 - y ^ 4 ≤ 4 * y ^ 4 := by linarith only [hrat, hy4]
    have hdiff : 0 ≤ 3 * x ^ 2 - y ^ 2 := by
      have h : (1 : ℝ) ≤ 3 * m ^ 2 := by norm_num [m]
      linarith only [h, hx2, hy21]
    have hmul := mul_le_mul_of_nonneg_right hcoef hdiff
    have hfactor : 0 ≤ (x ^ 2 - y ^ 2) ^ 2 * (x ^ 2 + 5 * y ^ 2) := by positivity
    apply (div_le_iff₀ (by positivity)).mpr
    dsimp [r]
    nlinarith only [hmul, hfactor]

/-- Bound a single term by separate rational bounds on its two power factors. -/
private theorem second_le {p q d e P D E U V : ℝ}
    (hp : 1 ≤ p) (hpP : p ≤ P) (hq : 0 < q)
    (hd : |d| ≤ D) (he : e ≤ E) (hE : 0 ≤ E)
    (hU : q ^ (p - 2) ≤ U) (hV : q ^ (p - 1) ≤ V) :
    rpowSecond p q d e ≤ P * (P - 1) * U * D ^ 2 + P * V * E := by
  have hp0 : 0 ≤ p := by linarith
  have hp1 : 0 ≤ p - 1 := by linarith
  have hP0 : 0 ≤ P := hp0.trans hpP
  have hP1 : 0 ≤ P - 1 := sub_nonneg.mpr (hp.trans hpP)
  have hU0 := (Real.rpow_pos_of_pos hq (p - 2)).le.trans hU
  have hV0 := (Real.rpow_pos_of_pos hq (p - 1)).le.trans hV
  have hd2 : d ^ 2 ≤ D ^ 2 := by
    rw [← sq_abs d]
    exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  unfold rpowSecond
  apply add_le_add
  · gcongr
  · calc
      p * q ^ (p - 1) * e ≤ p * q ^ (p - 1) * E :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ ≤ P * V * E := by gcongr

private theorem power_le {p q Q : ℝ} {n : ℕ} {a : ℝ}
    (hq : 0 < q) (hQ : q ≤ Q) (hQ1 : Q ≤ 1) (ha : 0 ≤ a)
    (hn : (n : ℝ) + a ≤ p) :
    q ^ p ≤ Q ^ n * Q ^ a := by
  calc
    q ^ p ≤ q ^ ((n : ℝ) + a) :=
      Real.rpow_le_rpow_of_exponent_ge hq (hQ.trans hQ1) hn
    _ ≤ Q ^ ((n : ℝ) + a) := Real.rpow_le_rpow hq.le hQ (by positivity)
    _ = _ := by
      rw [Real.rpow_add (hq.trans_le hQ), Real.rpow_natCast]

private theorem low_power_le {p q Q S : ℝ} {n : ℕ}
    (hq : 0 < q) (hQ : q ≤ Q) (hQ1 : Q ≤ 1) (hS : 0 ≤ S) (hSq : Q ≤ S ^ 2)
    (hn : (n : ℝ) + 1 / 2 ≤ p) : q ^ p ≤ Q ^ n * S := by
  apply (power_le hq hQ hQ1 (by norm_num) hn).trans
  rw [← Real.sqrt_eq_rpow]
  have hQ0 := hq.le.trans hQ
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hS, hSq⟩) (by positivity)

private theorem high_power_le {p q Q : ℝ} {n : ℕ}
    (hq : 0 < q) (hQ : q ≤ Q) (hQ1 : Q ≤ 1) (hn : (n : ℝ) ≤ p) :
    q ^ p ≤ Q ^ n := by
  simpa using power_le hq hQ hQ1 (a := 0) le_rfl (by simpa using hn)

private theorem thetaXX_le {s x y : ℝ} (hs : s ∈ Set.Icc (13 : ℝ) 16)
    (hx : x ∈ broadInterval) (hy : y ∈ broadInterval) : thetaXX s x y ≤ 4 := by
  have hxPos := Task_G4_1.broadInterval_pos hx
  have hyPos := Task_G4_1.broadInterval_pos hy
  have ha := Task_G4_1.oppositeBase_pos hxPos
  have hb := Task_G4_1.poleBase_pos x
  have hc := Task_G4_1.crossBase_pos (y := y) hxPos
  obtain ⟨haQ, haD, haE⟩ := opposite_bounds hx
  obtain ⟨hcQ, hcD, hcE⟩ := cross_bounds hx hy
  have hbQ : poleBase x ≤ 1 / 2 :=
    (Task_G4_5.poleBase_mono hxPos hx.2).trans (by norm_num [poleBase])
  have hbD : |x / 2| ≤ 1 / 2 := by
    rw [abs_of_pos (by positivity)]
    linarith [hx.2]
  rw [thetaXX_eq (by linarith [hs.1]) hxPos hyPos]
  let p := s / 2
  change rpowSecond p _ _ _ + 2 * rpowSecond p _ _ _ + 4 * rpowSecond p _ _ _ ≤ 4
  have hp : 13 / 2 ≤ p := by dsimp [p]; linarith [hs.1]
  have hp8 : p ≤ 8 := by dsimp [p]; linarith [hs.2]
  have hp1 : 1 ≤ p := by linarith
  -- Splitting only the exponent keeps the coordinate estimates uniform on the closed box.
  by_cases hp7 : p ≤ 7
  · have hbound {q Q D E S d e : ℝ} (hq : 0 < q) (hQ : q ≤ Q) (hQ1 : Q ≤ 1)
        (hD : |d| ≤ D) (hE : e ≤ E) (hE0 : 0 ≤ E) (hS : 0 ≤ S) (hSq : Q ≤ S ^ 2) :
        rpowSecond p q d e ≤ 7 * (7 - 1) * (Q ^ 4 * S) * D ^ 2 +
          7 * (Q ^ 5 * S) * E :=
      second_le hp1 hp7 hq hD hE hE0
        (low_power_le (n := 4) hq hQ hQ1 hS hSq (by norm_num; linarith))
        (low_power_le (n := 5) hq hQ hQ1 hS hSq (by norm_num; linarith))
    have a := hbound ha haQ (by norm_num) haD haE (by norm_num)
      (S := 3 / 5) (by norm_num) (by norm_num)
    have b := hbound hb hbQ (by norm_num) hbD (le_refl (1 / 2 : ℝ)) (by norm_num)
      (S := 3 / 4) (by norm_num) (by norm_num)
    have c := hbound hc hcQ (by norm_num) hcD hcE (by norm_num)
      (S := 31 / 40) (by norm_num) (by norm_num)
    linarith only [a, b, c]
  · have hbound {q Q D E d e : ℝ} (hq : 0 < q) (hQ : q ≤ Q) (hQ1 : Q ≤ 1)
        (hD : |d| ≤ D) (hE : e ≤ E) (hE0 : 0 ≤ E) :
        rpowSecond p q d e ≤ 8 * (8 - 1) * Q ^ 5 * D ^ 2 + 8 * Q ^ 6 * E :=
      second_le hp1 hp8 hq hD hE hE0
        (high_power_le (n := 5) hq hQ hQ1 (by norm_num; linarith))
        (high_power_le (n := 6) hq hQ hQ1 (by norm_num; linarith))
    have a := hbound ha haQ (by norm_num) haD haE (by norm_num)
    have b := hbound hb hbQ (by norm_num) hbD (le_refl (1 / 2 : ℝ)) (by norm_num)
    have c := hbound hc hcQ (by norm_num) hcD hcE (by norm_num)
    linarith only [a, b, c]

/-- Both pure spatial second derivatives have absolute value at most four on the C3 box. -/
theorem proof :
    ∀ s ∈ Set.Icc (13 : ℝ) 16, ∀ x ∈ broadInterval, ∀ y ∈ broadInterval,
      |thetaXX s x y| ≤ 4 ∧ |thetaYY s x y| ≤ 4 := by
  intro s hs x hx y hy
  rw [abs_of_pos (thetaXX_pos hs hx hy), abs_of_pos (thetaYY_pos hs hx hy),
    thetaYY_eq_thetaXX (by linarith [hs.1]) (Task_G4_1.broadInterval_pos hx)
      (Task_G4_1.broadInterval_pos hy)]
  exact ⟨thetaXX_le hs hx hy, thetaXX_le hs hy hx⟩

end FivePointEnergy.Tasks.G4.Task_G4_3.SpatialBounds
