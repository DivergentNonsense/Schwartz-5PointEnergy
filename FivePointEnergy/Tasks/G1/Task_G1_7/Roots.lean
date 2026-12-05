module

public import FivePointEnergy.TaskStatements.G1
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The integrating-factor argument for the four simple roots in G1-7. -/

public section

open Polynomial FivePointEnergy.TaskStatements.G1

namespace FivePointEnergy.Tasks.G1.Task_G1_7.Roots

private theorem derivative_zero_unique {β : Polynomial ℝ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 4, 0 < (β.derivative.derivative - β.derivative).eval t)
    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 4) (hb : b ∈ Set.Icc (0 : ℝ) 4)
    (hza : β.derivative.eval a = 0) (hzb : β.derivative.eval b = 0) : a = b := by
  let f (x : ℝ) := Real.exp (-x) * β.derivative.eval x
  have hf (x : ℝ) : HasDerivAt f
      (Real.exp (-x) * (β.derivative.derivative - β.derivative).eval x) x := by
    have hneg : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id x).neg
    convert hneg.exp.mul (β.derivative.hasDerivAt x) using 1
    simp only [eval_sub]
    ring
  have hmono : StrictMonoOn f (Set.Icc (0 : ℝ) 4) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 4) ?_ ?_
    · exact fun x _ => (hf x).continuousAt.continuousWithinAt
    · intro x hx
      rw [(hf x).deriv]
      exact mul_pos (Real.exp_pos _) (h x (interior_subset hx))
  exact hmono.injOn ha hb (by simp [f, hza, hzb])

private theorem rolle_polynomial {β : Polynomial ℝ} {a b : ℝ} (hab : a < b)
    (ha : β.eval a = 0) (hb : β.eval b = 0) :
    ∃ c ∈ Set.Ioo a b, β.derivative.eval c = 0 :=
  exists_hasDerivAt_eq_zero hab (fun x _ => (β.hasDerivAt x).continuousAt.continuousWithinAt)
    (ha.trans hb.symm) (fun x _ => β.hasDerivAt x)

/-- Given the Rolle roots and the positivity certificate for the cofactor,
all four roots are simple and exhaust the roots in the closed interval. -/
theorem of_certificate {Q beta : Polynomial ℝ} (fac : Q = (X - 1) * (X - 2) * beta)
    (hr : FourRolleRoots Q)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 4,
      0 < (beta.derivative.derivative - beta.derivative).eval t)
    (_hzero : beta.derivative.eval 0 < 0) (_hfour : 0 < beta.derivative.eval 4) :
    FourSimpleRoots Q := by
  obtain ⟨hroot1, hroot2, ⟨u, hu, hrootu⟩, ⟨v, hv, hrootv⟩⟩ := hr
  have hu1 : u ≠ 1 := hu.2.ne
  have hu2 : u ≠ 2 := (hu.2.trans (by norm_num)).ne
  have hv1 : v ≠ 1 := hv.1.ne'
  have hv2 : v ≠ 2 := hv.2.ne
  have huv : u < v := hu.2.trans hv.1
  have huI : u ∈ Set.Icc (0 : ℝ) 4 := ⟨hu.1.le, hu.2.le.trans (by norm_num)⟩
  have hvI : v ∈ Set.Icc (0 : ℝ) 4 := ⟨(by norm_num : (0 : ℝ) ≤ 1).trans hv.1.le,
    hv.2.le.trans (by norm_num)⟩
  have hbeta {z : ℝ} (hz : Q.IsRoot z) (hz1 : z ≠ 1) (hz2 : z ≠ 2) : beta.eval z = 0 := by
    have he : (z - 1) * (z - 2) * beta.eval z = 0 := by
      simpa [IsRoot.def, fac] using hz
    exact (mul_eq_zero.mp he).resolve_left
      (mul_ne_zero (sub_ne_zero.mpr hz1) (sub_ne_zero.mpr hz2))
  have hbu := hbeta hrootu hu1 hu2
  have hbv := hbeta hrootv hv1 hv2
  have inside {a b x : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 4) (hb : b ∈ Set.Icc (0 : ℝ) 4)
      (hx : x ∈ Set.Ioo a b) : x ∈ Set.Icc (0 : ℝ) 4 :=
    ⟨ha.1.trans hx.1.le, hx.2.le.trans hb.2⟩
  obtain ⟨c, hc, hdc⟩ := rolle_polynomial huv hbu hbv
  have hcI := inside huI hvI hc
  have unique {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 4) (hdx : beta.derivative.eval x = 0) : x = c :=
    derivative_zero_unique hderiv hx hcI hdx hdc
  have hdu : beta.derivative.eval u ≠ 0 := fun hz => hc.1.ne (unique huI hz)
  have hdv : beta.derivative.eval v ≠ 0 := fun hz => hc.2.ne' (unique hvI hz)
  have only_beta_roots {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 4) (hbz : beta.eval z = 0) :
      z = u ∨ z = v := by
    rcases lt_trichotomy z u with hzu | hzu | huz
    · obtain ⟨d, hd, hdd⟩ := rolle_polynomial hzu hbz hbu
      exact False.elim ((hd.2.trans hc.1).ne (unique (inside hz huI hd) hdd))
    · exact Or.inl hzu
    · rcases lt_trichotomy z v with hzv | hzv | hvz
      · obtain ⟨d, hd, hdd⟩ := rolle_polynomial huz hbu hbz
        obtain ⟨e, he, hde⟩ := rolle_polynomial hzv hbz hbv
        exact False.elim ((hd.2.trans he.1).ne
          ((unique (inside huI hz hd) hdd).trans (unique (inside hz hvI he) hde).symm))
      · exact Or.inr hzv
      · obtain ⟨d, hd, hdd⟩ := rolle_polynomial hvz hbv hbz
        exact False.elim ((hc.2.trans hd.1).ne' (unique (inside hvI hz hd) hdd))
  have hb1 : beta.eval 1 ≠ 0 := by
    intro h
    rcases only_beta_roots (by norm_num : (1 : ℝ) ∈ Set.Icc 0 4) h with hu' | hv'
    · exact hu1 hu'.symm
    · exact hv1 hv'.symm
  have hb2 : beta.eval 2 ≠ 0 := by
    intro h
    rcases only_beta_roots (by norm_num : (2 : ℝ) ∈ Set.Icc 0 4) h with hu' | hv'
    · exact hu2 hu'.symm
    · exact hv2 hv'.symm
  have hfactor_deriv (z : ℝ) : Q.derivative.eval z =
      ((z - 2) + (z - 1)) * beta.eval z + (z - 1) * (z - 2) * beta.derivative.eval z := by
    simp [fac, derivative_mul, derivative_sub]
  refine ⟨u, hu, v, hv, ?_, ?_⟩
  · intro z hz
    constructor
    · intro hroot
      by_cases hz1 : z = 1
      · exact Or.inr (Or.inl hz1)
      by_cases hz2 : z = 2
      · exact Or.inr (Or.inr (Or.inr hz2))
      rcases only_beta_roots hz (hbeta hroot hz1 hz2) with hzu | hzv
      · exact Or.inl hzu
      · exact Or.inr (Or.inr (Or.inl hzv))
    · rintro (rfl | rfl | rfl | rfl)
      · exact hrootu
      · exact hroot1
      · exact hrootv
      · exact hroot2
  · intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · rw [hfactor_deriv, hbu, mul_zero, zero_add]
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hu1) (sub_ne_zero.mpr hu2)) hdu
    · rw [hfactor_deriv]
      norm_num [hb1]
    · rw [hfactor_deriv, hbv, mul_zero, zero_add]
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hv1) (sub_ne_zero.mpr hv2)) hdv
    · rw [hfactor_deriv]
      norm_num [hb2]

end FivePointEnergy.Tasks.G1.Task_G1_7.Roots
