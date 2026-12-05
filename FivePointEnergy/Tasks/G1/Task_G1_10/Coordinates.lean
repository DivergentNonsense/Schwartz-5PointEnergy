module

public import FivePointEnergy.Tasks.G1.Task_G1_8
public import FivePointEnergy.Tasks.G1.Task_G1_10.Symmetric
import FivePointEnergy.Tasks.G1.Task_G1_5.Stationary
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace FivePointEnergy.Tasks.G1.Task_G1_10.Coordinates
open FivePointEnergy.TaskStatements.G1

def points (r : ℝ) (z : Fin 3 → ℂ) : Fin 5 → E3 :=
  ![SphericalGeometry.vec3 (z 0).re (z 0).im 0,
    SphericalGeometry.vec3 (z 1).re (z 1).im 0,
    SphericalGeometry.vec3 (z 2).re (z 2).im 0,
    SphericalGeometry.vec3 r 0 (Real.sqrt (1-r^2)),
    SphericalGeometry.vec3 r 0 (-Real.sqrt (1-r^2))]

@[simp] theorem points_first (r : ℝ) (z : Fin 3 → ℂ) (i : Fin 3) :
    points r z (Fin.castAdd 2 i)=SphericalGeometry.vec3 (z i).re (z i).im 0 := by
  fin_cases i <;> rfl

def sx (z : Fin 3 → ℂ) : ℝ := (z 0).re+(z 1).re+(z 2).re
def sy (z : Fin 3 → ℂ) : ℝ := (z 0).im+(z 1).im+(z 2).im
def xx (z : Fin 3 → ℂ) : ℝ := (z 0).re^2+(z 1).re^2+(z 2).re^2
def xy (z : Fin 3 → ℂ) : ℝ := (z 0).re*(z 0).im+(z 1).re*(z 1).im+(z 2).re*(z 2).im

/-- Coordinate form of the stationary vector equation. -/
theorem balance (X : Config 5) (hX : Stationary X) (i : Fin 5) (k : Fin 3) :
    (∑ j : Fin 5, (1+⟪(X i : E3),(X j : E3)⟫_ℝ)*(X j : E3) k) =
      alpha X i*(X i : E3) k := by
  have h := congrArg (fun v : E3 => v k) (hX i)
  simp only [Fin.sum_univ_five, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, PiLp.zero_apply] at h
  unfold alpha
  rw [Finset.sum_mul]
  simp only [Fin.sum_univ_five]
  linear_combination h

/-- The reflected pair gives the radial and mixed-moment equations. -/
theorem pair_equations (Y : Config 5) (r : ℝ) (z : Fin 3 → ℂ)
    (hr : r ∈ Set.Ioo (-1 : ℝ) 1) (hY : ∀ i, (Y i : E3)=points r z i)
    (hS : Stationary Y) :
    r*xx z+sx z+4*r^3=0 ∧ r*xy z+sy z=0 := by
  have hh : (Real.sqrt (1-r^2))^2=1-r^2 := Real.sq_sqrt (by nlinarith [hr.1,hr.2])
  have hp : 0 < Real.sqrt (1-r^2) := Real.sqrt_pos.mpr (by nlinarith [hr.1,hr.2])
  have h0 := balance Y hS 3 0
  have h1 := balance Y hS 3 1
  have h2 := balance Y hS 3 2
  simp only [Fin.sum_univ_five, hY, Task_G1_8.inner_coords] at h0 h1 h2
  norm_num [points] at h0 h1 h2
  have ha : alpha Y 3=2*(1-r^2) := by
    have he : Real.sqrt (1-r^2)*(2*(Real.sqrt (1-r^2))^2-alpha Y 3)=0 := by
      linear_combination h2
    have he' := (mul_eq_zero.mp he).resolve_left hp.ne'
    nlinarith [he',hh]
  constructor
  · dsimp [xx,sx]
    rw [ha] at h0
    nlinarith [h0]
  · dsimp [xy,sy]
    nlinarith [h1]

/-- Tangential stationarity of each equatorial point in moment coordinates. -/
theorem angular_equations (Y : Config 5) (r : ℝ) (z : Fin 3 → ℂ)
    (hz : ∀ i, ‖z i‖=1) (hY : ∀ i, (Y i : E3)=points r z i)
    (hS : Stationary Y) (i : Fin 3) :
    xy z*((z i).re^2-(z i).im^2)+(3-2*xx z-2*r^2)*(z i).re*(z i).im+
      sy z*(z i).re-(sx z+2*r)*(z i).im=0 := by
  have hu (j : Fin 3) : (z j).re^2+(z j).im^2=1 := by
    have h := congrArg (fun x : ℝ => x^2) (hz j)
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    nlinarith [h]
  have h0 := balance Y hS ⟨i.val,by omega⟩ 0
  have h1 := balance Y hS ⟨i.val,by omega⟩ 1
  simp only [Fin.sum_univ_five,hY,Task_G1_8.inner_coords] at h0 h1
  fin_cases i <;> norm_num [points] at h0 h1 ⊢
  all_goals dsimp [xy,xx,sy,sx]
  all_goals first
    | linear_combination -(z 0).im*h0+(z 0).re*h1-
        (z 0).re*(z 0).im*(hu 0+hu 1+hu 2)
    | linear_combination -(z 1).im*h0+(z 1).re*h1-
        (z 1).re*(z 1).im*(hu 0+hu 1+hu 2)
    | linear_combination -(z 2).im*h0+(z 2).re*h1-
        (z 2).re*(z 2).im*(hu 0+hu 1+hu 2)

end FivePointEnergy.Tasks.G1.Task_G1_10.Coordinates
