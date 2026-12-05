module

public import FivePointEnergy.Tasks.G1.Task_G1_10.Coordinates

@[expose] public section
noncomputable section
open scoped ComplexConjugate
namespace FivePointEnergy.Tasks.G1.Task_G1_10.Moments
open FivePointEnergy.TaskStatements.G1 Coordinates

def first (z : Fin 3 → ℂ) : ℂ := z 0+z 1+z 2
def second (z : Fin 3 → ℂ) : ℂ := (z 0)^2+(z 1)^2+(z 2)^2
def product (z : Fin 3 → ℂ) : ℂ := z 0*z 1*z 2

theorem unit_coordinates {z : ℂ} (hz : ‖z‖=1) : z.re^2+z.im^2=1 := by
  have h := congrArg (fun a : ℝ => a^2) hz
  rw [Complex.sq_norm,Complex.normSq_apply] at h
  nlinarith [h]

theorem unit_conj {z : ℂ} (hz : ‖z‖=1) : z*conj z=1 := by
  rw [Complex.mul_conj',hz]
  norm_num

theorem product_unit (z : Fin 3 → ℂ) (hz : ∀ i, ‖z i‖=1) :
    product z*conj (product z)=1 := by
  simp only [product,map_mul]
  calc
    _ = (z 0*conj (z 0))*(z 1*conj (z 1))*(z 2*conj (z 2)) := by ring
    _ = 1 := by rw [unit_conj (hz 0),unit_conj (hz 1),unit_conj (hz 2)]; norm_num

theorem pair_sum (z : Fin 3 → ℂ) (hz : ∀ i, ‖z i‖=1) :
    conj (first z)*product z=z 0*z 1+z 0*z 2+z 1*z 2 := by
  simp only [first,product,map_add]
  linear_combination (z 1*z 2)*(unit_conj (hz 0))+
    (z 0*z 2)*(unit_conj (hz 1))+(z 0*z 1)*(unit_conj (hz 2))

theorem newton (z : Fin 3 → ℂ) (hz : ∀ i, ‖z i‖=1) :
    second z=(first z)^2-2*conj (first z)*product z := by
  have h := pair_sum z hz
  dsimp [second,first] at *
  linear_combination 2*h

theorem cubic_roots (z : Fin 3 → ℂ) (hz : ∀ i, ‖z i‖=1) (i : Fin 3) :
    (z i)^3-first z*(z i)^2+conj (first z)*product z*z i-product z=0 := by
  rw [pair_sum z hz]
  fin_cases i <;> norm_num [first,product] <;> ring

theorem second_coordinates (z : Fin 3 → ℂ) (hz : ∀ i, ‖z i‖=1) :
    second z=((2*xx z-3 : ℝ) : ℂ)+((2*xy z : ℝ) : ℂ)*Complex.I := by
  apply Complex.ext <;> simp [second,xx,xy,pow_succ,Complex.mul_re,Complex.mul_im]
  · nlinarith [unit_coordinates (hz 0),unit_coordinates (hz 1),unit_coordinates (hz 2)]
  · ring

/-- A scalar tangent equation gives the quartic root equation on the unit circle. -/
theorem angular_quartic (a b U V S T r : ℝ) (hu : a^2+b^2=1)
    (ha : V*(a^2-b^2)+(3-2*U-2*r^2)*a*b+T*a-(S+2*r)*b=0) :
    (((2*U-3+2*r^2 : ℝ) : ℂ)-2*(V : ℂ)*Complex.I)*(⟨a,b⟩ : ℂ)^4+
      (2*(S : ℂ)-2*(T : ℂ)*Complex.I+4*(r : ℂ))*(⟨a,b⟩ : ℂ)^3+
      (-2*(S : ℂ)-2*(T : ℂ)*Complex.I-4*(r : ℂ))*(⟨a,b⟩ : ℂ)+
      (-(2*U-3+2*r^2 : ℝ) : ℂ)-2*(V : ℂ)*Complex.I=0 := by
  apply Complex.ext <;> simp [pow_succ,Complex.mul_re,Complex.mul_im]
  · linear_combination 8*a*b*ha+
      ((2*U-3+2*r^2)*(a^2+b^2+1)+(2*S+4*r)*a-2*T*b)*hu
  · linear_combination -4*(a^2-b^2)*ha+
      (2*V*(a^2+b^2+1)+(2*S+4*r)*b+2*T*a)*hu

/-- Stationarity supplies the quartic and the complex radial moment equation. -/
theorem stationary_moments (Y : Config 5) (r : ℝ) (z : Fin 3 → ℂ)
    (hr : r ∈ Set.Ioo (-1 : ℝ) 1) (hz : ∀ i, ‖z i‖=1)
    (hY : ∀ i, (Y i : E3)=points r z i) (hS : Stationary Y) :
    (r : ℂ)*second z+2*first z = -8*(r : ℂ)^3-3*(r : ℂ) ∧
    ∀ i, (conj (second z)+2*(r : ℂ)^2)*(z i)^4+
      (2*conj (first z)+4*(r : ℂ))*(z i)^3+
      (-2*first z-4*(r : ℂ))*z i-second z-2*(r : ℂ)^2=0 := by
  have hp := pair_equations Y r z hr hY hS
  have hs := second_coordinates z hz
  constructor
  · rw [hs]
    apply Complex.ext <;> simp [first,sx,sy,xx,xy,pow_succ] at *
    · linear_combination 2*hp.1
    · linear_combination 2*hp.2
  · intro i
    have h := angular_quartic (z i).re (z i).im (xx z) (xy z) (sx z) (sy z) r
      (unit_coordinates (hz i)) (angular_equations Y r z hz hY hS i)
    rw [hs]
    convert h using 1; apply Complex.ext <;>
      simp [first,sx,sy,pow_succ] <;> ring

end FivePointEnergy.Tasks.G1.Task_G1_10.Moments
