module

public import FivePointEnergy.Tasks.G1.Task_G1_10.Roots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open scoped ComplexConjugate
namespace FivePointEnergy.Tasks.G1.Task_G1_10.Symmetric
open FivePointEnergy.TaskStatements.G1

/-- A quadratic vanishing at three distinct points has zero coefficients. -/
theorem quadratic_zero (a b c u v w : ℂ) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : a*u^2+b*u+c=0) (hv : a*v^2+b*v+c=0) (hw : a*w^2+b*w+c=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  have huv' : a*(u+v)+b=0 := by
    apply (mul_eq_zero.mp (show (u-v)*(a*(u+v)+b)=0 by
      linear_combination hu-hv)).resolve_left (sub_ne_zero.mpr huv)
  have huw' : a*(u+w)+b=0 := by
    apply (mul_eq_zero.mp (show (u-w)*(a*(u+w)+b)=0 by
      linear_combination hu-hw)).resolve_left (sub_ne_zero.mpr huw)
  have ha : a=0 := (mul_eq_zero.mp (show a*(v-w)=0 by
    linear_combination huv'-huw')).resolve_right (sub_ne_zero.mpr hvw)
  have hb : b=0 := by simpa [ha] using huv'
  exact ⟨ha,hb,by simpa [ha,hb] using hu⟩

/-- Monic cubic division works also when the quartic coefficient vanishes. -/
theorem remainder_zero (z : Fin 3 → ℂ) (hz : Function.Injective z)
    (x y t A B C D : ℂ)
    (hc : ∀ i, (z i)^3-x*(z i)^2+y*t*z i-t=0)
    (hq : ∀ i, A*(z i)^4+B*(z i)^3+C*z i+D=0) :
    A*x^2+B*x-A*y*t=0 ∧ C+A*t-(B+A*x)*y*t=0 ∧ D+(B+A*x)*t=0 := by
  have hr (i : Fin 3) :
      (A*x^2+B*x-A*y*t)*(z i)^2+(C+A*t-(B+A*x)*y*t)*z i+
        (D+(B+A*x)*t)=0 := by
    linear_combination hq i - (A*z i+B+A*x)*(hc i)
  exact quadratic_zero _ _ _ _ _ _
    (fun h => (by decide : (0 : Fin 3) ≠ 1) (hz h))
    (fun h => (by decide : (0 : Fin 3) ≠ 2) (hz h))
    (fun h => (by decide : (1 : Fin 3) ≠ 2) (hz h)) (hr 0) (hr 1) (hr 2)

/-- The three remainder coefficients imply the two polynomial product relations. -/
theorem product_relations (r x y t A B _C D : ℂ)
    (hA : A*t=y^2*t-2*x+2*r^2*t) (hB : B=2*y+4*r)
    (hD : D = -x^2+2*y*t-2*r^2)
    (h2 : A*x^2+B*x-A*y*t=0) (h0 : D+(B+A*x)*t=0) :
    t*(x*y^2+2*r^2*x+4*y+4*r)=3*x^2+2*r^2 ∧
      t^2*y*(y^2+2*r^2)=x*(x^2+2*r^2) := by
  constructor
  · rw [hB,hD] at h0
    linear_combination h0 - x*hA
  · rw [hD] at h0
    linear_combination x*h0-t*h2-y*t*hA

/-- Product relations and the two moment equations give the G1-9 inputs. -/
theorem elimination_relations (r : ℝ) (x y t : ℂ)
    (h1 : t*eliminationD r x y=eliminationB r x)
    (h2 : t*eliminationB r y=eliminationD r y x)
    (hx : (r : ℂ)*(x^2-2*y*t)+2*x = -8*(r : ℂ)^3-3*(r : ℂ))
    (hy : t*((r : ℂ)*y^2+2*y+8*(r : ℂ)^3+3*(r : ℂ))=2*(r : ℂ)*x) :
    eliminationF r x y=0 ∧ eliminationH r x y=0 ∧ eliminationH r y x=0 := by
  refine ⟨?_,?_,?_⟩
  · unfold eliminationF
    linear_combination -(eliminationB r y)*h1+(eliminationD r x y)*h2
  · unfold eliminationH
    linear_combination -( (r : ℂ)*y^2+2*y+8*(r : ℂ)^3+3*(r : ℂ))*h1+
      (eliminationD r x y)*hy
  · unfold eliminationH
    linear_combination (eliminationB r y)*hx+2*(r : ℂ)*y*h2

end FivePointEnergy.Tasks.G1.Task_G1_10.Symmetric
