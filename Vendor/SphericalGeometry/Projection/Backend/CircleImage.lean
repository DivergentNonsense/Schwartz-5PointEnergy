module

public import SphericalGeometry.Projection.Backend.Chart

/-! # Equations of circle images in the actual tangent plane

Substitution of the inverse projection gives the circle equation. If the
coefficient of the quadratic term vanishes, the same identity gives a line.
-/
@[expose] public section
noncomputable section
open Set
open scoped InnerProductSpace
namespace SphericalGeometry

/-- Circle-plane incidence expressed in the translated tangent coordinates. -/
def stereographicCircleEquation (A : UnitSphere) (n : E3) (h : ℝ) (Y : TangentPlane A) : Prop :=
  (⟪n, (A : E3)⟫_ℝ + h) * ‖(Y : E3) - (A : E3)‖ ^ 2 -
    4 * ⟪n, (Y : E3) - (A : E3)⟫_ℝ + 4 * (h - ⟪n, (A : E3)⟫_ℝ) = 0

theorem inner_inverse_eq_iff_circleEquation (A : UnitSphere) (n : E3) (h : ℝ)
    (Y : TangentPlane A) :
    ⟪n, ((tangentStereographicInverse A Y).val : E3)⟫_ℝ = h ↔
      stereographicCircleEquation A n h Y := by
  rw [tangentStereographicInverse_formula]
  simp only [real_inner_smul_right, inner_add_right]
  have hd : 0 < ‖(Y : E3) - (A : E3)‖ ^ 2 + 4 := by nlinarith [sq_nonneg ‖(Y : E3) - (A : E3)‖]
  rw [← div_eq_inv_mul, div_eq_iff hd.ne']
  unfold stereographicCircleEquation
  constructor <;> intro he <;> nlinarith only [he]

/-- The image equality includes every point on the original circle except the actual pole. -/
theorem stereographic_circle_image (A : UnitSphere) (n : E3) (h : ℝ) :
    tangentStereographic A '' {X : StereographicDomain A | ⟪n, (X.val : E3)⟫_ℝ = h} =
      {Y : TangentPlane A | stereographicCircleEquation A n h Y} := by
  ext Y
  constructor
  · rintro ⟨X, hX, rfl⟩
    change stereographicCircleEquation A n h (tangentStereographic A X)
    rw [← inner_inverse_eq_iff_circleEquation, tangentStereographic_inverse_left]
    exact hX
  · intro hY
    exact ⟨tangentStereographicInverse A Y,
      (inner_inverse_eq_iff_circleEquation A n h Y).mpr hY,
      tangentStereographic_inverse_right A Y⟩

/-- A circle through the pole has a line equation in the target plane. -/
theorem stereographicCircleEquation_of_pole (A : UnitSphere) (n : E3) (h : ℝ)
    (hpole : ⟪n, -(A : E3)⟫_ℝ = h) (Y : TangentPlane A) :
    stereographicCircleEquation A n h Y ↔ ⟪n, (Y : E3) - (A : E3)⟫_ℝ = 2*h := by
  rw [inner_neg_right] at hpole
  unfold stereographicCircleEquation
  have hk : ⟪n, (A : E3)⟫_ℝ + h = 0 := by linarith
  rw [hk, zero_mul]
  constructor <;> intro he <;> linarith

end SphericalGeometry
