module

public import SphericalGeometry.Arc.Cone
public import SphericalGeometry.Foundation.CrossProduct

/-! # Spherical convexity and positive radial cones -/

@[expose] public section
noncomputable section
open Set InnerProductGeometry
open scoped InnerProductSpace
namespace SphericalGeometry

/-- A set containing no antipodal pair and closed under normalized positive combinations. -/
structure SphericallyConvex (K : Set UnitSphere) : Prop where
  no_antipodes : ∀ p ∈ K, antipode p ∉ K
  combination_mem : ∀ p ∈ K, ∀ q ∈ K, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
    ∀ h : s • (p : E3) + t • (q : E3) ≠ 0,
      normalizedUnit _ h ∈ K

/-- A positive combination of unit vectors can vanish only for antipodal directions. -/
theorem positive_combination_ne_zero (p q : UnitSphere) (hpq : q ≠ antipode p)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : 0 < s + t) :
    s • (p : E3) + t • (q : E3) ≠ 0 := by
  intro h
  have he : s • (p : E3) = -(t • (q : E3)) := eq_neg_of_add_eq_zero_left h
  have hn := congrArg norm he
  simp only [norm_neg, norm_smul, Real.norm_eq_abs, sphere_norm, mul_one,
    abs_of_nonneg hs, abs_of_nonneg ht] at hn
  have htpos : 0 < t := by linarith
  have he' : (p : E3) = -(q : E3) := by
    rw [hn, ← smul_neg] at he
    exact (smul_right_injective _ htpos.ne') he
  apply hpq
  apply Subtype.ext
  change (q : E3) = -(p : E3)
  rw [he', neg_neg]

namespace SphericallyConvex

variable {K : Set UnitSphere} (hK : SphericallyConvex K)

include hK

theorem not_antipodal {p q : UnitSphere} (hp : p ∈ K) (hq : q ∈ K) : q ≠ antipode p := by
  rintro rfl
  exact hK.no_antipodes p hp hq

/-- Every selected minor arc with endpoints in the set stays in the set. -/
theorem shortArc_subset {p q : UnitSphere} (hp : p ∈ K) (hq : q ∈ K)
    (A : ShortArc p q) : (A.region : Set UnitSphere) ⊆ K := by
  by_cases he : p = q
  · subst q
    rw [A.region_self]
    intro x hx
    change x = p at hx
    simpa only [hx] using hp
  have h₀ : 0 < sdist p q := lt_of_le_of_ne (sdist_nonneg p q)
    (Ne.symm (mt (sdist_eq_zero_iff p q).mp he))
  have hπ : sdist p q < Real.pi := lt_of_le_of_ne (sdist_le_pi p q)
    (mt (sdist_eq_pi_iff_right p q).mp (hK.not_antipodal hp hq))
  intro x hx
  obtain ⟨s,t,hs,ht,heq⟩ := (A.mem_region_iff_nonnegative_combination h₀ hπ x).mp hx
  have hn : s • (p : E3) + t • (q : E3) ≠ 0 := heq ▸ unitSphere_ne_zero x
  have hm := hK.combination_mem p hp q hq s t hs ht hn
  have hnrm : normalizedUnit _ hn = x := by
    apply Subtype.ext
    rw [coe_normalizedUnit, ← heq, sphere_norm, inv_one, one_smul]
  rwa [hnrm] at hm

end SphericallyConvex

/-- The ambient cone of strictly positive multiples of points of a spherical set. -/
def positiveRadialCone (K : Set UnitSphere) : Set E3 :=
  {x | ∃ p ∈ K, ∃ r : ℝ, 0 < r ∧ x = r • (p : E3)}

theorem zero_not_mem_positiveRadialCone (K : Set UnitSphere) :
    (0 : E3) ∉ positiveRadialCone K := by
  rintro ⟨p,_,r,hr,he⟩
  exact smul_ne_zero hr.ne' (unitSphere_ne_zero p) he.symm

theorem sphere_subset_positiveRadialCone (K : Set UnitSphere) :
    Subtype.val '' K ⊆ positiveRadialCone K := by
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨p,hp,1,zero_lt_one,(one_smul _ _).symm⟩

/-- Normalized spherical convexity becomes ordinary convexity of the positive cone. -/
theorem SphericallyConvex.convex_positiveRadialCone {K : Set UnitSphere}
    (hK : SphericallyConvex K) : Convex ℝ (positiveRadialCone K) := by
  rintro _ ⟨p,hp,r,hr,rfl⟩ _ ⟨q,hq,s,hs,rfl⟩ a b ha hb hab
  let v := (a*r) • (p : E3) + (b*s) • (q : E3)
  have hsum : 0 < a*r + b*s := by
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      simp [ha0,hb1,hs]
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) hr)
        (mul_nonneg hb hs.le)
  have hv : v ≠ 0 := positive_combination_ne_zero p q (hK.not_antipodal hp hq)
    _ _ (mul_nonneg ha hr.le) (mul_nonneg hb hs.le) hsum
  refine ⟨normalizedUnit v hv,
    hK.combination_mem p hp q hq _ _ (mul_nonneg ha hr.le) (mul_nonneg hb hs.le) hv,
    ‖v‖, norm_pos_iff.mpr hv, ?_⟩
  simp only [coe_normalizedUnit, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul, v]

/-- The origin is outside the convex hull of the actual sphere points. -/
theorem SphericallyConvex.zero_not_mem_convexHull {K : Set UnitSphere}
    (hK : SphericallyConvex K) : (0 : E3) ∉ convexHull ℝ (Subtype.val '' K) := by
  intro h
  exact zero_not_mem_positiveRadialCone K
    (convexHull_min (sphere_subset_positiveRadialCone K) hK.convex_positiveRadialCone h)

end SphericalGeometry
