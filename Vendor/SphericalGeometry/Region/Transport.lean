module

public import SphericalGeometry.Region.Backend.Basic

/-! # Transport between certified geometric domains -/

@[expose] public section

noncomputable section

open Set

namespace SphericalGeometry.Region

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable [TopologicalSpace X] [BorelSpace X] [TopologicalSpace Y] [BorelSpace Y]

theorem mem_domainImage (D : Region X) (V : Region Y)
    (f : (D : Set X) ≃ₜ (V : Set Y)) (R : Region X) (y : Y) :
    y ∈ domainImage D V f R ↔ ∃ x : (D : Set X), (x : X) ∈ R ∧ (f x : Y) = y := by
  change (∃ v : (V : Set Y), (∃ x : (D : Set X), (x : X) ∈ R ∧ f x = v) ∧
    (v : Y) = y) ↔ _
  constructor
  · rintro ⟨v, ⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, hx, hy⟩
  · rintro ⟨x, hx, hy⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, hy⟩

theorem mem_domainPreimage (D : Region X) (V : Region Y)
    (f : (D : Set X) ≃ₜ (V : Set Y)) (T : Region Y) (x : X) :
    x ∈ domainPreimage D V f T ↔
      ∃ u : (D : Set X), (f u : Y) ∈ T ∧ (u : X) = x := Iff.rfl

/-- Image of a region contained in the specified source domain. -/
def imageWithin (D : Region X) (V : Region Y) (f : (D : Set X) ≃ₜ (V : Set Y))
    (R : Region X) (_hR : (R : Set X) ⊆ D) : Region Y := domainImage D V f R

/-- Pullback of a region contained in the specified target domain. -/
def preimageWithin (D : Region X) (V : Region Y) (f : (D : Set X) ≃ₜ (V : Set Y))
    (T : Region Y) (_hT : (T : Set Y) ⊆ V) : Region X := domainPreimage D V f T

theorem domainImage_subset (D : Region X) (V : Region Y)
    (f : (D : Set X) ≃ₜ (V : Set Y)) (R : Region X) :
    (domainImage D V f R : Set Y) ⊆ V := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (mem_domainImage D V f R y).mp hy
  exact (f x).property

theorem domainPreimage_subset (D : Region X) (V : Region Y)
    (f : (D : Set X) ≃ₜ (V : Set Y)) (T : Region Y) :
    (domainPreimage D V f T : Set X) ⊆ D := by
  intro x hx
  obtain ⟨u, hu, rfl⟩ := (mem_domainPreimage D V f T x).mp hx
  exact u.property

/-- Transport to the target domain and back recovers the source region. -/
theorem domainPreimage_domainImage (D : Region X) (V : Region Y)
    (f : (D : Set X) ≃ₜ (V : Set Y)) (R : Region X) (hR : (R : Set X) ⊆ D) :
    domainPreimage D V f (domainImage D V f R) = R := by
  ext x
  rw [mem_domainPreimage]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨v, hv, heq⟩ := (mem_domainImage D V f R (f u)).mp hu
    have : v = u := f.injective (Subtype.coe_injective heq)
    simpa only [this] using hv
  · intro hx
    refine ⟨⟨x, hR hx⟩, ?_, rfl⟩
    exact (mem_domainImage D V f R _).mpr ⟨⟨x, hR hx⟩, hx, rfl⟩

/-- Transport to the source domain and back recovers the target region. -/
theorem domainImage_domainPreimage (D : Region X) (V : Region Y)
    (f : (D : Set X) ≃ₜ (V : Set Y)) (T : Region Y) (hT : (T : Set Y) ⊆ V) :
    domainImage D V f (domainPreimage D V f T) = T := by
  ext y
  rw [mem_domainImage]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨u, hu, heq⟩ := (mem_domainPreimage D V f T x).mp hx
    have : u = x := Subtype.coe_injective heq
    simpa only [this] using hu
  · intro hy
    let v : (V : Set Y) := ⟨y, hT hy⟩
    refine ⟨f.symm v, ?_, by simp [v]⟩
    apply (mem_domainPreimage D V f T _).mpr
    exact ⟨f.symm v, by simpa [v] using hy, rfl⟩

end SphericalGeometry.Region
