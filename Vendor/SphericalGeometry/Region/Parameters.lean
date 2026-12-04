module

public import SphericalGeometry.Region.Spherical

/-! # Bounded parameter regions and finite-height cylinder regions -/

@[expose] public section

noncomputable section

open Set

namespace SphericalGeometry

/-- A plane region together with a finite rectangle containing it. -/
structure ParameterRegion where
  toRegion : Region (ℝ × ℝ)
  bounded : ∃ a b c d : ℝ, (toRegion : Set (ℝ × ℝ)) ⊆ Icc a b ×ˢ Icc c d

namespace ParameterRegion

instance : SetLike ParameterRegion (ℝ × ℝ) where
  coe R := R.toRegion
  coe_injective := by
    intro R T h
    cases R with
    | mk R hR =>
      cases T with
      | mk T hT =>
        have : R = T := SetLike.coe_injective h
        subst T
        rfl

end ParameterRegion

/-- A cylinder about the third coordinate axis. -/
abbrev Cylinder (r : ℝ) := {p : E3 // p 0 ^ 2 + p 1 ^ 2 = r ^ 2}

/-- A cylinder region together with a finite interval containing all heights. -/
structure CylinderRegion (r : ℝ) where
  toRegion : Region (Cylinder r)
  bounded_height : ∃ a b : ℝ, ∀ p ∈ toRegion, (p : E3) 2 ∈ Icc a b

/-- A closed rectangle as a bounded parameter region. -/
def ParameterRegion.rectangle (a b c d : ℝ) : ParameterRegion where
  toRegion := Region.ofClosed (Icc a b ×ˢ Icc c d) (isClosed_Icc.prod isClosed_Icc)
  bounded := ⟨a, b, c, d, Subset.rfl⟩

/-- A closed horizontal band on a cylinder. -/
def CylinderRegion.band (r a b : ℝ) : CylinderRegion r where
  toRegion := Region.ofClosed {p : Cylinder r | (p : E3) 2 ∈ Icc a b}
    (isClosed_Icc.preimage ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp
      continuous_subtype_val))
  bounded_height := ⟨a, b, fun _ hp => hp⟩

/-- A finite union of finite-height cylinder regions. -/
def CylinderRegion.finiteUnion {ι : Type*} [Fintype ι] {r : ℝ}
    (R : ι → CylinderRegion r) : CylinderRegion r where
  toRegion := Region.finiteUnion fun i => (R i).toRegion
  bounded_height := by
    classical
    choose a b h using fun i => (R i).bounded_height
    obtain ⟨l, hl⟩ := (Set.finite_range a).bddBelow
    obtain ⟨u, hu⟩ := (Set.finite_range b).bddAbove
    refine ⟨l, u, ?_⟩
    intro p hp
    change p ∈ ⋃ i, ((R i).toRegion : Set (Cylinder r)) at hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    exact ⟨(hl (mem_range_self i)).trans (h i p hi).1,
      (h i p hi).2.trans (hu (mem_range_self i))⟩

/-- Difference of finite-height cylinder regions. -/
def CylinderRegion.diff {r : ℝ} (R T : CylinderRegion r) : CylinderRegion r where
  toRegion := Region.diff R.toRegion T.toRegion
  bounded_height := by
    obtain ⟨a, b, h⟩ := R.bounded_height
    exact ⟨a, b, fun p hp => h p hp.1⟩

end SphericalGeometry
