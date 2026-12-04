module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Geometric regions with certified carriers

The measurable-set certificate is constructed here. Geometric clients use the
carrier, its set operations, and the topological constructors.
-/

@[expose] public section

noncomputable section

namespace SphericalGeometry

/-- A region with an actual carrier and its measurability certificate. -/
structure Region (X : Type*) [MeasurableSpace X] where
  carrier : Set X
  measurableSet_carrier : MeasurableSet carrier

namespace Region

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

instance : SetLike (Region X) X where
  coe := carrier
  coe_injective := by
    rintro ⟨s, hs⟩ ⟨t, ht⟩ h
    cases h
    rfl

@[ext] theorem ext {R T : Region X} (h : ∀ x, x ∈ R ↔ x ∈ T) : R = T :=
  SetLike.ext h

@[simp] theorem mem_carrier (R : Region X) (x : X) : x ∈ R.carrier ↔ x ∈ R := Iff.rfl

/-- The empty region. -/
def empty : Region X := ⟨∅, MeasurableSet.empty⟩

/-- The entire ambient space. -/
def univ : Region X := ⟨Set.univ, MeasurableSet.univ⟩

/-- Union of two regions. -/
def union (R T : Region X) : Region X :=
  ⟨(R : Set X) ∪ T, R.measurableSet_carrier.union T.measurableSet_carrier⟩

/-- Intersection of two regions. -/
def inter (R T : Region X) : Region X :=
  ⟨(R : Set X) ∩ T, R.measurableSet_carrier.inter T.measurableSet_carrier⟩

/-- Difference of two regions. -/
def diff (R T : Region X) : Region X :=
  ⟨(R : Set X) \ T, R.measurableSet_carrier.diff T.measurableSet_carrier⟩

/-- Complement relative to the ambient space. -/
def compl (R : Region X) : Region X := ⟨(R : Set X)ᶜ, R.measurableSet_carrier.compl⟩

@[simp] theorem coe_empty : ((empty : Region X) : Set X) = ∅ := rfl
@[simp] theorem coe_univ : ((univ : Region X) : Set X) = Set.univ := rfl
@[simp] theorem coe_union (R T : Region X) : (union R T : Set X) = (R : Set X) ∪ T := rfl
@[simp] theorem coe_inter (R T : Region X) : (inter R T : Set X) = (R : Set X) ∩ T := rfl
@[simp] theorem coe_diff (R T : Region X) : (diff R T : Set X) = (R : Set X) \ T := rfl
@[simp] theorem coe_compl (R : Region X) : (compl R : Set X) = (R : Set X)ᶜ := rfl

/-- A finite union, with the actual union as its carrier. -/
def finiteUnion {ι : Type*} [Finite ι] (R : ι → Region X) : Region X :=
  ⟨⋃ i, (R i : Set X), MeasurableSet.iUnion fun i => (R i).measurableSet_carrier⟩

/-- A finite intersection, including the empty-index intersection. -/
def finiteInter {ι : Type*} [Finite ι] (R : ι → Region X) : Region X :=
  ⟨⋂ i, (R i : Set X), MeasurableSet.iInter fun i => (R i).measurableSet_carrier⟩

@[simp] theorem coe_finiteUnion {ι : Type*} [Finite ι] (R : ι → Region X) :
    (finiteUnion R : Set X) = ⋃ i, (R i : Set X) := rfl

@[simp] theorem coe_finiteInter {ι : Type*} [Finite ι] (R : ι → Region X) :
    (finiteInter R : Set X) = ⋂ i, (R i : Set X) := rfl

/-- Pullback along a measurable map, used internally to construct geometric maps. -/
def preimage (f : X → Y) (hf : Measurable f) (R : Region Y) : Region X :=
  ⟨f ⁻¹' R, R.measurableSet_carrier.preimage hf⟩

/-- Image along a measurable embedding. -/
def embeddingImage (f : X → Y) (hf : MeasurableEmbedding f) (R : Region X) : Region Y :=
  ⟨f '' R, hf.measurableSet_image.mpr R.measurableSet_carrier⟩

@[simp] theorem coe_preimage (f : X → Y) (hf : Measurable f) (R : Region Y) :
    (preimage f hf R : Set X) = f ⁻¹' R := rfl

@[simp] theorem coe_embeddingImage (f : X → Y) (hf : MeasurableEmbedding f) (R : Region X) :
    (embeddingImage f hf R : Set Y) = f '' R := rfl

section Topology

variable [TopologicalSpace X] [BorelSpace X]
variable [TopologicalSpace Y] [BorelSpace Y]

/-- A relatively closed set defines a region. -/
def ofClosed (s : Set X) (hs : IsClosed s) : Region X := ⟨s, hs.measurableSet⟩

/-- A relatively open set defines a region. -/
def ofOpen (s : Set X) (hs : IsOpen s) : Region X := ⟨s, hs.measurableSet⟩

/-- A finite set defines a region in a space with closed points. -/
def ofFinite [T1Space X] (s : Set X) (hs : s.Finite) : Region X :=
  ofClosed s hs.isClosed

/-- A single point as a region. -/
def singleton [T1Space X] (x : X) : Region X := ofFinite {x} (Set.finite_singleton x)

@[simp] theorem coe_ofFinite [T1Space X] (s : Set X) (hs : s.Finite) :
    (ofFinite s hs : Set X) = s := rfl

@[simp] theorem coe_singleton [T1Space X] (x : X) :
    (singleton x : Set X) = {x} := rfl

/-- Interior in the ambient topology. -/
def interior (R : Region X) : Region X := ofOpen (_root_.interior (R : Set X)) isOpen_interior

/-- Closure in the ambient topology. -/
def closure (R : Region X) : Region X := ofClosed (_root_.closure (R : Set X)) isClosed_closure

/-- Boundary in the ambient topology. -/
def frontier (R : Region X) : Region X := ofClosed (_root_.frontier (R : Set X)) isClosed_frontier

@[simp] theorem coe_ofClosed (s : Set X) (hs : IsClosed s) : (ofClosed s hs : Set X) = s := rfl
@[simp] theorem coe_ofOpen (s : Set X) (hs : IsOpen s) : (ofOpen s hs : Set X) = s := rfl
@[simp] theorem coe_interior (R : Region X) : (R.interior : Set X) = _root_.interior (R : Set X) := rfl
@[simp] theorem coe_closure (R : Region X) : (R.closure : Set X) = _root_.closure (R : Set X) := rfl
@[simp] theorem coe_frontier (R : Region X) : (R.frontier : Set X) = _root_.frontier (R : Set X) := rfl

/-- Image under a specified homeomorphism. -/
def homeomorphImage (f : X ≃ₜ Y) (R : Region X) : Region Y :=
  embeddingImage f f.measurableEmbedding R

/-- Pullback under a specified homeomorphism. -/
def homeomorphPreimage (f : X ≃ₜ Y) (R : Region Y) : Region X :=
  preimage f f.continuous.measurable R

@[simp] theorem coe_homeomorphImage (f : X ≃ₜ Y) (R : Region X) :
    (homeomorphImage f R : Set Y) = f '' R := rfl

@[simp] theorem coe_homeomorphPreimage (f : X ≃ₜ Y) (R : Region Y) :
    (homeomorphPreimage f R : Set X) = f ⁻¹' R := rfl

/-- Restriction to a certified domain as a region of the subtype. -/
def restrict (D R : Region X) : Region (D : Set X) :=
  preimage Subtype.val measurable_subtype_coe R

/-- A region in a certified domain has a certified ambient carrier. -/
def subtypeImage (D : Region X) (R : Region (D : Set X)) : Region X :=
  embeddingImage Subtype.val (MeasurableEmbedding.subtype_coe D.measurableSet_carrier) R

/-- Image within certified source and target domains. -/
def domainImage (D : Region X) (V : Region Y) (f : (D : Set X) ≃ₜ (V : Set Y))
    (R : Region X) : Region Y :=
  subtypeImage V (homeomorphImage f (restrict D R))

/-- Pullback within certified source and target domains. -/
def domainPreimage (D : Region X) (V : Region Y) (f : (D : Set X) ≃ₜ (V : Set Y))
    (T : Region Y) : Region X :=
  subtypeImage D (homeomorphPreimage f (restrict V T))

/-- A compact continuous image is a closed region in a Hausdorff target. -/
def ofCompactImage [T2Space Y] (K : Set X) (hK : IsCompact K)
    (f : X → Y) (hf : ContinuousOn f K) : Region Y :=
  ofClosed (f '' K) (hK.image_of_continuousOn hf).isClosed

/-- The trace of a continuous path on a compact real interval. -/
def ofIntervalImage [T2Space X] (a b : ℝ) (γ : ℝ → X)
    (hγ : ContinuousOn γ (Set.Icc a b)) : Region X :=
  ofCompactImage (Set.Icc a b) isCompact_Icc γ hγ

end Topology

end Region
end SphericalGeometry
