module

public import FivePointEnergy.Shared.PositiveDominance
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation

/-!
# Rational positive-dominance certificates

Only zero and exponents attained by the sparse support can change a coefficient prefix.
The checker enumerates these cutoffs instead of the full degree grid.
-/

@[expose] public section

open scoped BigOperators

namespace FivePointEnergy.PositiveDominance

/-- For each axis, zero and the exponents used by the support. -/
def axisCutoffs {n d : ℕ} (support : Finset (Index n d)) (i : Fin n) : Finset (Fin (d + 1)) :=
  insert 0 (support.image fun a => a i)

/-- The Cartesian product of attained exponent cutoffs. -/
def prefixCutoffs {n d : ℕ} (support : Finset (Index n d)) : Finset (Index n d) :=
  Fintype.piFinset (axisCutoffs support)

/-- Exact rational prefix sum for a polynomial described by its finite support. -/
def prefixSumRat {n d : ℕ} (support : Finset (Index n d))
    (coeff : Index n d → ℚ) (b : Index n d) : ℚ :=
  ∑ a ∈ support, if ∀ i, a i ≤ b i then coeff a else 0

private theorem representative_exists {n d : ℕ}
    (support : Finset (Index n d)) (b : Index n d) :
    ∃ r ∈ prefixCutoffs support, ∀ a ∈ support, (∀ i, a i ≤ r i) ↔ ∀ i, a i ≤ b i := by
  let below (i : Fin n) := (axisCutoffs support i).filter (· ≤ b i)
  have hz (i : Fin n) : 0 ∈ below i := by simp [below, axisCutoffs]
  let r : Index n d := fun i => (below i).max' ⟨0, hz i⟩
  have hr (i : Fin n) : r i ∈ below i := (below i).max'_mem _
  have hr' (i : Fin n) : r i ≤ b i := (Finset.mem_filter.mp (hr i)).2
  refine ⟨r, Fintype.mem_piFinset.mpr (fun i => (Finset.mem_filter.mp (hr i)).1), ?_⟩
  intro a ha
  constructor
  · intro h i
    exact (h i).trans (hr' i)
  · intro h i
    have hai : a i ∈ below i := Finset.mem_filter.mpr
      ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun u : Index n d => u i) ha), h i⟩
    exact (below i).le_max' (a i) hai

/-- Every full-grid prefix equals one of the checked rational prefix sums. -/
theorem prefixSumRat_represented {n d : ℕ} (support : Finset (Index n d))
    (coeff : Index n d → ℚ) (b : Index n d) :
    ∃ r ∈ prefixCutoffs support, prefixSumRat support coeff b = prefixSumRat support coeff r := by
  obtain ⟨r, hr, he⟩ := representative_exists support b
  refine ⟨r, hr, Finset.sum_congr rfl fun a ha => ?_⟩
  simp only [he a ha]

theorem cast_prefixSumRat {n d : ℕ} (support : Finset (Index n d))
    (coeff : Index n d → ℚ) (b : Index n d) :
    (prefixSumRat support coeff b : ℝ) = prefixSum support (fun a => (coeff a : ℝ)) b := by
  unfold prefixSumRat prefixSum
  change Rat.castHom ℝ (∑ a ∈ support, if ∀ i, a i ≤ b i then coeff a else 0) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : ∀ i, a i ≤ b i <;> simp [h]

/-- Check a decidable condition on every attained rational prefix. -/
def checkPrefix {n d : ℕ} (support : Finset (Index n d)) (coeff : Index n d → ℚ)
    (p : ℚ → Prop) [DecidablePred p] : Bool :=
  @decide _ (Finset.decidableDforallFinset (s := prefixCutoffs support)
    (p := fun b _ => p (prefixSumRat support coeff b)))

private theorem checkPrefix_sound {n d : ℕ} {support : Finset (Index n d)} {coeff : Index n d → ℚ}
    {p : ℚ → Prop} [DecidablePred p] (h : checkPrefix support coeff p = true) :
    ∀ b, p (prefixSumRat support coeff b) := by
  intro b
  obtain ⟨r, hr, he⟩ := prefixSumRat_represented support coeff b
  rw [he]
  exact (@of_decide_eq_true _ (Finset.decidableDforallFinset (s := prefixCutoffs support)
    (p := fun b _ => p (prefixSumRat support coeff b))) h) r hr

/-- Check nonnegative prefixes on the attained cutoffs. -/
def checkNonneg {n d : ℕ} (support : Finset (Index n d)) (coeff : Index n d → ℚ) : Bool :=
  checkPrefix support coeff (0 ≤ ·)

/-- Check strictly positive prefixes on the attained cutoffs. -/
def checkPos {n d : ℕ} (support : Finset (Index n d)) (coeff : Index n d → ℚ) : Bool :=
  checkPrefix support coeff (0 < ·)

/-- Check nonnegative prefixes and a positive sum of all coefficients. -/
def checkPosOnPositiveCube {n d : ℕ} (support : Finset (Index n d))
    (coeff : Index n d → ℚ) : Bool :=
  checkNonneg support coeff && decide (0 < ∑ a ∈ support, coeff a)

theorem checkNonneg_sound {n d : ℕ} {support : Finset (Index n d)} {coeff : Index n d → ℚ}
    {x : Fin n → ℝ} (hx : InUnitCube x) (h : checkNonneg support coeff = true) :
    0 ≤ evaluate support (fun a => (coeff a : ℝ)) x := by
  apply nonneg_of_prefix hx
  intro b
  rw [← cast_prefixSumRat]
  exact Rat.cast_nonneg.mpr (checkPrefix_sound h b)

theorem checkPos_sound {n d : ℕ} {support : Finset (Index n d)} {coeff : Index n d → ℚ}
    {x : Fin n → ℝ} (hx : InUnitCube x) (h : checkPos support coeff = true) :
    0 < evaluate support (fun a => (coeff a : ℝ)) x := by
  apply pos_of_prefix hx
  intro b
  rw [← cast_prefixSumRat]
  exact Rat.cast_pos.mpr (checkPrefix_sound h b)

theorem checkPosOnPositiveCube_sound {n d : ℕ} {support : Finset (Index n d)}
    {coeff : Index n d → ℚ} {x : Fin n → ℝ} (hx : InUnitCube x)
    (hpos : ∀ i, 0 < x i) (h : checkPosOnPositiveCube support coeff = true) :
    0 < evaluate support (fun a => (coeff a : ℝ)) x := by
  simp only [checkPosOnPositiveCube, Bool.and_eq_true] at h
  apply pos_of_prefix_of_total_pos hx hpos
  · intro b
    rw [← cast_prefixSumRat]
    exact Rat.cast_nonneg.mpr (checkPrefix_sound h.1 b)
  · have hp : (0 : ℚ) < ∑ a ∈ support, coeff a := of_decide_eq_true h.2
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hp
    change 0 < Rat.castHom ℝ (∑ a ∈ support, coeff a) at hcast
    rwa [map_sum] at hcast

private def exampleSupport : Finset (Index 2 200) :=
  {![0,0], ![100,150], ![0,200]}

private def exampleCoeffs (a : Index 2 200) : ℚ :=
  if a = ![100,150] then -1 else if a = ![0,200] then 1 else 2

set_option maxRecDepth 4096 in
private theorem exampleCheck : checkPos exampleSupport exampleCoeffs = true := by
  decide +kernel

example {x : Fin 2 → ℝ} (hx : InUnitCube x) :
    0 < evaluate exampleSupport (fun a => (exampleCoeffs a : ℝ)) x :=
  checkPos_sound hx exampleCheck

end FivePointEnergy.PositiveDominance

