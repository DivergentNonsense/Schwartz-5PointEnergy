module

public import FivePointEnergy.Tasks.G6.TightPairBounds
import all FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.PairInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Group the four adjacent edges and the north edges of the two opposite
pairs. This retains the correlation of the two opposite-pair heights. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.GroupedOppositeBound

open FivePointEnergy FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open Batches.g4_root0_0022020.PairInterval
  (Interval chord_base_eq_dot mulBounds mulBounds_mem residualQ residual_le slopeQ slope_cast
    value_cast tbpQ tbp_cast sumPairs sumPairs_eq)

def opposite (b : Block) (i j : Fin 4) (k : Fin 3) : Interval :=
  ((TightPairBounds.stereo (b i) k).1 + (TightPairBounds.stereo (b j) k).1,
   (TightPairBounds.stereo (b i) k).2 + (TightPairBounds.stereo (b j) k).2)

def horizontal (b : Block) : Interval :=
  let x := mulBounds (opposite b 0 2 0) (opposite b 1 3 0)
  let y := mulBounds (opposite b 0 2 1) (opposite b 1 3 1)
  (x.1 + y.1, x.2 + y.2)

def tangent (tp tq ta : ℚ) (i j : Fin 5) : ℚ :=
  if j = 4 then (if i = 0 ∨ i = 2 then tp else tq)
  else if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then 0 else ta

def residues (potential : PotentialId) (b : Block) (tp tq ta : ℚ) : ℚ :=
  sumPairs (fun i j => let t := tangent tp tq ta i j
    residualQ potential t (slopeQ potential t) (TightPairBounds.pairBounds b i j)) +
  slopeQ potential 0 * ((TightPairBounds.pairBounds b 0 2).2 +
    (TightPairBounds.pairBounds b 1 3).2)

def model {R : Type*} [CommRing R] (c sp sq sa d p q : R) : R :=
  c + sp * (4 + 2*p) + sq * (4 + 2*q) + sa * (8 + 2*(p*q + d))

/-- Check supports for the two pairs of north edges and for the four adjacent edges. -/
def check (potential : PotentialId) (b : Block) (tp tq ta : ℚ) : Bool :=
  let p := opposite b 0 2 2
  let q := opposite b 1 3 2
  let horiz := horizontal b
  let d := if 0 ≤ slopeQ potential ta then horiz.1 else horiz.2
  let f := model (residues potential b tp tq ta) (slopeQ potential tp)
    (slopeQ potential tq) (slopeQ potential ta) d
  decide (0 ≤ tp ∧ 0 ≤ tq ∧ 0 ≤ ta ∧ tbpQ potential < f p.1 q.1 ∧ tbpQ potential < f p.1 q.2 ∧ tbpQ potential < f p.2 q.1 ∧ tbpQ potential < f p.2 q.2)

private theorem linear_bound {l u t c s k : ℝ} (hl : l ≤ t) (hu : t ≤ u)
    (ha : k < c + s*l) (hb : k < c + s*u) : k < c + s*t := by
  by_cases hs : 0 ≤ s
  · linarith only [ha, mul_le_mul_of_nonneg_left hl hs]
  · linarith only [hb, mul_le_mul_of_nonpos_left hu (le_of_not_ge hs)]

private theorem corners {a b c d p q k r sp sq sa v : ℝ}
    (ha : a ≤ p) (hb : p ≤ b) (hc : c ≤ q) (hd : q ≤ d)
    (h₀ : k < model r sp sq sa v a c) (h₁ : k < model r sp sq sa v a d)
    (h₂ : k < model r sp sq sa v b c) (h₃ : k < model r sp sq sa v b d) :
    k < model r sp sq sa v p q := by
  have hp (s t : ℝ) : model r sp sq sa v s t = model r sp sq sa v 0 t +
      (2*sp + 2*sa*t)*s := by simp only [model]; ring
  have hq (s t : ℝ) : model r sp sq sa v s t = model r sp sq sa v s 0 +
      (2*sq + 2*sa*s)*t := by simp only [model]; ring
  have h₄ : k < model r sp sq sa v p c := by
    rw [hp a c] at h₀
    rw [hp b c] at h₂
    rw [hp p c]
    exact linear_bound ha hb h₀ h₂
  have h₅ : k < model r sp sq sa v p d := by
    rw [hp a d] at h₁
    rw [hp b d] at h₃
    rw [hp p d]
    exact linear_bound ha hb h₁ h₃
  rw [hq p c] at h₄
  rw [hq p d] at h₅
  rw [hq p q]
  exact linear_bound hc hd h₄ h₅

private theorem opposite_mem {b : Block} {x : Configuration} (hx : Contains b x)
    (i j : Fin 4) (k : Fin 3) :
    let X := avatar (parametersOf x)
    ((opposite b i j k).1 : ℝ) ≤ (X i.castSucc : E3) k + (X j.castSucc : E3) k ∧
    (X i.castSucc : E3) k + (X j.castSucc : E3) k ≤ ((opposite b i j k).2 : ℝ) := by
  have hi := TightPairBounds.stereo_mem (hx i) k
  have hj := TightPairBounds.stereo_mem (hx j) k
  simp only [opposite, avatar_castSucc, parametersOf, Rat.cast_add]
  exact ⟨add_le_add hi.1 hj.1, add_le_add hi.2 hj.2⟩

private theorem north_base (a : UnitSphere) :
    4 - chordSq a northPole = 2 + 2 * (a : E3) 2 := by
  rw [chord_base_eq_dot, northPole_val]
  norm_num [SphericalGeometry.vec3]

private theorem pair_bound (potential : PotentialId) {b : Block}
    {x : Configuration} (hx : Contains b x) (i j : Fin 5) {t : ℚ} (ht : 0 ≤ t) :
    let X := avatar (parametersOf x)
    let u := 4 - chordSq (X i) (X j)
    (residualQ potential t (slopeQ potential t) (TightPairBounds.pairBounds b i j) : ℝ) ≤
      potential.potential (chordSq (X i) (X j)) - PairTangent.slope potential (t : ℝ) * u := by
  intro X u
  have h := TightPairBounds.pairBounds_mem hx i j
  have hu : 0 ≤ u := sub_nonneg.mpr (chordSq_le_four _ _)
  have h' := residual_le potential (Rat.cast_nonneg.mpr ht) hu h.1 h.2
  simpa only [residualQ, Rat.cast_sub, Rat.cast_mul, Rat.cast_max, Rat.cast_min,
    value_cast, slope_cast, u, sub_sub_cancel] using h'

private theorem energy_bound (potential : PotentialId) {b : Block} {x : Configuration} (hx : Contains b x)
    {tp tq ta : ℚ} (htp : 0 ≤ tp) (htq : 0 ≤ tq) (hta : 0 ≤ ta) :
    let X := avatar (parametersOf x)
    let P (k : Fin 3) := (X 0 : E3) k + (X 2 : E3) k
    let Q (k : Fin 3) := (X 1 : E3) k + (X 3 : E3) k
    model (residues potential b tp tq ta : ℝ) (PairTangent.slope potential (tp : ℝ))
      (PairTangent.slope potential (tq : ℝ)) (PairTangent.slope potential (ta : ℝ))
      (P 0*Q 0 + P 1*Q 1) (P 2) (Q 2) ≤ energy potential.potential X := by
  intro X P Q
  let u (i j : Fin 5) := 4 - chordSq (X i) (X j)
  have hs (i j : Fin 5) : 0 ≤ tangent tp tq ta i j := by
    unfold tangent
    split_ifs <;> first | assumption | exact le_rfl
  have hp (i j : Fin 5) := pair_bound potential hx i j (hs i j)
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add (add_le_add (add_le_add (hp 0 1) (hp 0 2)) (hp 0 3))
    (hp 0 4)) (hp 1 2)) (hp 1 3)) (hp 1 4)) (hp 2 3)) (hp 2 4)) (hp 3 4)
  have hP : u 0 4 + u 2 4 = 4 + 2 * P 2 := by
    change 4 - chordSq (X 0) northPole + (4 - chordSq (X 2) northPole) = _
    rw [north_base, north_base]
    dsimp [P]
    ring
  have hQ : u 1 4 + u 3 4 = 4 + 2 * Q 2 := by
    change 4 - chordSq (X 1) northPole + (4 - chordSq (X 3) northPole) = _
    rw [north_base, north_base]
    dsimp [Q]
    ring
  have hA : u 0 1 + u 0 3 + u 1 2 + u 2 3 =
      8 + 2 * (P 2 * Q 2 + (P 0 * Q 0 + P 1 * Q 1)) := by
    dsimp only [u, P, Q]
    rw [chord_base_eq_dot, chord_base_eq_dot, chord_base_eq_dot, chord_base_eq_dot]
    ring
  have hE : energy potential.potential X = sumPairs (fun i j => potential.potential (chordSq (X i) (X j))) := by
    rw [sumPairs_eq]
    rfl
  have hs0 : PairTangent.slope potential 0 ≤ 0 := by
    cases potential <;> norm_num [PairTangent.slope]
  have ho : PairTangent.slope potential 0 * (((TightPairBounds.pairBounds b 0 2).2 : ℝ) +
      (TightPairBounds.pairBounds b 1 3).2) ≤ PairTangent.slope potential 0 * (u 0 2 + u 1 3) :=
    mul_le_mul_of_nonpos_left (add_le_add (TightPairBounds.pairBounds_mem hx 0 2).2
      (TightPairBounds.pairBounds_mem hx 1 3).2) hs0
  rw [hE]
  simp only [residues, sumPairs, Rat.cast_add, Rat.cast_mul, slope_cast, model]
  have hE' := hsum
  norm_num [tangent] at hE' ⊢
  dsimp only [P, Q, u, X] at hP hQ hA ho ⊢
  linear_combination hE' + ho - (PairTangent.slope potential (tp : ℝ)) * hP - (PairTangent.slope potential (tq : ℝ)) * hQ -
    (PairTangent.slope potential (ta : ℝ)) * hA

theorem sound (potential : PotentialId) {b : Block} {tp tq ta : ℚ}
    (h : check potential b tp tq ta = true) : StrictOnBlock potential b := by
  let p := opposite b 0 2 2
  let q := opposite b 1 3 2
  let horiz := horizontal b
  let d := if 0 ≤ slopeQ potential ta then horiz.1 else horiz.2
  let f := model (residues potential b tp tq ta) (slopeQ potential tp)
    (slopeQ potential tq) (slopeQ potential ta) d
  change decide (0 ≤ tp ∧ 0 ≤ tq ∧ 0 ≤ ta ∧ tbpQ potential < f p.1 q.1 ∧ tbpQ potential < f p.1 q.2 ∧ tbpQ potential < f p.2 q.1 ∧ tbpQ potential < f p.2 q.2) = true at h
  obtain ⟨hp0,hq0,ha0,h₀,h₁,h₂,h₃⟩ := of_decide_eq_true h
  intro x hx _
  let X := avatar (parametersOf x)
  let P (k : Fin 3) := (X 0 : E3) k + (X 2 : E3) k
  let Q (k : Fin 3) := (X 1 : E3) k + (X 3 : E3) k
  have hbP (k : Fin 3) := opposite_mem hx 0 2 k
  have hbQ (k : Fin 3) := opposite_mem hx 1 3 k
  have hh : ((horizontal b).1 : ℝ) ≤ P 0*Q 0 + P 1*Q 1 ∧
      P 0*Q 0 + P 1*Q 1 ≤ ((horizontal b).2 : ℝ) := by
    simp only [horizontal, Rat.cast_add]
    exact ⟨add_le_add (mulBounds_mem (hbP 0) (hbQ 0)).1 (mulBounds_mem (hbP 1) (hbQ 1)).1,
      add_le_add (mulBounds_mem (hbP 0) (hbQ 0)).2 (mulBounds_mem (hbP 1) (hbQ 1)).2⟩
  let g := model (residues potential b tp tq ta : ℝ) (PairTangent.slope potential (tp : ℝ))
      (PairTangent.slope potential (tq : ℝ)) (PairTangent.slope potential (ta : ℝ)) (d : ℝ)
  have cast (s t : ℚ) : (f s t : ℝ) = g s t := by
    simp only [f, g, model, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, slope_cast]
  have step (s t : ℚ) (ht : tbpQ potential < f s t) : (tbpQ potential : ℝ) < g s t := by
    rw [← cast]
    exact_mod_cast ht
  have hs := corners (hbP 2).1 (hbP 2).2 (hbQ 2).1 (hbQ 2).2
    (step _ _ h₀) (step _ _ h₁) (step _ _ h₂) (step _ _ h₃)
  have hE := energy_bound potential hx hp0 hq0 ha0
  let sa := PairTangent.slope potential (ta : ℝ)
  have hsa_cast : (slopeQ potential ta : ℝ) = sa := slope_cast potential ta
  have hb : sa * (d : ℝ) ≤ sa * (P 0*Q 0 + P 1*Q 1) := by
    by_cases hs0 : 0 ≤ slopeQ potential ta
    · have hs' : 0 ≤ sa := hsa_cast ▸ Rat.cast_nonneg.mpr hs0
      simpa only [d, ite_eq_left hs0, horiz] using mul_le_mul_of_nonneg_left hh.1 hs'
    · have hs' : sa ≤ 0 := hsa_cast ▸ Rat.cast_nonpos.mpr (le_of_not_ge hs0)
      simpa only [d, ite_eq_right hs0, horiz] using mul_le_mul_of_nonpos_left hh.2 hs'
  have hg : g (P 2) (Q 2) ≤ energy potential.potential X := by
    refine le_trans ?_ hE
    dsimp only [g, model]
    dsimp only [sa] at hb
    linear_combination 2 * hb
  change energy potential.potential tbp < energy potential.potential X
  rw [← tbp_cast]
  exact hs.trans_le hg

end FivePointEnergy.Tasks.G6.GroupedOppositeBound
