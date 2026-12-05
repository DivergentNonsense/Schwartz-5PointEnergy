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

namespace FivePointEnergy.Tasks.G6.SquarePyramidBound

open FivePointEnergy FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open Batches.g4_root0_0022020.PairInterval
  (Interval chord_base_eq_dot mulBounds mulBounds_mem pairResidual sumPairs sumPairs_eq tangent_bound)

def opposite (b : Block) (i j : Fin 4) (k : Fin 3) : Interval :=
  ((TightPairBounds.stereo (b i) k).1 + (TightPairBounds.stereo (b j) k).1,
   (TightPairBounds.stereo (b i) k).2 + (TightPairBounds.stereo (b j) k).2)

def horizontal (b : Block) : ℚ :=
  (mulBounds (opposite b 0 2 0) (opposite b 1 3 0)).1 +
  (mulBounds (opposite b 0 2 1) (opposite b 1 3 1)).1

def midpoint (i : Interval) : ℚ := (i.1 + i.2) / 2

def tangent (tp tq ta : ℚ) (i j : Fin 5) : ℚ :=
  if j = 4 then (if i = 0 ∨ i = 2 then tp else tq)
  else if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then 0 else ta

def residues (b : Block) (tp tq ta : ℚ) : ℚ :=
  sumPairs (fun i j => pairResidual (tangent tp tq ta i j) (TightPairBounds.pairBounds b i j))

def model {R : Type*} [CommRing R] (c sp sq sa d p q : R) : R :=
  c + sp * (4 + 2*p) + sq * (4 + 2*q) + sa * (8 + 2*(p*q + d))

/-- Check three nonnegative supports, using the midpoint of each group's average base. -/
def check (b : Block) : Bool :=
  let p := opposite b 0 2 2
  let q := opposite b 1 3 2
  let d := horizontal b
  let tp := max 0 (2 + midpoint p)
  let tq := max 0 (2 + midpoint q)
  let ta := max 0 (2 + (midpoint p * midpoint q + d) / 2)
  let f := model (residues b tp tq ta) (4*tp^3) (4*tq^3) (4*ta^3) d
  decide (99 < f p.1 q.1 ∧ 99 < f p.1 q.2 ∧ 99 < f p.2 q.1 ∧ 99 < f p.2 q.2)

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

private theorem pair_bound {b : Block} {x : Configuration} (hx : Contains b x)
    (i j : Fin 5) {t : ℚ} (ht : 0 ≤ t) :
    let X := avatar (parametersOf x)
    let u := 4 - chordSq (X i) (X j)
    (pairResidual t (TightPairBounds.pairBounds b i j) : ℝ) ≤
      u ^ 4 - 4 * (t : ℝ)^3 * u := by
  intro X u
  have h := TightPairBounds.pairBounds_mem hx i j
  have hu : 0 ≤ u := sub_nonneg.mpr (chordSq_le_four _ _)
  have h' := tangent_bound (Rat.cast_nonneg.mpr ht) hu h.1 h.2
  simpa only [pairResidual, Rat.cast_sub, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_mul,
    Rat.cast_max, Rat.cast_min, PotentialId.potential, Contracts.Auxiliary.potential, G, sub_sub_cancel] using h'

private theorem energy_bound {b : Block} {x : Configuration} (hx : Contains b x)
    {tp tq ta : ℚ} (htp : 0 ≤ tp) (htq : 0 ≤ tq) (hta : 0 ≤ ta) :
    let X := avatar (parametersOf x)
    let P (k : Fin 3) := (X 0 : E3) k + (X 2 : E3) k
    let Q (k : Fin 3) := (X 1 : E3) k + (X 3 : E3) k
    model (residues b tp tq ta : ℝ) (4*(tp : ℝ)^3) (4*(tq : ℝ)^3) (4*(ta : ℝ)^3)
      (P 0*Q 0 + P 1*Q 1) (P 2) (Q 2) ≤ energy PotentialId.g4.potential X := by
  intro X P Q
  let u (i j : Fin 5) := 4 - chordSq (X i) (X j)
  have hs (i j : Fin 5) : 0 ≤ tangent tp tq ta i j := by
    unfold tangent
    split_ifs <;> first | assumption | exact le_rfl
  have hp (i j : Fin 5) := pair_bound hx i j (hs i j)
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
  have hE : energy PotentialId.g4.potential X = sumPairs (fun i j => u i j ^ 4) := by
    rw [sumPairs_eq]
    rfl
  rw [hE]
  simp only [residues, sumPairs, Rat.cast_add, model]
  have hE' := hsum
  norm_num [tangent] at hE' ⊢
  dsimp only [P, Q, u, X] at hP hQ hA ⊢
  linear_combination hE' - (4 * (tp : ℝ)^3) * hP - (4 * (tq : ℝ)^3) * hQ -
    (4 * (ta : ℝ)^3) * hA

theorem sound {b : Block} (h : check b = true) : StrictOnBlock .g4 b := by
  let p := opposite b 0 2 2
  let q := opposite b 1 3 2
  let d := horizontal b
  let tp := max 0 (2 + midpoint p)
  let tq := max 0 (2 + midpoint q)
  let ta := max 0 (2 + (midpoint p * midpoint q + d) / 2)
  let f := model (residues b tp tq ta) (4*tp^3) (4*tq^3) (4*ta^3) d
  change decide (99 < f p.1 q.1 ∧ 99 < f p.1 q.2 ∧ 99 < f p.2 q.1 ∧ 99 < f p.2 q.2) = true at h
  obtain ⟨h₀,h₁,h₂,h₃⟩ := of_decide_eq_true h
  intro x hx _
  let X := avatar (parametersOf x)
  let P (k : Fin 3) := (X 0 : E3) k + (X 2 : E3) k
  let Q (k : Fin 3) := (X 1 : E3) k + (X 3 : E3) k
  have hbP (k : Fin 3) := opposite_mem hx 0 2 k
  have hbQ (k : Fin 3) := opposite_mem hx 1 3 k
  have hd : (d : ℝ) ≤ P 0*Q 0 + P 1*Q 1 := by
    simp only [d, horizontal, Rat.cast_add]
    exact add_le_add (mulBounds_mem (hbP 0) (hbQ 0)).1 (mulBounds_mem (hbP 1) (hbQ 1)).1
  let g := model (residues b tp tq ta : ℝ) (4*(tp : ℝ)^3) (4*(tq : ℝ)^3) (4*(ta : ℝ)^3) (d : ℝ)
  have cast (s t : ℚ) : (f s t : ℝ) = g s t := by
    simp only [f, g, model, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_pow]
  have step (s t : ℚ) (ht : 99 < f s t) : (99 : ℝ) < g s t := by
    rw [← cast]
    exact_mod_cast ht
  have hs := corners (hbP 2).1 (hbP 2).2 (hbQ 2).1 (hbQ 2).2
    (step _ _ h₀) (step _ _ h₁) (step _ _ h₂) (step _ _ h₃)
  have hp0 : 0 ≤ tp := le_max_left _ _
  have hq0 : 0 ≤ tq := le_max_left _ _
  have ha0 : 0 ≤ ta := le_max_left _ _
  have hE := energy_bound hx hp0 hq0 ha0
  have hsA : 0 ≤ (4 : ℝ)*(ta : ℝ)^3 := by positivity [show (0 : ℝ) ≤ ta from Rat.cast_nonneg.mpr ha0]
  have hg : g (P 2) (Q 2) ≤ energy PotentialId.g4.potential X := by
    refine le_trans ?_ hE
    dsimp only [g, model]
    gcongr
  change energy PotentialId.g4.potential tbp < energy PotentialId.g4.potential X
  rw [PotentialId.tbpEnergy_eq]
  exact hs.trans_le hg

end FivePointEnergy.Tasks.G6.SquarePyramidBound
