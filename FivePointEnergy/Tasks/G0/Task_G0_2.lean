module

public import FivePointEnergy.TaskStatements.G0
import SphericalGeometry.Foundation.Orthogonal
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # G0-2: the normalized representative and the containment theorem

Schwartz v4 Lemma 2.1, §2.3 and Theorem 3.2. Delivery for
`FivePointEnergy.Tasks.G0.Task_G0_2.proof`, target path `FivePointEnergy/Tasks/G0/Task_G0_2.lean`.

## Normalization (`normalize`)

Let `X` be a valid configuration and `N` the north pole.

1. Join two labels when their squared chord is at least `16/5`, that is, their chord is at least
   `4/√5`. The degree sum is even, so some label `v` has even degree (`exists_even_far`).
2. Among the other labels take `w` whose squared chord `c` to `X v` is smallest. Distinctness gives
   `0 < c < 4`, so `r = √(4/c − 1) > 0`. An orthogonal map sends `(X v, X w)` to
   `(N, inverseStereo (r, 0))` (`SphericalGeometry.exists_orthogonal_map_pair`). The other points
   become chart points `q j` with `‖q j‖ ≤ r`. Because `4/(1 + ‖q‖²) ≥ 16/5 ↔ ‖q‖ ≤ 1/2`, the
   number of chart points of norm at most `1/2` is the degree of `v` (`exists_pole_avatar`).
3. Sort the last three chart points by height with `Tuple.sort`. If the middle height is negative,
   apply the reflection `(x, y, z) ↦ (x, −y, z)` and reverse the last three labels
   (`exists_normalized_of_pole`).

## Containment (`containment`)

Write `w = 4 − u` for a squared chord `u`. Adding `30` to each pair of `G₅^♭` raises the energy by
`300`. After this shift every pair potential is nonnegative on `[0, 4]` (`shifted_nonneg`). For
`G₅^♭` this follows from
`w⁵ − 25w + 30 = (w − 3/2)²(w³ + 3w² + 27w/4 + 27/2) + 5w/16 − 3/8`.

The shifted energies of the bipyramid are `99, 120, 195, 387, 10518, 14361`. A north-pole chord
from a chart point of norm `ρ` has `w = 4ρ²/(1 + ρ²)`. This equals `36/13` at `ρ = 3/2` and
`16/5` at `ρ = 2`.

* If `‖p₀‖ > 2`, its north-pole term alone exceeds the threshold (`level_lt`).
* If `‖pⱼ‖ ≥ 3/2` for some `j ≥ 1`, then also `‖p₀‖ ≥ 3/2`. Together the two north-pole terms
  exceed the threshold (`level_lt_two_mul`). This case includes the boundary `3/2` (erratum
  S26-003).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace BigOperators

namespace FivePointEnergy.Tasks.G0.Task_G0_2

open FivePointEnergy FivePointEnergy.Contracts FivePointEnergy.TaskStatements.G0

/-! ## Congruence -/

/-- Congruence is transitive. -/
theorem congruent_trans {n : ℕ} {X Y Z : Config n} (h₁ : Congruent X Y) (h₂ : Congruent Y Z) :
    Congruent X Z := by
  obtain ⟨Q₁, σ₁, h₁⟩ := h₁
  obtain ⟨Q₂, σ₂, h₂⟩ := h₂
  exact ⟨Q₁.trans Q₂, σ₁.trans σ₂, fun i => by simp [h₁, h₂]⟩

/-- Relabelling the four chart points of an avatar. -/
theorem congruent_avatar_perm (q : Fin 4 → Plane) (π : Equiv.Perm (Fin 4)) :
    Congruent (avatar q) (avatar (q ∘ π)) := by
  refine ⟨LinearIsometryEquiv.refl ℝ E3, Equiv.Perm.viaFintypeEmbedding π.symm Fin.castSuccEmb,
    fun i => ?_⟩
  induction i using Fin.lastCases with
  | last =>
    rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range, avatar_last, avatar_last]
    · rfl
    · rintro ⟨j, hj⟩
      exact Fin.castSucc_ne_last j hj
  | cast j =>
    have h := Equiv.Perm.viaFintypeEmbedding_apply_image π.symm Fin.castSuccEmb j
    simp only [Fin.coe_castSuccEmb] at h
    simp [h]

/-! ## The far graph -/

/-- Labels whose squared chord is at least `16/5`. -/
private def farGraph (X : Config 5) : SimpleGraph (Fin 5) where
  Adj i j := i ≠ j ∧ 16 / 5 ≤ chordSq (X i) (X j)
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [chordSq_comm]; exact h.2⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

/-- Some label has even degree in the graph of chords of squared length at least `16/5`. -/
theorem exists_even_far (X : Config 5) :
    ∃ v : Fin 5, Even (Finset.univ.filter
      (fun u => v ≠ u ∧ 16 / 5 ≤ chordSq (X v) (X u))).card := by
  classical
  have h := (farGraph X).even_card_odd_degree_vertices
  by_contra hne
  simp only [not_exists, Nat.not_even_iff_odd] at hne
  have hall : (Finset.univ.filter fun v => Odd ((farGraph X).degree v)) = Finset.univ := by
    apply Finset.filter_true_of_mem
    intro v _
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    convert hne v using 3
    exact Iff.rfl
  rw [hall, Finset.card_univ, Fintype.card_fin] at h
  exact absurd h (by decide)

/-! ## The reflection `y ↦ -y` -/

def reflectPlane (a : Plane) : Plane := plane (a 0) (-(a 1))

theorem norm_reflectPlane (a : Plane) : ‖reflectPlane a‖ = ‖a‖ := by
  have h : ‖reflectPlane a‖ ^ 2 = ‖a‖ ^ 2 := by
    rw [plane_norm_sq, plane_norm_sq]
    simp [reflectPlane]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-- The orthogonal reflection `(x, y, z) ↦ (x, -y, z)`. -/
def reflect3 : E3 ≃ₗᵢ[ℝ] E3 :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun i : Fin 3 => if i = 1 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

theorem reflect3_vec3 (x y z : ℝ) :
    reflect3 (SphericalGeometry.vec3 x y z) = SphericalGeometry.vec3 x (-y) z := by
  ext i
  fin_cases i <;> simp [reflect3, LinearIsometryEquiv.piLpCongrRight_apply, SphericalGeometry.vec3]

theorem reflect3_inverseStereo (a : Plane) :
    reflect3 (inverseStereo a : E3) = (inverseStereo (reflectPlane a) : E3) := by
  rw [inverseStereo_val, inverseStereo_val, reflect3_vec3, norm_reflectPlane]
  simp [reflectPlane, neg_div]

theorem reflect3_northPole : reflect3 (northPole : E3) = (northPole : E3) := by
  rw [northPole_val, reflect3_vec3, neg_zero]

theorem congruent_avatar_reflect (q : Fin 4 → Plane) :
    Congruent (avatar q) (avatar (reflectPlane ∘ q)) := by
  refine ⟨reflect3, Equiv.refl _, fun i => ?_⟩
  induction i using Fin.lastCases with
  | last =>
    rw [avatar_last, Equiv.refl_apply, avatar_last]
    exact reflect3_northPole
  | cast j => simpa using reflect3_inverseStereo (q j)

/-! ## Energy -/

/-- The pairs among the first four labels, and the pairs with the last label. -/
theorem energy_split (F : ℝ → ℝ) (X : Config 5) :
    energy F X =
      (∑ i : Fin 4, ∑ j : Fin 4,
        if i < j then F (chordSq (X i.castSucc) (X j.castSucc)) else 0) +
      ∑ i : Fin 4, F (chordSq (X i.castSucc) (X (Fin.last 4))) := by
  simp [energy, Fin.sum_univ_castSucc, Finset.sum_add_distrib]

/-! ## Unit vectors and chart norms -/

theorem inner_eq_chordSq (p q : UnitSphere) :
    ⟪(p : E3), (q : E3)⟫_ℝ = 1 - chordSq p q / 2 := by
  rw [chordSq, dist_eq_norm, norm_sub_sq_real, SphericalGeometry.sphere_norm,
    SphericalGeometry.sphere_norm]
  ring

theorem eq_neg_of_chordSq_eq_four {p q : UnitSphere} (h : chordSq p q = 4) :
    (q : E3) = -(p : E3) := by
  have h1 : ‖(p : E3) + (q : E3)‖ ^ 2 = 0 := by
    rw [norm_add_sq_real, SphericalGeometry.sphere_norm, SphericalGeometry.sphere_norm,
      inner_eq_chordSq, h]
    ring
  have h2 : (p : E3) + (q : E3) = 0 :=
    norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h1)
  exact eq_neg_of_add_eq_zero_right h2

theorem norm_plane_zero {r : ℝ} (hr : 0 ≤ r) : ‖plane r 0‖ = r := by
  have h : ‖plane r 0‖ ^ 2 = r ^ 2 := by
    rw [plane_norm_sq]
    simp
  exact (pow_left_inj₀ (norm_nonneg _) hr two_ne_zero).mp h

theorem norm_le_of_pole_chord {a : Plane} {r : ℝ} (hr : 0 ≤ r)
    (h : 4 / (1 + r ^ 2) ≤ 4 / (1 + ‖a‖ ^ 2)) : ‖a‖ ≤ r := by
  have ha : (0 : ℝ) < 1 + ‖a‖ ^ 2 := by positivity
  have hb : (0 : ℝ) < 1 + r ^ 2 := by positivity
  rw [div_le_div_iff₀ hb ha] at h
  have h2 : ‖a‖ ^ 2 ≤ r ^ 2 := by linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hr two_ne_zero).mp h2

theorem norm_le_half_iff (a : Plane) : ‖a‖ ≤ 1 / 2 ↔ 16 / 5 ≤ 4 / (1 + ‖a‖ ^ 2) := by
  have ha : (0 : ℝ) < 1 + ‖a‖ ^ 2 := by positivity
  rw [le_div_iff₀ ha]
  constructor
  · intro h
    have h2 : ‖a‖ ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    nlinarith
  · intro h
    have h2 : ‖a‖ ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp h2

theorem evenAvatar_iff (q : Fin 4 → Plane) :
    evenAvatar q ↔ Even (Finset.univ.filter (fun j : Fin 4 => ‖q j‖ ≤ 1 / 2)).card := by
  unfold evenAvatar
  exact Iff.rfl

theorem evenAvatar_perm (q : Fin 4 → Plane) (π : Equiv.Perm (Fin 4)) :
    evenAvatar (q ∘ π) ↔ evenAvatar q := by
  rw [evenAvatar_iff, evenAvatar_iff]
  have h : (Finset.univ.filter (fun j : Fin 4 => ‖(q ∘ π) j‖ ≤ 1 / 2)).card =
      (Finset.univ.filter (fun j : Fin 4 => ‖q j‖ ≤ 1 / 2)).card :=
    Finset.card_equiv π (by simp)
  rw [h]

theorem evenAvatar_reflect (q : Fin 4 → Plane) :
    evenAvatar (reflectPlane ∘ q) ↔ evenAvatar q := by
  rw [evenAvatar_iff, evenAvatar_iff]
  simp only [Function.comp_apply, norm_reflectPlane]

/-! ## The even pole and the nearest point -/

/-- The even label goes to the north pole and its nearest neighbour to the positive axis. -/
theorem exists_pole_avatar (X : Config 5) (hX : Valid X) :
    ∃ q : Fin 4 → Plane, ∃ r : ℝ, 0 < r ∧ q 0 = plane r 0 ∧ (∀ j, ‖q j‖ ≤ r) ∧
      evenAvatar q ∧ Congruent X (avatar q) := by
  classical
  obtain ⟨v, hv⟩ := exists_even_far X
  have hne : (Finset.univ.erase v).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ v)]
    simp
  obtain ⟨w, hw, hwmin⟩ :=
    Finset.exists_min_image (Finset.univ.erase v) (fun u => chordSq (X v) (X u)) hne
  have hwv : w ≠ v := Finset.ne_of_mem_erase hw
  have hmin : ∀ u, u ≠ v → chordSq (X v) (X w) ≤ chordSq (X v) (X u) :=
    fun u hu => hwmin u (Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩)
  set c := chordSq (X v) (X w)
  have hc0 : 0 < c := chordSq_pos (fun h => hwv (hX h).symm)
  have hc4 : c < 4 := by
    by_contra h4
    have hall : ∀ u, u ≠ v → (X u : E3) = -(X v : E3) := by
      intro u hu
      apply eq_neg_of_chordSq_eq_four
      have := hmin u hu
      linarith [chordSq_le_four (X v) (X u)]
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < (Finset.univ.erase v).card by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v)]
      simp)
    apply hab
    apply hX
    apply Subtype.ext
    rw [hall a (Finset.ne_of_mem_erase ha), hall b (Finset.ne_of_mem_erase hb)]
  have hpos : 0 < 4 / c - 1 := by
    rw [sub_pos, lt_div_iff₀ hc0]
    linarith
  set r := Real.sqrt (4 / c - 1)
  have hr2 : r ^ 2 = 4 / c - 1 := Real.sq_sqrt hpos.le
  have hr0 : 0 < r := Real.sqrt_pos.mpr hpos
  have hA : chordSq (inverseStereo (plane r 0)) northPole = c := by
    rw [chordSq_inverseStereo_northPole, norm_plane_zero hr0.le, hr2]
    field_simp
    ring
  obtain ⟨Q, hQv, hQw⟩ := SphericalGeometry.exists_orthogonal_map_pair (X v : E3) (X w : E3)
    (northPole : E3) (inverseStereo (plane r 0) : E3)
    (by rw [SphericalGeometry.sphere_norm, SphericalGeometry.sphere_norm])
    (by rw [SphericalGeometry.sphere_norm, SphericalGeometry.sphere_norm])
    (by rw [inner_eq_chordSq, inner_eq_chordSq, chordSq_comm northPole, hA])
  set τ₁ : Equiv.Perm (Fin 5) := Equiv.swap (Fin.last 4) v with hτ₁
  set w' := τ₁ w with hw'def
  have hw' : w' ≠ Fin.last 4 := by
    intro h
    apply hwv
    rw [hw'def, hτ₁, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at h
    exact h
  set τ : Equiv.Perm (Fin 5) := (Equiv.swap 0 w').trans τ₁ with hτ
  have hτlast : τ (Fin.last 4) = v := by
    rw [hτ, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by decide) hw'.symm, hτ₁,
      Equiv.swap_apply_left]
  have hτ0 : τ 0 = w := by
    rw [hτ, Equiv.trans_apply, Equiv.swap_apply_left, hw'def, Equiv.swap_apply_self]
  set Y : Config 5 := fun i => SphericalGeometry.sphereOrthogonal Q (X (τ i))
  have hY : ∀ i, (Y i : E3) = Q (X (τ i)) := fun i => rfl
  have hYval : Valid Y := by
    intro i j h
    have h' : Q (X (τ i) : E3) = Q (X (τ j) : E3) := by rw [← hY, ← hY, h]
    exact τ.injective (hX (Subtype.ext (Q.injective h')))
  have hYlast : Y (Fin.last 4) = northPole := Subtype.ext (by rw [hY, hτlast, hQv])
  have hY0 : Y 0 = inverseStereo (plane r 0) := Subtype.ext (by rw [hY, hτ0, hQw])
  have hYne : ∀ j : Fin 4, Y j.castSucc ≠ northPole := by
    intro j h
    rw [← hYlast] at h
    exact Fin.castSucc_ne_last j (hYval h)
  choose q hq using fun j => exists_inverseStereo (hYne j)
  have hYq : Y = avatar q := by
    funext i
    induction i using Fin.lastCases with
    | last => rw [avatar_last, hYlast]
    | cast j => rw [avatar_castSucc, hq j]
  have hτne : ∀ j : Fin 4, τ j.castSucc ≠ v := by
    intro j h
    rw [← hτlast] at h
    exact Fin.castSucc_ne_last j (τ.injective h)
  have hchord : ∀ j : Fin 4,
      4 / (1 + ‖q j‖ ^ 2) = chordSq (X v) (X (τ j.castSucc)) := by
    intro j
    rw [← chordSq_inverseStereo_northPole, hq j, ← hYlast, chordSq, chordSq, hY, hY,
      LinearIsometryEquiv.dist_map, hτlast, dist_comm]
  refine ⟨q, r, hr0, ?_, ?_, ?_, ?_⟩
  · apply inverseStereo_injective
    rw [hq 0]
    simpa using hY0
  · intro j
    apply norm_le_of_pole_chord hr0.le
    rw [hchord j, hr2]
    have h1 := hmin _ (hτne j)
    have h2 : 4 / (1 + (4 / c - 1)) = c := by
      field_simp
      ring
    rw [h2]
    exact h1
  · rw [evenAvatar_iff]
    have hcount : (Finset.univ.filter (fun u => v ≠ u ∧ 16 / 5 ≤ chordSq (X v) (X u))) =
        (Finset.univ.filter (fun j : Fin 4 => ‖q j‖ ≤ 1 / 2)).map
          (Fin.castSuccEmb.trans τ.toEmbedding) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.trans_apply, Fin.coe_castSuccEmb, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨hvu, hP⟩
        have hi : τ.symm u ≠ Fin.last 4 := by
          intro h
          apply hvu
          rw [← hτlast, ← h, Equiv.apply_symm_apply]
        obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hi
        refine ⟨j, ?_, by rw [hj, Equiv.apply_symm_apply]⟩
        rw [norm_le_half_iff, hchord j, hj, Equiv.apply_symm_apply]
        exact hP
      · rintro ⟨j, hj, rfl⟩
        exact ⟨(hτne j).symm, by rw [← hchord j]; exact (norm_le_half_iff _).mp hj⟩
    rw [hcount, Finset.card_map] at hv
    exact hv
  · rw [← hYq]
    exact ⟨Q, τ.symm, fun i => by rw [hY, Equiv.apply_symm_apply]⟩

/-! ## Sorting by height and the reflection -/

/-- Sorting the last three chart points by height, after a reflection when needed. -/
theorem exists_normalized_of_pole (q : Fin 4 → Plane) (r : ℝ) (hr : 0 < r)
    (hq0 : q 0 = plane r 0) (hqr : ∀ j, ‖q j‖ ≤ r) (heven : evenAvatar q) :
    ∃ p, Normalized p ∧ Congruent (avatar q) (avatar p) := by
  classical
  set y : Fin 3 → ℝ := fun j => q j.succ 1
  set π3 := Tuple.sort y
  have hmono : Monotone (y ∘ π3) := Tuple.monotone_sort y
  set π4 : Equiv.Perm (Fin 4) := Equiv.Perm.decomposeFin.symm (0, π3) with hπ4
  have hπ0 : π4 0 = 0 := Equiv.Perm.decomposeFin_symm_apply_zero _ _
  have hπs : ∀ j : Fin 3, π4 j.succ = (π3 j).succ := by
    intro j
    rw [hπ4, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]
  set qs := q ∘ π4 with hqs
  have hqs0 : qs 0 = plane r 0 := by rw [hqs, Function.comp_apply, hπ0, hq0]
  have hqsy : ∀ j : Fin 3, qs j.succ 1 = y (π3 j) := by
    intro j
    rw [hqs, Function.comp_apply, hπs]
  have h1 : qs 1 1 = y (π3 0) := hqsy 0
  have h2 : qs 2 1 = y (π3 1) := hqsy 1
  have h3 : qs 3 1 = y (π3 2) := hqsy 2
  have h12 : qs 1 1 ≤ qs 2 1 := by
    rw [h1, h2]
    exact hmono (show (0 : Fin 3) ≤ 1 by decide)
  have h23 : qs 2 1 ≤ qs 3 1 := by
    rw [h2, h3]
    exact hmono (show (1 : Fin 3) ≤ 2 by decide)
  have hnorm0 : ‖plane r 0‖ = r := norm_plane_zero hr.le
  have heven_s : evenAvatar qs := (evenAvatar_perm q π4).mpr heven
  have hcong_s : Congruent (avatar q) (avatar qs) := congruent_avatar_perm q π4
  by_cases hmed : 0 ≤ qs 2 1
  · refine ⟨qs, ⟨heven_s, fun j => ?_, h12, h23, hmed, ?_, ?_⟩, hcong_s⟩
    · rw [hqs0, hnorm0]
      exact hqr _
    · rw [hqs0]
      exact hr
    · rw [hqs0]
      rfl
  · rw [not_le] at hmed
    set σ : Equiv.Perm (Fin 4) := Equiv.swap 1 3 with hσ
    set p := reflectPlane ∘ (qs ∘ σ) with hp
    have hp0 : p 0 = plane r 0 := by
      rw [hp, Function.comp_apply, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), hqs0]
      simp [reflectPlane]
    have hp1 : p 1 1 = -(qs 3 1) := by
      rw [hp, Function.comp_apply, Function.comp_apply, hσ, Equiv.swap_apply_left]
      rfl
    have hp2 : p 2 1 = -(qs 2 1) := by
      rw [hp, Function.comp_apply, Function.comp_apply, hσ,
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      rfl
    have hp3 : p 3 1 = -(qs 1 1) := by
      rw [hp, Function.comp_apply, Function.comp_apply, hσ, Equiv.swap_apply_right]
      rfl
    refine ⟨p, ⟨?_, fun j => ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hp, evenAvatar_reflect, evenAvatar_perm]
      exact heven_s
    · rw [hp0, hnorm0, hp, Function.comp_apply, norm_reflectPlane]
      exact hqr _
    · rw [hp1, hp2]
      linarith
    · rw [hp2, hp3]
      linarith
    · rw [hp2]
      linarith
    · rw [hp0]
      exact hr
    · rw [hp0]
      rfl
    · refine congruent_trans hcong_s (congruent_trans (congruent_avatar_perm qs σ) ?_)
      rw [hp]
      exact congruent_avatar_reflect (qs ∘ σ)

/-- Lemma 2.1 together with the normalization of §2.3. -/
theorem normalize (X : Config 5) (hX : Valid X) :
    ∃ p, Normalized p ∧ Congruent X (avatar p) := by
  obtain ⟨q, r, hr, hq0, hqr, heven, hcong⟩ := exists_pole_avatar X hX
  obtain ⟨p, hp, hcong'⟩ := exists_normalized_of_pole q r hr hq0 hqr heven
  exact ⟨p, hp, congruent_trans hcong hcong'⟩

/-! ## Energy thresholds -/

/-- The per-pair shift: `30` for `G₅^♭`, zero otherwise. -/
def shift : Auxiliary → ℝ
  | .g5Flat => 30
  | _ => 0

/-- The shifted pair potential, nonnegative on `[0, 4]`. -/
def shifted (a : Auxiliary) (u : ℝ) : ℝ := a.potential u + shift a

/-- The shifted energies of the triangular bipyramid. -/
def tbpLevel : Auxiliary → ℝ
  | .g4 => 99
  | .g5Flat => 120
  | .g5 => 195
  | .g6 => 387
  | .g10Sharp => 10518
  | .g10SharpSharp => 14361

theorem energy_shifted (a : Auxiliary) (X : Config 5) :
    energy (shifted a) X = energy a.potential X + 10 * shift a := by
  have h : energy (shifted a) X = energy a.potential X + shift a * energy (fun _ => 1) X := by
    simp only [energy, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [shifted]
  have h10 : energy (fun _ => (1 : ℝ)) X = 10 := by
    simp only [energy, Fin.sum_univ_five]
    norm_num [Fin.lt_def]
  rw [h, h10]
  ring

theorem energy_shifted_tbp (a : Auxiliary) : energy (shifted a) tbp = tbpLevel a := by
  rw [energy_tbp]
  cases a <;> norm_num [shifted, shift, tbpLevel, Auxiliary.potential, G]

/-- Every shifted pair potential is nonnegative for squared chords at most `4`. -/
theorem shifted_nonneg (a : Auxiliary) {u : ℝ} (hu : u ≤ 4) : 0 ≤ shifted a u := by
  have hw : 0 ≤ 4 - u := by linarith
  cases a <;> simp only [shifted, shift, Auxiliary.potential, G, pow_one, add_zero]
  · positivity
  · -- `w⁵ - 25 w + 30 ≥ 0` from the tangent of `w⁵` at `3/2`
    set w := 4 - u
    have hkey : w ^ 5 - 25 * w + 30 =
        (w - 3 / 2) ^ 2 * (w ^ 3 + 3 * w ^ 2 + 27 / 4 * w + 27 / 2) + (5 / 16 * w - 3 / 8) := by
      ring
    have hpos : 0 ≤ (w - 3 / 2) ^ 2 * (w ^ 3 + 3 * w ^ 2 + 27 / 4 * w + 27 / 2) := by positivity
    rcases le_total w (6 / 5) with h | h
    · have : 0 ≤ w ^ 5 := by positivity
      linarith
    · linarith
  · positivity
  · positivity
  · positivity
  · positivity

/-- Two chart points of norm at least `3/2` already exceed the threshold. -/
theorem level_lt_two_mul (a : Auxiliary) {u : ℝ} (hu : u ≤ 16 / 13) :
    tbpLevel a < 2 * shifted a u := by
  have hw : (36 / 13 : ℝ) ≤ 4 - u := by linarith
  have hw0 : (0 : ℝ) ≤ 36 / 13 := by norm_num
  have p2 := pow_le_pow_left₀ hw0 hw 2
  have p4 := pow_le_pow_left₀ hw0 hw 4
  have p5 := pow_le_pow_left₀ hw0 hw 5
  have p6 := pow_le_pow_left₀ hw0 hw 6
  have p10 := pow_le_pow_left₀ hw0 hw 10
  cases a <;> simp only [shifted, shift, tbpLevel, Auxiliary.potential, G, pow_one, add_zero]
  · norm_num at p4 ⊢
    linarith
  · have hw' : 0 ≤ 4 - u := by linarith
    have h5 : (36 / 13 : ℝ) ^ 4 * (4 - u) ≤ (4 - u) ^ 5 := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right p4 hw'
    norm_num at h5 ⊢
    nlinarith
  · norm_num at p5 ⊢
    linarith
  · norm_num at p6 ⊢
    linarith
  · norm_num at p2 p5 p10 ⊢
    linarith
  · norm_num at p2 p5 p10 ⊢
    linarith

/-- A first chart point of norm above `2` already exceeds the threshold. -/
theorem level_lt (a : Auxiliary) {u : ℝ} (hu : u ≤ 4 / 5) : tbpLevel a < shifted a u := by
  have hw : (16 / 5 : ℝ) ≤ 4 - u := by linarith
  have hw0 : (0 : ℝ) ≤ 16 / 5 := by norm_num
  have p2 := pow_le_pow_left₀ hw0 hw 2
  have p4 := pow_le_pow_left₀ hw0 hw 4
  have p5 := pow_le_pow_left₀ hw0 hw 5
  have p6 := pow_le_pow_left₀ hw0 hw 6
  have p10 := pow_le_pow_left₀ hw0 hw 10
  cases a <;> simp only [shifted, shift, tbpLevel, Auxiliary.potential, G, pow_one, add_zero]
  · norm_num at p4 ⊢
    linarith
  · have hw' : 0 ≤ 4 - u := by linarith
    have h5 : (16 / 5 : ℝ) ^ 4 * (4 - u) ≤ (4 - u) ^ 5 := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right p4 hw'
    norm_num at h5 ⊢
    nlinarith
  · norm_num at p5 ⊢
    linarith
  · norm_num at p6 ⊢
    linarith
  · norm_num at p2 p5 p10 ⊢
    linarith
  · norm_num at p2 p5 p10 ⊢
    linarith

/-- The shifted energy of an avatar dominates its north-pole chords. -/
theorem pole_sum_le (a : Auxiliary) (p : Fin 4 → Plane) :
    ∑ i : Fin 4, shifted a (4 / (1 + ‖p i‖ ^ 2)) ≤ energy (shifted a) (avatar p) := by
  rw [energy_split]
  have hfin : 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, if i < j then
      shifted a (chordSq (avatar p i.castSucc) (avatar p j.castSucc)) else 0 := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    split_ifs
    · exact shifted_nonneg a (chordSq_le_four _ _)
    · exact le_rfl
  have hpole : ∀ i : Fin 4, chordSq (avatar p i.castSucc) (avatar p (Fin.last 4)) =
      4 / (1 + ‖p i‖ ^ 2) := by
    intro i
    rw [avatar_castSucc, avatar_last, chordSq_inverseStereo_northPole]
  simp only [hpole]
  linarith

theorem pole_term_nonneg (a : Auxiliary) (b : Plane) :
    0 ≤ shifted a (4 / (1 + ‖b‖ ^ 2)) := by
  apply shifted_nonneg
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖b‖]

theorem pole_le_of_norm {b : Plane} {t : ℝ} (ht : 0 ≤ t) (hb : t ≤ ‖b‖) :
    4 / (1 + ‖b‖ ^ 2) ≤ 4 / (1 + t ^ 2) := by
  have h2 : t ^ 2 ≤ ‖b‖ ^ 2 := pow_le_pow_left₀ ht hb 2
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  linarith

/-- Theorem 3.2: the containment for all six auxiliary potentials. -/
theorem containment : Containment := by
  intro a X hX hE
  obtain ⟨p, ⟨heven, hle, h12, h23, hmed, hpos, hp01⟩, hcong⟩ := normalize X hX
  have hE' : energy (shifted a) (avatar p) ≤ tbpLevel a := by
    rw [← energy_shifted_tbp, energy_shifted, energy_shifted, ← energy_congruent _ hcong]
    linarith
  have hsum := pole_sum_le a p
  have hnn : ∀ i, 0 ≤ shifted a (4 / (1 + ‖p i‖ ^ 2)) := fun i => pole_term_nonneg a (p i)
  have hnorm0 : ‖p 0‖ = p 0 0 := by
    have h : ‖p 0‖ ^ 2 = p 0 0 ^ 2 := by
      rw [plane_norm_sq, hp01]
      ring
    exact (pow_left_inj₀ (norm_nonneg _) hpos.le two_ne_zero).mp h
  have hsplit : ∀ j : Fin 3, shifted a (4 / (1 + ‖p 0‖ ^ 2)) +
      shifted a (4 / (1 + ‖p j.succ‖ ^ 2)) ≤ ∑ i : Fin 4, shifted a (4 / (1 + ‖p i‖ ^ 2)) := by
    intro j
    rw [Fin.sum_univ_succ]
    have := Finset.single_le_sum (f := fun k : Fin 3 => shifted a (4 / (1 + ‖p k.succ‖ ^ 2)))
      (fun k _ => hnn k.succ) (Finset.mem_univ j)
    linarith
  have hfirst :
      shifted a (4 / (1 + ‖p 0‖ ^ 2)) ≤ ∑ i : Fin 4, shifted a (4 / (1 + ‖p i‖ ^ 2)) := by
    have := hsplit 0
    linarith [hnn (Fin.succ 0)]
  refine ⟨p, ⟨heven, fun j => ⟨hle j, ?_⟩, h12, h23, hmed, hpos, ?_, hp01⟩, hcong⟩
  · by_contra hj
    rw [not_lt] at hj
    have h0 : (3 / 2 : ℝ) ≤ ‖p 0‖ := le_trans hj (hle j)
    have hu0 := pole_le_of_norm (by norm_num) h0
    have huj := pole_le_of_norm (by norm_num) hj
    norm_num at hu0 huj
    have l0 := level_lt_two_mul a hu0
    have lj := level_lt_two_mul a huj
    have := hsplit j
    linarith
  · by_contra h2
    rw [not_le] at h2
    have h0 : (2 : ℝ) ≤ ‖p 0‖ := by rw [hnorm0]; exact h2.le
    have hlt : 4 / (1 + ‖p 0‖ ^ 2) ≤ 4 / 5 := by
      have := pole_le_of_norm (by norm_num) h0
      norm_num at this
      exact this
    have := level_lt a hlt
    linarith

/-- G0-2: the normalized representative and the containment theorem. -/
theorem proof : G0_2 := ⟨normalize, containment⟩

end FivePointEnergy.Tasks.G0.Task_G0_2
