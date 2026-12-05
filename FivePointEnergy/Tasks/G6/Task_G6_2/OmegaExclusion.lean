module

public import FivePointEnergy.TaskStatements.G6
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The C2 region leaf (Schwartz v4, §10.2, Ingredient 2)
Tests A–D exclude a closed almost acceptable box from `Ω*`, hence from `Ω ⊆ Ω*`.
Each coordinate interval of such a box has endpoints of one sign, so the squared norm of a
component lies between the vertex values `minNormSq` and `maxNormSq`. The tests are stated
for any parameters obeying these bounds and the height intervals, so that the cubic case on
`Ω* \ Ω₀` uses the same parity, norm and ordering arguments.
-/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Task_G6_2.OmegaExclusion

open FivePointEnergy.G6
open FivePointEnergy.TaskStatements.G6

/-! ### Vertex bounds for squared norms -/

private theorem sq_le_max_sq {lo hi t : ℝ} (hlo : lo ≤ t) (hhi : t ≤ hi) :
    t ^ 2 ≤ max (lo ^ 2) (hi ^ 2) := by
  rcases le_total 0 t with h | h
  · exact le_max_of_le_right (by nlinarith)
  · exact le_max_of_le_left (by nlinarith)

private theorem min_sq_le_sq {lo hi t : ℝ} (hlo : lo ≤ t) (hhi : t ≤ hi)
    (hsign : 0 ≤ lo * hi) : min (lo ^ 2) (hi ^ 2) ≤ t ^ 2 := by
  rcases le_or_gt 0 lo with h | h
  · exact min_le_of_left_le (by nlinarith)
  · have hhi0 : hi ≤ 0 := by nlinarith
    exact min_le_of_right_le (by nlinarith)

/-- Both coordinate intervals of each component of an almost acceptable box have endpoints
of one sign. -/
theorem endpoints_sameSign {b : Block} (hb : AlmostAcceptable b) (j : Fin 4) :
    0 ≤ (b j).xlo * (b j).xhi ∧ 0 ≤ (b j).ylo * (b j).yhi := by
  obtain ⟨hy0, -, hx0, hx01, -, hrest⟩ := hb
  induction j using Fin.cases with
  | zero => exact ⟨mul_nonneg hx0 (hx0.trans hx01), by rw [hy0, zero_mul]⟩
  | succ k =>
    obtain ⟨-, -, -, -, -, -, -, -, hx, hy⟩ := hrest k
    exact ⟨hx, hy⟩

/-- The Vertex Norm Property of v4 §10.1: the squared norm of each component is bounded by
its extreme vertex values. This is also the last conjunct of G6-1's
`PredivisionAndNormBounds`. -/
theorem vertexNormSq_bounds : ∀ b, AlmostAcceptable b → ∀ x, Contains b x → ∀ j : Fin 4,
    (minNormSq (b j) : ℝ) ≤ ‖parametersOf x j‖ ^ 2 ∧
      ‖parametersOf x j‖ ^ 2 ≤ (maxNormSq (b j) : ℝ) := by
  intro b hb x hx j
  obtain ⟨hxl, hxu, hyl, hyu⟩ := hx j
  obtain ⟨sx, sy⟩ := endpoints_sameSign hb j
  have sx' : (0 : ℝ) ≤ ((b j).xlo : ℝ) * ((b j).xhi : ℝ) := by exact_mod_cast sx
  have sy' : (0 : ℝ) ≤ ((b j).ylo : ℝ) * ((b j).yhi : ℝ) := by exact_mod_cast sy
  have hn : ‖parametersOf x j‖ ^ 2 = (x j).1 ^ 2 + (x j).2 ^ 2 := plane_norm_sq _
  rw [hn, minNormSq, maxNormSq]
  push_cast
  exact ⟨add_le_add (min_sq_le_sq hxl hxu sx') (min_sq_le_sq hyl hyu sy'),
    add_le_add (sq_le_max_sq hxl hxu) (sq_le_max_sq hyl hyu)⟩

/-! ### Tests A–D -/

/-- Test A. When every component is classified strictly inside or outside radius `1/2` and
an odd number lie inside, the parity condition of `Ω*` fails. -/
theorem not_evenAvatar_of_parityFails {b : Block} {p : Parameters}
    (hnorm : ∀ j, (minNormSq (b j) : ℝ) ≤ ‖p j‖ ^ 2 ∧ ‖p j‖ ^ 2 ≤ (maxNormSq (b j) : ℝ))
    (hpar : parityFails b) : ¬ evenAvatar p := by
  unfold parityFails at hpar
  obtain ⟨hodd, hcard⟩ := hpar
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin 4 => maxNormSq (b i) < 1 / 4)
      (Finset.univ.filter fun i : Fin 4 => 1 / 4 < minNormSq (b i)) := by
    rw [Finset.disjoint_filter]
    intro i _ hin hout
    have hle : minNormSq (b i) ≤ maxNormSq (b i) := add_le_add min_le_max min_le_max
    linarith
  have hunion : (Finset.univ.filter fun i : Fin 4 => maxNormSq (b i) < 1 / 4) ∪
      (Finset.univ.filter fun i : Fin 4 => 1 / 4 < minNormSq (b i)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hdisj, hcard, Fintype.card_fin]
  have hclass : ∀ i, maxNormSq (b i) < 1 / 4 ∨ 1 / 4 < minNormSq (b i) := by
    intro i
    have hi := hunion ▸ Finset.mem_univ i
    simpa only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] using hi
  have hiff : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      ‖p i‖ ≤ (1 : ℝ) / 2 ↔ maxNormSq (b i) < 1 / 4 := by
    intro i _
    obtain ⟨hlo, hhi⟩ := hnorm i
    constructor
    · intro hle
      refine (hclass i).resolve_right fun hout => ?_
      have hout' := (Rat.cast_lt (K := ℝ)).mpr hout
      push_cast at hout'
      nlinarith [norm_nonneg (p i)]
    · intro hin
      have hin' := (Rat.cast_lt (K := ℝ)).mpr hin
      push_cast at hin'
      nlinarith [norm_nonneg (p i)]
  intro heven
  unfold evenAvatar at heven
  rw [Finset.filter_congr hiff, Nat.even_iff] at heven
  omega

/-- Tests A–D for any parameters whose component norms and heights obey the bounds of `b`. -/
theorem notMem_omegaStar_of_outsideOmega {b : Block} {p : Parameters}
    (hnorm : ∀ j, (minNormSq (b j) : ℝ) ≤ ‖p j‖ ^ 2 ∧ ‖p j‖ ^ 2 ≤ (maxNormSq (b j) : ℝ))
    (hheight : ∀ j, ((b j).ylo : ℝ) ≤ p j 1 ∧ p j 1 ≤ ((b j).yhi : ℝ))
    (hout : outsideOmega b) : p ∉ omegaStar := by
  rintro ⟨heven, hnorms, h12, h23, h2, -⟩
  rcases hout with hpar | ⟨j, hj⟩ | ⟨j, hj⟩ | hd | hd | hd | hd
  · -- Test A: the number of components inside radius `1/2` is odd.
    exact not_evenAvatar_of_parityFails hnorm hpar heven
  · -- Test B: some later component is longer than the first.
    have hj' : (maxNormSq (b 0) : ℝ) < (minNormSq (b j.succ) : ℝ) := by exact_mod_cast hj
    have h0 := (hnorm 0).2
    have hjs := (hnorm j.succ).1
    have hle := (hnorms j).1
    nlinarith [norm_nonneg (p 0), norm_nonneg (p j.succ)]
  · -- Test C: some later component has norm at least `3/2`.
    have hj' := (Rat.cast_le (K := ℝ)).mpr hj
    push_cast at hj'
    have hjs := (hnorm j.succ).1
    have hlt := (hnorms j).2
    nlinarith [norm_nonneg (p j.succ)]
  -- Test D: the heights `p 1 1 ≤ p 2 1 ≤ p 3 1` and `0 ≤ p 2 1` fail.
  · have hd' : ((b 2).yhi : ℝ) < 0 := by exact_mod_cast hd
    linarith [(hheight 2).2]
  · have hd' : ((b 3).yhi : ℝ) < ((b 2).ylo : ℝ) := by exact_mod_cast hd
    linarith [(hheight 3).2, (hheight 2).1]
  · have hd' : ((b 2).yhi : ℝ) < ((b 1).ylo : ℝ) := by exact_mod_cast hd
    linarith [(hheight 2).2, (hheight 1).1]
  · have hd' : ((b 3).yhi : ℝ) < ((b 1).ylo : ℝ) := by exact_mod_cast hd
    linarith [(hheight 3).2, (hheight 1).1]

/-- C2: tests A–D exclude every point of an almost acceptable box from `Ω*`. -/
theorem omegaExclusion_sound (b : Block) (x : Configuration)
    (hb : AlmostAcceptable b) (hout : outsideOmega b) (hx : Contains b x) :
    parametersOf x ∉ omegaStar :=
  notMem_omegaStar_of_outsideOmega (vertexNormSq_bounds b hb x hx)
    (fun j => ⟨(hx j).2.2.1, (hx j).2.2.2⟩) hout

end FivePointEnergy.Tasks.G6.Task_G6_2.OmegaExclusion
