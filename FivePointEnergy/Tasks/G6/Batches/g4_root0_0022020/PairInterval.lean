module

public import FivePointEnergy.Tasks.G6.PairTangent
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A closed-box lower bound for G₄ obtained from interval enclosures of all ten
pair bases and supporting lines for the fourth power. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.PairInterval

open scoped BigOperators
open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open FivePointEnergy.Tasks.G6

abbrev Interval := ℚ × ℚ

def square (a b : ℚ) : Interval :=
  (if a ≤ 0 ∧ 0 ≤ b then 0 else min (a ^ 2) (b ^ 2), max (a ^ 2) (b ^ 2))

private theorem square_mem {a b : ℚ} {z : ℝ} (ha : (a : ℝ) ≤ z) (hb : z ≤ (b : ℝ)) :
    ((square a b).1 : ℝ) ≤ z ^ 2 ∧ z ^ 2 ≤ ((square a b).2 : ℝ) := by
  constructor
  · unfold square
    split_ifs with h
    · simpa only [Rat.cast_zero] using sq_nonneg z
    · push Not at h
      rw [Rat.cast_min, Rat.cast_pow, Rat.cast_pow]
      by_cases hp : 0 < a
      · have hpa : (0 : ℝ) ≤ a := (Rat.cast_nonneg.mpr hp.le)
        exact (min_le_left _ _).trans (pow_le_pow_left₀ hpa ha 2)
      · have hn : (b : ℝ) < 0 := by exact_mod_cast h (le_of_not_gt hp)
        have ht := pow_le_pow_left₀ (show 0 ≤ -(b : ℝ) by linarith only [hn])
          (neg_le_neg hb) 2
        simp only [neg_sq] at ht
        exact (min_le_right _ _).trans ht
  · simp only [square, Rat.cast_max, Rat.cast_pow]
    rcases le_total 0 z with hp | hn
    · exact (pow_le_pow_left₀ hp hb 2).trans (le_max_right _ _)
    · have ht := pow_le_pow_left₀ (neg_nonneg.mpr hn) (neg_le_neg ha) 2
      simp only [neg_sq] at ht
      exact ht.trans (le_max_left _ _)

private theorem square_nonneg (a b : ℚ) : 0 ≤ (square a b).1 := by
  simp only [square]
  split_ifs
  · exact le_rfl
  · exact le_min (sq_nonneg _) (sq_nonneg _)

def sumSquares (xl xu yl yu : ℚ) : Interval :=
  ((square xl xu).1 + (square yl yu).1, (square xl xu).2 + (square yl yu).2)

private theorem sumSquares_mem {xl xu yl yu : ℚ} {x y : ℝ}
    (hx₀ : (xl : ℝ) ≤ x) (hx₁ : x ≤ (xu : ℝ)) (hy₀ : (yl : ℝ) ≤ y) (hy₁ : y ≤ (yu : ℝ)) :
    ((sumSquares xl xu yl yu).1 : ℝ) ≤ x^2 + y^2 ∧
      x^2 + y^2 ≤ ((sumSquares xl xu yl yu).2 : ℝ) := by
  have a := square_mem hx₀ hx₁
  have b := square_mem hy₀ hy₁
  simp only [sumSquares, Rat.cast_add]
  exact ⟨add_le_add a.1 b.1, add_le_add a.2 b.2⟩

private theorem sumSquares_nonneg (xl xu yl yu : ℚ) : 0 ≤ (sumSquares xl xu yl yu).1 :=
  add_nonneg (square_nonneg _ _) (square_nonneg _ _)

def normBounds (r : Rect) : Interval := sumSquares r.xlo r.xhi r.ylo r.yhi

def diffBounds (r s : Rect) : Interval :=
  sumSquares (r.xlo - s.xhi) (r.xhi - s.xlo) (r.ylo - s.yhi) (r.yhi - s.ylo)

def northBounds (r : Rect) : Interval :=
  let n := normBounds r
  (4 - 4 / (1 + n.1), 4 - 4 / (1 + n.2))

def planarChordBounds (r s : Rect) : Interval :=
  let a := normBounds r
  let b := normBounds s
  let n := diffBounds r s
  (max 0 (4 - 4 * n.2 / ((1 + a.1) * (1 + b.1))),
    min 4 (4 - 4 * n.1 / ((1 + a.2) * (1 + b.2))))

def coordBounds (a b : ℚ) (n : Interval) : Interval :=
  (2 * a / (1 + if 0 ≤ a then n.2 else n.1),
    2 * b / (1 + if 0 ≤ b then n.1 else n.2))

def stereoBounds (r : Rect) : Interval × Interval × Interval :=
  let n := normBounds r
  (coordBounds r.xlo r.xhi n, coordBounds r.ylo r.yhi n,
    (1 - 2 / (1 + n.1), 1 - 2 / (1 + n.2)))

def mulBounds (a b : Interval) : Interval :=
  (min (min (a.1 * b.1) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2)),
    max (max (a.1 * b.1) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2)))

def dotBounds (r s : Rect) : Interval :=
  let p := stereoBounds r
  let q := stereoBounds s
  let x := mulBounds p.1 q.1
  let y := mulBounds p.2.1 q.2.1
  let z := mulBounds p.2.2 q.2.2
  (x.1 + y.1 + z.1, x.2 + y.2 + z.2)

/-- Intersect the chart-distance and sphere-coordinate enclosures. -/
def planarBounds (r s : Rect) : Interval :=
  let chord := planarChordBounds r s
  let dot := dotBounds r s
  (max chord.1 (2 + 2 * dot.1), min chord.2 (2 + 2 * dot.2))

def pairBounds (b : Block) (i j : Fin 5) : Interval :=
  Fin.lastCases (Fin.lastCases (4, 4) (fun u => northBounds (b u)) i)
    (fun v => Fin.lastCases (northBounds (b v)) (fun u => planarBounds (b u) (b v)) i) j

private theorem normBounds_mem {r : Rect} {z : ℝ × ℝ} (hz : r.Contains z) :
    ((normBounds r).1 : ℝ) ≤ ‖plane z.1 z.2‖ ^ 2 ∧
      ‖plane z.1 z.2‖ ^ 2 ≤ ((normBounds r).2 : ℝ) := by
  simpa only [normBounds, plane_norm_sq, plane_zero, plane_one] using
    sumSquares_mem hz.1 hz.2.1 hz.2.2.1 hz.2.2.2

private theorem diffBounds_mem {r s : Rect} {z w : ℝ × ℝ}
    (hz : r.Contains z) (hw : s.Contains w) :
    ((diffBounds r s).1 : ℝ) ≤ dist (plane z.1 z.2) (plane w.1 w.2) ^ 2 ∧
      dist (plane z.1 z.2) (plane w.1 w.2) ^ 2 ≤ ((diffBounds r s).2 : ℝ) := by
  have hx₀ : ((r.xlo - s.xhi : ℚ) : ℝ) ≤ z.1 - w.1 := by
    rw [Rat.cast_sub]; exact sub_le_sub hz.1 hw.2.1
  have hx₁ : z.1 - w.1 ≤ ((r.xhi - s.xlo : ℚ) : ℝ) := by
    rw [Rat.cast_sub]; exact sub_le_sub hz.2.1 hw.1
  have hy₀ : ((r.ylo - s.yhi : ℚ) : ℝ) ≤ z.2 - w.2 := by
    rw [Rat.cast_sub]; exact sub_le_sub hz.2.2.1 hw.2.2.2
  have hy₁ : z.2 - w.2 ≤ ((r.yhi - s.ylo : ℚ) : ℝ) := by
    rw [Rat.cast_sub]; exact sub_le_sub hz.2.2.2 hw.2.2.1
  simpa only [diffBounds, dist_eq_norm, plane_sub_norm_sq, plane_zero, plane_one] using
    sumSquares_mem hx₀ hx₁ hy₀ hy₁

private theorem northBounds_mem {r : Rect} {z : ℝ × ℝ} (hz : r.Contains z) :
    ((northBounds r).1 : ℝ) ≤ 4 - chordSq (inverseStereo (plane z.1 z.2)) northPole ∧
      4 - chordSq (inverseStereo (plane z.1 z.2)) northPole ≤ ((northBounds r).2 : ℝ) := by
  have h := normBounds_mem hz
  have n0 : (0 : ℝ) ≤ ((normBounds r).1 : ℝ) := Rat.cast_nonneg.mpr (sumSquares_nonneg _ _ _ _)
  have h₁ : 4 / (1 + ‖plane z.1 z.2‖ ^ 2) ≤ 4 / (1 + ((normBounds r).1 : ℝ)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (add_le_add le_rfl h.1)
  have h₂ : 4 / (1 + ((normBounds r).2 : ℝ)) ≤ 4 / (1 + ‖plane z.1 z.2‖ ^ 2) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (add_le_add le_rfl h.2)
  simp only [northBounds, Rat.cast_sub, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat,
    Rat.cast_one, chordSq_inverseStereo_northPole]
  exact ⟨sub_le_sub_left h₁ 4, sub_le_sub_left h₂ 4⟩

private theorem planarChordBounds_mem {r s : Rect} {z w : ℝ × ℝ}
    (hz : r.Contains z) (hw : s.Contains w) :
    ((planarChordBounds r s).1 : ℝ) ≤
        4 - chordSq (inverseStereo (plane z.1 z.2)) (inverseStereo (plane w.1 w.2)) ∧
      4 - chordSq (inverseStereo (plane z.1 z.2)) (inverseStereo (plane w.1 w.2)) ≤
        ((planarChordBounds r s).2 : ℝ) := by
  let p := plane z.1 z.2
  let q := plane w.1 w.2
  let a := normBounds r
  let b := normBounds s
  let n := diffBounds r s
  have a0 : (0 : ℝ) ≤ (a.1 : ℝ) := Rat.cast_nonneg.mpr (sumSquares_nonneg _ _ _ _)
  have b0 : (0 : ℝ) ≤ (b.1 : ℝ) := Rat.cast_nonneg.mpr (sumSquares_nonneg _ _ _ _)
  have n0 : (0 : ℝ) ≤ (n.1 : ℝ) := Rat.cast_nonneg.mpr (sumSquares_nonneg _ _ _ _)
  have ha := normBounds_mem hz
  have hb := normBounds_mem hw
  have hn := diffBounds_mem hz hw
  have n₁ : (0 : ℝ) ≤ (n.2 : ℝ) := n0.trans (hn.1.trans hn.2)
  have hA : (1 + (a.1 : ℝ)) * (1 + (b.1 : ℝ)) ≤ (1 + ‖p‖ ^ 2) * (1 + ‖q‖ ^ 2) :=
    mul_le_mul (add_le_add le_rfl ha.1) (add_le_add le_rfl hb.1) (by positivity) (by positivity)
  have hB : (1 + ‖p‖ ^ 2) * (1 + ‖q‖ ^ 2) ≤ (1 + (a.2 : ℝ)) * (1 + (b.2 : ℝ)) :=
    mul_le_mul (add_le_add le_rfl ha.2) (add_le_add le_rfl hb.2) (by positivity)
      (le_trans (by positivity : 0 ≤ 1 + (a.1 : ℝ)) (add_le_add le_rfl (ha.1.trans ha.2)))
  have hlo : 4 * (n.1 : ℝ) / ((1 + (a.2 : ℝ)) * (1 + (b.2 : ℝ))) ≤
      chordSq (inverseStereo p) (inverseStereo q) := by
    rw [chordSq_inverseStereo]
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hB).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn.1 (by norm_num)) (by positivity)
  have hhi : chordSq (inverseStereo p) (inverseStereo q) ≤
      4 * (n.2 : ℝ) / ((1 + (a.1 : ℝ)) * (1 + (b.1 : ℝ))) := by
    rw [chordSq_inverseStereo]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn.2 (by norm_num))
      (by positivity)).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hA
  simp only [planarChordBounds, Rat.cast_max, Rat.cast_min, Rat.cast_mul, Rat.cast_div,
    Rat.cast_add, Rat.cast_sub, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one]
  exact ⟨max_le (sub_nonneg.mpr (chordSq_le_four _ _)) (sub_le_sub_left hhi 4),
    le_min (sub_le_self _ (chordSq_nonneg _ _)) (sub_le_sub_left hlo 4)⟩

private theorem div_nonpos_mono {a d e : ℝ} (ha : a ≤ 0) (hd : 0 < d) (h : d ≤ e) :
    a / d ≤ a / e := by
  simpa only [neg_div, neg_neg] using
    neg_le_neg (div_le_div_of_nonneg_left (neg_nonneg.mpr ha) hd h)

private theorem coordBounds_mem {a b : ℚ} {x n : ℝ} {d : Interval}
    (ha : (a : ℝ) ≤ x) (hb : x ≤ (b : ℝ)) (h₀ : 0 ≤ (d.1 : ℝ))
    (hlo : (d.1 : ℝ) ≤ n) (hhi : n ≤ (d.2 : ℝ)) :
    ((coordBounds a b d).1 : ℝ) ≤ 2*x/(1+n) ∧
      2*x/(1+n) ≤ ((coordBounds a b d).2 : ℝ) := by
  have hn : 0 ≤ n := h₀.trans hlo
  have hd : 0 < 1 + (d.1 : ℝ) := by positivity
  have hp : 0 < 1 + n := by positivity
  have hdn : 1 + (d.1 : ℝ) ≤ 1 + n := add_le_add le_rfl hlo
  have hne : 1 + n ≤ 1 + (d.2 : ℝ) := add_le_add le_rfl hhi
  have hnlo : 2 * (a : ℝ) / (1 + n) ≤ 2 * x / (1 + n) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num)) hp.le
  have hnhi : 2 * x / (1 + n) ≤ 2 * (b : ℝ) / (1 + n) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) hp.le
  constructor
  · by_cases h : 0 ≤ a
    · simp only [coordBounds, ite_eq_left h, Rat.cast_mul, Rat.cast_add, Rat.cast_div,
        Rat.cast_ofNat, Rat.cast_one]
      have h2 : (0 : ℝ) ≤ 2 * (a : ℝ) := mul_nonneg (by norm_num) (Rat.cast_nonneg.mpr h)
      exact (div_le_div_of_nonneg_left h2 hp hne).trans hnlo
    · simp only [coordBounds, ite_eq_right h, Rat.cast_mul, Rat.cast_add, Rat.cast_div,
        Rat.cast_ofNat, Rat.cast_one]
      have h2 : 2 * (a : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (by exact_mod_cast (lt_of_not_ge h).le)
      exact (div_nonpos_mono h2 hd hdn).trans hnlo
  · by_cases h : 0 ≤ b
    · simp only [coordBounds, ite_eq_left h, Rat.cast_mul, Rat.cast_add, Rat.cast_div,
        Rat.cast_ofNat, Rat.cast_one]
      have h2 : (0 : ℝ) ≤ 2 * (b : ℝ) := mul_nonneg (by norm_num) (Rat.cast_nonneg.mpr h)
      exact hnhi.trans (div_le_div_of_nonneg_left h2 hd hdn)
    · simp only [coordBounds, ite_eq_right h, Rat.cast_mul, Rat.cast_add, Rat.cast_div,
        Rat.cast_ofNat, Rat.cast_one]
      have h2 : 2 * (b : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (by exact_mod_cast (lt_of_not_ge h).le)
      exact hnhi.trans (div_nonpos_mono h2 hp hne)

private theorem stereoBounds_mem {r : Rect} {z : ℝ × ℝ} (hz : r.Contains z) :
    let d := stereoBounds r
    let p : E3 := inverseStereo (plane z.1 z.2)
    ((d.1.1 : ℝ) ≤ p 0 ∧ p 0 ≤ (d.1.2 : ℝ)) ∧
    ((d.2.1.1 : ℝ) ≤ p 1 ∧ p 1 ≤ (d.2.1.2 : ℝ)) ∧
    ((d.2.2.1 : ℝ) ≤ p 2 ∧ p 2 ≤ (d.2.2.2 : ℝ)) := by
  have hn := normBounds_mem hz
  have h₀ : (0 : ℝ) ≤ ((normBounds r).1 : ℝ) := Rat.cast_nonneg.mpr (sumSquares_nonneg _ _ _ _)
  simp only [stereoBounds, inverseStereo_coord_zero, inverseStereo_coord_one,
    inverseStereo_coord_two, plane_zero, plane_one, Rat.cast_sub, Rat.cast_div, Rat.cast_add,
    Rat.cast_one, Rat.cast_ofNat]
  refine ⟨coordBounds_mem hz.1 hz.2.1 h₀ hn.1 hn.2,
    coordBounds_mem hz.2.2.1 hz.2.2.2 h₀ hn.1 hn.2, ?_, ?_⟩
  · apply sub_le_sub_left
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (add_le_add le_rfl hn.1)
  · apply sub_le_sub_left
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (add_le_add le_rfl hn.2)

private theorem mul_right_mem {a b x t : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    min (a*t) (b*t) ≤ x*t ∧ x*t ≤ max (a*t) (b*t) := by
  rcases le_total 0 t with ht | ht
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right ha ht),
      (mul_le_mul_of_nonneg_right hb ht).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hb ht),
      (mul_le_mul_of_nonpos_right ha ht).trans (le_max_left _ _)⟩

private theorem mulBounds_mem {a b : Interval} {x y : ℝ}
    (hx : (a.1 : ℝ) ≤ x ∧ x ≤ (a.2 : ℝ)) (hy : (b.1 : ℝ) ≤ y ∧ y ≤ (b.2 : ℝ)) :
    ((mulBounds a b).1 : ℝ) ≤ x*y ∧ x*y ≤ ((mulBounds a b).2 : ℝ) := by
  have lo := mul_right_mem (t := (a.1 : ℝ)) hy.1 hy.2
  have hi := mul_right_mem (t := (a.2 : ℝ)) hy.1 hy.2
  have hf := mul_right_mem (t := y) hx.1 hx.2
  simp only [mulBounds, Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  simp only [mul_comm (b.1 : ℝ) (a.1 : ℝ), mul_comm (b.2 : ℝ) (a.1 : ℝ),
    mul_comm y (a.1 : ℝ)] at lo
  simp only [mul_comm (b.1 : ℝ) (a.2 : ℝ), mul_comm (b.2 : ℝ) (a.2 : ℝ),
    mul_comm y (a.2 : ℝ)] at hi
  exact ⟨(le_min ((min_le_left _ _).trans lo.1) ((min_le_right _ _).trans hi.1)).trans hf.1,
    hf.2.trans (max_le (lo.2.trans (le_max_left _ _)) (hi.2.trans (le_max_right _ _)))⟩

private theorem chord_base_eq_dot (p q : UnitSphere) :
    4 - chordSq p q = 2 + 2 * ((p : E3) 0 * (q : E3) 0 +
      (p : E3) 1 * (q : E3) 1 + (p : E3) 2 * (q : E3) 2) := by
  rw [chordSq, dist_eq_norm, norm_sub_sq_real, SphericalGeometry.sphere_norm,
    SphericalGeometry.sphere_norm]
  simp [PiLp.inner_apply, Fin.sum_univ_succ, RCLike.inner_apply]
  ring

private theorem planarBounds_mem {r s : Rect} {z w : ℝ × ℝ}
    (hz : r.Contains z) (hw : s.Contains w) :
    ((planarBounds r s).1 : ℝ) ≤
        4 - chordSq (inverseStereo (plane z.1 z.2)) (inverseStereo (plane w.1 w.2)) ∧
      4 - chordSq (inverseStereo (plane z.1 z.2)) (inverseStereo (plane w.1 w.2)) ≤
        ((planarBounds r s).2 : ℝ) := by
  have h := planarChordBounds_mem hz hw
  obtain ⟨hpx, hpy, hpz⟩ := stereoBounds_mem hz
  obtain ⟨hqx, hqy, hqz⟩ := stereoBounds_mem hw
  have hx := mulBounds_mem hpx hqx
  have hy := mulBounds_mem hpy hqy
  have hz' := mulBounds_mem hpz hqz
  simp only [planarBounds, Rat.cast_min, Rat.cast_max, Rat.cast_add, Rat.cast_mul,
    Rat.cast_ofNat, dotBounds]
  refine ⟨max_le h.1 ?_, le_min h.2 ?_⟩ <;> rw [chord_base_eq_dot]
  · linarith only [hx.1, hy.1, hz'.1]
  · linarith only [hx.2, hy.2, hz'.2]

private theorem pairBounds_mem {b : Block} {x : Configuration} (hx : Contains b x) (i j : Fin 5) :
    let X := avatar (parametersOf x)
    ((pairBounds b i j).1 : ℝ) ≤ 4 - chordSq (X i) (X j) ∧
      4 - chordSq (X i) (X j) ≤ ((pairBounds b i j).2 : ℝ) := by
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · simp only [pairBounds, Fin.lastCases_last, avatar_last, chordSq_self, sub_zero]
    norm_num
  · simp only [pairBounds, Fin.lastCases_last, Fin.lastCases_castSucc, avatar_last, avatar_castSucc,
      parametersOf]
    rw [chordSq_comm]
    exact northBounds_mem (hx _)
  · simpa only [pairBounds, Fin.lastCases_last, Fin.lastCases_castSucc, avatar_last, avatar_castSucc,
      parametersOf]
      using northBounds_mem (hx _)
  · simpa only [pairBounds, Fin.lastCases_last, Fin.lastCases_castSucc, avatar_last, avatar_castSucc,
      parametersOf]
      using planarBounds_mem (hx _) (hx _)

def pairResidual (t : ℚ) (d : Interval) : ℚ :=
  let r := max d.1 (min d.2 t)
  r ^ 4 - 4 * t ^ 3 * r

private theorem tangent_bound {t lo hi u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hl : lo ≤ u) (hh : u ≤ hi) :
    let r := max lo (min hi t)
    r ^ 4 - 4 * t ^ 3 * r ≤ PotentialId.g4.potential (4 - u) - 4 * t ^ 3 * u := by
  let r := max lo (min hi t)
  have hr0 : 0 ≤ r := (le_min (hu.trans hh) ht).trans (le_max_right _ _)
  have hmul : 0 ≤ (4 * r ^ 3 - 4 * t ^ 3) * (u - r) := by
    by_cases h₁ : t < lo
    · have he : r = lo := max_eq_left ((min_le_right _ _).trans h₁.le)
      have hs := pow_le_pow_left₀ ht h₁.le 3
      rw [he]
      exact mul_nonneg (by linarith only [hs]) (sub_nonneg.mpr hl)
    · by_cases h₂ : hi < t
      · have he : r = hi := by simp [r, min_eq_left h₂.le, max_eq_right (hl.trans hh)]
        have hs := pow_le_pow_left₀ (hu.trans hh) h₂.le 3
        rw [he]
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [hs]) (sub_nonpos.mpr hh)
      · have he : r = t := by simp [r, min_eq_right (le_of_not_gt h₂), max_eq_right (le_of_not_gt h₁)]
        rw [he, sub_self, zero_mul]
  have h := PairTangent.tangent .g4 hr0 hu
  simp only [PairTangent.slope, PairTangent.offset] at h
  change r ^ 4 - 4 * t ^ 3 * r ≤ _
  nlinarith only [h, hmul]

def sumPairs {α : Type} [Add α] (f : Fin 5 → Fin 5 → α) : α :=
  f 0 1 + f 0 2 + f 0 3 + f 0 4 + f 1 2 + f 1 3 + f 1 4 + f 2 3 + f 2 4 + f 3 4

private theorem sumPairs_eq {α : Type} [AddCommMonoid α] (f : Fin 5 → Fin 5 → α) :
    sumPairs f = ∑ i : Fin 5, ∑ j : Fin 5, if i < j then f i j else 0 := by
  norm_num [sumPairs, Fin.sum_univ_succ]
  abel

def lowerBound (b : Block) (t : ℚ) : ℚ :=
  15 * (4 * t ^ 3) + sumPairs (fun i j => pairResidual t (pairBounds b i j))

def checkAt (b : Block) (t : ℚ) : Bool := decide (0 ≤ t ∧ 99 < lowerBound b t)

def check (b : Block) : Bool := ([0, 1, 5/4, 3/2, 7/4, 2] : List ℚ).any (checkAt b)

theorem soundAt {b : Block} {t : ℚ} (h : checkAt b t = true) : StrictOnBlock .g4 b := by
  obtain ⟨ht, hc⟩ := of_decide_eq_true h
  intro x hx _
  let X := avatar (parametersOf x)
  let slope : ℝ := 4 * (t : ℝ)^3
  have hs : 0 ≤ slope := by positivity [show (0 : ℝ) ≤ t by exact_mod_cast ht]
  have hpair (i j : Fin 5) :
      (pairResidual t (pairBounds b i j) : ℝ) ≤
        PotentialId.g4.potential (chordSq (X i) (X j)) - slope * G 1 (chordSq (X i) (X j)) := by
    have bounds := pairBounds_mem hx i j
    have ht' : (0 : ℝ) ≤ t := Rat.cast_nonneg.mpr ht
    have hu : 0 ≤ 4 - chordSq (X i) (X j) := sub_nonneg.mpr (chordSq_le_four _ _)
    have hp := tangent_bound ht' hu bounds.1 bounds.2
    simpa only [pairResidual, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat,
      Rat.cast_max, Rat.cast_min, slope, G, pow_one, sub_sub_cancel] using hp
  have hsum : sumPairs (fun i j => (pairResidual t (pairBounds b i j) : ℝ)) ≤
      energy (fun d => PotentialId.g4.potential d - slope * G 1 d + 0) X := by
    rw [sumPairs_eq]
    unfold energy
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    split_ifs with hij
    · simpa only [add_zero] using hpair i j
    · exact le_rfl
  rw [PairTangent.residual_energy] at hsum
  have hG1 : 15 ≤ energy (G 1) X := by rw [energy_G1_eq]; norm_num
  have hc' : (99 : ℝ) < (lowerBound b t : ℝ) := by exact_mod_cast hc
  simp only [lowerBound, sumPairs, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] at hc'
  simp only [sumPairs, mul_zero, add_zero] at hsum
  change energy PotentialId.g4.potential tbp < energy PotentialId.g4.potential X
  rw [PotentialId.tbpEnergy_eq]
  linarith only [hc', hsum, mul_le_mul_of_nonneg_left hG1 hs]

theorem sound (b : Block) (h : check b = true) : StrictOnBlock .g4 b := by
  obtain ⟨t, _, ht⟩ := List.any_eq_true.mp h
  exact soundAt ht

/-- Rational pair energy and its derivative in the base $u=4-d^2$. -/
def valueQ (p : PotentialId) (u : ℚ) : ℚ :=
  match p with
  | .g3 => u^3
  | .g4 => u^4
  | .g5Flat => u^5 - 25*u
  | .g6 => u^6
  | .g10Sharp => u^10 + 13*u^5 + 68*u^2
  | .g10SharpSharp => u^10 + 28*u^5 + 102*u^2

def slopeQ (p : PotentialId) (u : ℚ) : ℚ :=
  match p with
  | .g3 => 3*u^2
  | .g4 => 4*u^3
  | .g5Flat => 5*u^4 - 25
  | .g6 => 6*u^5
  | .g10Sharp => 10*u^9 + 65*u^4 + 136*u
  | .g10SharpSharp => 10*u^9 + 140*u^4 + 204*u

def tbpQ : PotentialId → ℚ
  | .g3 => 51 | .g4 => 99 | .g5Flat => -180 | .g6 => 387
  | .g10Sharp => 10518 | .g10SharpSharp => 14361

private theorem value_cast (p : PotentialId) (u : ℚ) :
    (valueQ p u : ℝ) = p.potential (4 - (u : ℝ)) := by
  cases p <;> simp [valueQ, PotentialId.potential, Contracts.Auxiliary.potential, G]

private theorem slope_cast (p : PotentialId) (u : ℚ) :
    (slopeQ p u : ℝ) = PairTangent.slope p (u : ℝ) := by
  cases p <;> simp [slopeQ, PairTangent.slope]

private theorem tbp_cast (p : PotentialId) : (tbpQ p : ℝ) = energy p.potential tbp := by
  cases p <;> norm_num [tbpQ, PotentialId.tbpEnergy_eq]

private theorem contact (p : PotentialId) (u : ℝ) :
    PairTangent.slope p u * u - PairTangent.offset p u = p.potential (4-u) := by
  cases p <;> simp [PairTangent.slope, PairTangent.offset, PotentialId.potential,
    Contracts.Auxiliary.potential, G] <;> ring

private theorem slope_mono (p : PotentialId) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    PairTangent.slope p x ≤ PairTangent.slope p y := by
  cases p <;> simp only [PairTangent.slope] <;> gcongr

/-- Restrict the tangent point to the certified interval for the actual pair. -/
private theorem residual_le (p : PotentialId) {t lo hi u : ℝ}
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hl : lo ≤ u) (hh : u ≤ hi) :
    let r := max lo (min hi t)
    p.potential (4-r) - PairTangent.slope p t * r ≤
      p.potential (4-u) - PairTangent.slope p t * u := by
  let r := max lo (min hi t)
  have hr : 0 ≤ r := (le_min (hu.trans hh) ht).trans (le_max_right _ _)
  have hm : 0 ≤ (PairTangent.slope p r - PairTangent.slope p t) * (u-r) := by
    rcases lt_or_ge t lo with h | h
    · have e : r = lo := max_eq_left ((min_le_right _ _).trans h.le)
      rw [e]
      exact mul_nonneg (sub_nonneg.mpr (slope_mono p ht h.le)) (sub_nonneg.mpr hl)
    · rcases lt_or_ge hi t with a | a
      · have e : r = hi := by simp [r,min_eq_left a.le,max_eq_right (hl.trans hh)]
        rw [e]
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (slope_mono p (hu.trans hh) a.le)) (sub_nonpos.mpr hh)
      · have e : r = t := by simp [r,min_eq_right a,max_eq_right h]
        rw [e, sub_self, zero_mul]
  change p.potential (4-r) - _ ≤ _
  nlinarith only [hm, PairTangent.tangent p hr hu, contact p r]

def intervals (b : Block) : List Interval :=
  [pairBounds b 0 1, pairBounds b 0 2, pairBounds b 0 3, pairBounds b 0 4,
   pairBounds b 1 2, pairBounds b 1 3, pairBounds b 1 4,
   pairBounds b 2 3, pairBounds b 2 4, pairBounds b 3 4]

def residualQ (p : PotentialId) (t s : ℚ) (d : Interval) : ℚ :=
  let r := max d.1 (min d.2 t)
  valueQ p r - s*r

def testAt (p : PotentialId) (ds : List Interval) (t : ℚ) : Bool :=
  let s := slopeQ p t
  decide (0 ≤ t ∧ 0 ≤ s ∧ tbpQ p < 15*s + (ds.map (residualQ p t s)).sum)

def checkBounds (p : PotentialId) (ds : List Interval) : Bool :=
  ([3/2, 5/4, 7/4, 1, 2, 0] : List ℚ).any (testAt p ds)

def checkPotential (p : PotentialId) (b : Block) : Bool := checkBounds p (intervals b)

theorem soundPotential (p : PotentialId) {b : Block}
    (h : checkPotential p b = true) : StrictOnBlock p b := by
  unfold checkPotential checkBounds at h
  obtain ⟨t, _, ht⟩ := List.any_eq_true.mp h
  unfold testAt at ht
  obtain ⟨ht, hs, hc⟩ := of_decide_eq_true ht
  intro x hx _
  let X := avatar (parametersOf x)
  let s := slopeQ p t
  have h₀ : (0 : ℝ) ≤ (s : ℝ) := Rat.cast_nonneg.mpr hs
  have hpair (i j : Fin 5) :
      (residualQ p t s (pairBounds b i j) : ℝ) ≤
        p.potential (chordSq (X i) (X j)) - s * G 1 (chordSq (X i) (X j)) := by
    have h := pairBounds_mem hx i j
    have hu := sub_nonneg.mpr (chordSq_le_four (X i) (X j))
    have h' := residual_le p (Rat.cast_nonneg.mpr ht) hu h.1 h.2
    simpa only [residualQ, value_cast, Rat.cast_sub, Rat.cast_mul, Rat.cast_max, Rat.cast_min,
      s,slope_cast,G,pow_one,sub_sub_cancel] using h'
  have hsum : sumPairs (fun i j => (residualQ p t s (pairBounds b i j) : ℝ)) ≤
      energy (fun d => p.potential d - s * G 1 d + 0) X := by
    rw [sumPairs_eq]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    split_ifs with hij
    · simpa only [add_zero] using hpair i j
    · exact le_rfl
  rw [PairTangent.residual_energy] at hsum
  have hG1 : 15 ≤ energy (G 1) X := by rw [energy_G1_eq]; norm_num
  have hQ := Rat.cast_lt (K := ℝ) |>.mpr hc
  change (tbpQ p : ℝ) < ((15 * s + ((intervals b).map (residualQ p t s)).sum : ℚ) : ℝ) at hQ
  simp only [tbp_cast, intervals, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, add_zero] at hQ
  simp only [sumPairs, mul_zero, add_zero] at hsum
  change energy p.potential tbp < energy p.potential X
  linarith only [hQ, hsum, mul_le_mul_of_nonneg_left hG1 h₀]

/-- All four comparisons use the same ten interval enclosures on this leaf. -/
def checkFour (b : Block) : Bool :=
  let ds := intervals b
  checkBounds .g4 ds && (checkBounds .g5Flat ds && (checkBounds .g6 ds && checkBounds .g10Sharp ds))

theorem soundFour {b : Block} (h : checkFour b = true) :
    StrictOnBlock .g4 b ∧ StrictOnBlock .g5Flat b ∧ StrictOnBlock .g6 b ∧ StrictOnBlock .g10Sharp b := by
  simp only [checkFour, Bool.and_eq_true] at h
  exact ⟨soundPotential _ h.1, soundPotential _ h.2.1, soundPotential _ h.2.2.1,
    soundPotential _ h.2.2.2⟩

end FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.PairInterval
