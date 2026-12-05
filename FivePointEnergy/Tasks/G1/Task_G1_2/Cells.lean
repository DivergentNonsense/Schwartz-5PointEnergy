module

public import FivePointEnergy.Shared.PowerLogBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # G1-2: positivity cells for the interpolation coefficients

After the common factor `2^{-s/2}` every coefficient row of G1-2 reads
`(a₀ + a₁ s) + (b₀ + b₁ s) u + c₀ v` with `u = (2/3)^{s/2}` and `v = (1/2)^{s/2}`.
On a cell `[lo/1024, hi/1024]` the two powers are enclosed by their endpoint values with
denominator `2^30`, checked exactly by `rpowPointCheck`. The linear coefficients are bounded
at the cell ends. A positive integer lower bound proves the row positive on the closed cell.
Adjacent cells are chained and the resulting closed intervals are glued.
-/

@[expose] public section

namespace FivePointEnergy.Tasks.G1.Task_G1_2.Cells

/-- `(a₀ + a₁ s) + (b₀ + b₁ s) (2/3)^{s/2} + c₀ (1/2)^{s/2}`. -/
structure Row where
  a0 : ℤ
  a1 : ℤ
  b0 : ℤ
  b1 : ℤ
  c0 : ℤ
  deriving DecidableEq

noncomputable def u (s : ℝ) : ℝ := (2 / 3 : ℝ) ^ (s / 2)

noncomputable def v (s : ℝ) : ℝ := (1 / 2 : ℝ) ^ (s / 2)

noncomputable def Row.eval (r : Row) (s : ℝ) : ℝ :=
  ((r.a0 : ℝ) + r.a1 * s) + ((r.b0 : ℝ) + r.b1 * s) * u s + (r.c0 : ℝ) * v s

/-- The grid point `n / 1024` with `2^30`-enclosures of `(2/3)^{s/2}` and `(1/2)^{s/2}`. -/
structure Endpoint where
  n : ℕ
  uLo : ℕ
  uHi : ℕ
  vLo : ℕ
  vHi : ℕ

def powerDen : ℕ := 1073741824

noncomputable def Endpoint.s (e : Endpoint) : ℝ := (e.n : ℝ) / 1024

def dyadic (k : ℕ) : ℚ := (k : ℚ) / (powerDen : ℚ)

def Endpoint.check (e : Endpoint) : Bool :=
  rpowPointCheck (2 / 3) e.n 2048 (dyadic e.uLo) (dyadic e.uHi) &&
  rpowPointCheck (1 / 2) e.n 2048 (dyadic e.vLo) (dyadic e.vHi)

theorem Endpoint.check_sound {e : Endpoint} (h : e.check = true) :
    u e.s ∈ Set.Icc ((e.uLo : ℝ) / powerDen) ((e.uHi : ℝ) / powerDen) ∧
      v e.s ∈ Set.Icc ((e.vLo : ℝ) / powerDen) ((e.vHi : ℝ) / powerDen) := by
  simp only [Endpoint.check, Bool.and_eq_true] at h
  have hexp : e.s / 2 = ((e.n : ℤ) : ℝ) / ((2048 : ℕ) : ℝ) := by
    simp only [Endpoint.s, Int.cast_natCast, Nat.cast_ofNat]
    ring
  constructor
  · have hu := rpowPointCheck_sound h.1
    rw [u, hexp]
    simpa [dyadic] using hu
  · have hv := rpowPointCheck_sound h.2
    rw [v, hexp]
    simpa [dyadic] using hv

/-- A lower bound for `2048 (a + b s)` on `[lo/1024, hi/1024]`. -/
def linLower (a b : ℤ) (lo hi : ℕ) : ℤ := 2048 * a + 2 * min (b * lo) (b * hi)

theorem linLower_le (a b : ℤ) {lo hi : ℕ} {s : ℝ}
    (hs : s ∈ Set.Icc ((lo : ℝ) / 1024) ((hi : ℝ) / 1024)) :
    (linLower a b lo hi : ℝ) ≤ 2048 * ((a : ℝ) + b * s) := by
  have h1 : (lo : ℝ) ≤ 1024 * s := by linarith [hs.1]
  have h2 : 1024 * s ≤ (hi : ℝ) := by linarith [hs.2]
  have hmin : ((min (b * (lo : ℤ)) (b * (hi : ℤ)) : ℤ) : ℝ) ≤ (b : ℝ) * (1024 * s) := by
    by_cases hb : 0 ≤ (b : ℝ)
    · exact le_trans (Int.cast_le.mpr (min_le_left _ _))
        (by push_cast; exact mul_le_mul_of_nonneg_left h1 hb)
    · exact le_trans (Int.cast_le.mpr (min_le_right _ _))
        (by push_cast; exact mul_le_mul_of_nonpos_left h2 (le_of_not_ge hb))
  unfold linLower
  push_cast at hmin ⊢
  linarith

/-- Integer lower bound for `2048 · 2^30 · r(s)` on the cell between two endpoints. -/
def rowLower (r : Row) (lo hi : Endpoint) : ℤ :=
  let bLow := linLower r.b0 r.b1 lo.n hi.n
  let cLow := 2048 * r.c0
  linLower r.a0 r.a1 lo.n hi.n * (powerDen : ℤ) +
    min (bLow * hi.uLo) (bLow * lo.uHi) + min (cLow * hi.vLo) (cLow * lo.vHi)

def rowCheck (r : Row) (lo hi : Endpoint) : Bool := decide (0 < rowLower r lo hi)

theorem power_bounds {x : ℝ} {lo hi : Endpoint} {s : ℝ} {l h : ℕ}
    (hx : 0 < x) (hx1 : x ≤ 1) (hs : s ∈ Set.Icc lo.s hi.s)
    (hlo : (l : ℝ) / powerDen ≤ x ^ (hi.s / 2)) (hhi : x ^ (lo.s / 2) ≤ (h : ℝ) / powerDen) :
    (l : ℝ) ≤ (powerDen : ℝ) * x ^ (s / 2) ∧ (powerDen : ℝ) * x ^ (s / 2) ≤ (h : ℝ) := by
  have hp : (0 : ℝ) < powerDen := by norm_num [powerDen]
  constructor
  · rw [mul_comm]
    exact (div_le_iff₀ hp).mp (hlo.trans (Real.rpow_le_rpow_of_exponent_ge hx hx1
      (div_le_div_of_nonneg_right hs.2 (by norm_num))))
  · rw [mul_comm]
    exact (le_div_iff₀ hp).mp ((Real.rpow_le_rpow_of_exponent_ge hx hx1
      (div_le_div_of_nonneg_right hs.1 (by norm_num))).trans hhi)

theorem product_lower {b : ℤ} {p : ℝ} {l h : ℕ} (hp : 0 ≤ p)
    (hlo : (l : ℝ) ≤ (powerDen : ℝ) * p) (hhi : (powerDen : ℝ) * p ≤ (h : ℝ))
    {q : ℝ} (hb : (b : ℝ) ≤ q) :
    ((min (b * (l : ℤ)) (b * (h : ℤ)) : ℤ) : ℝ) ≤ q * ((powerDen : ℝ) * p) := by
  have hp' : 0 ≤ (powerDen : ℝ) * p := mul_nonneg (Nat.cast_nonneg _) hp
  apply le_trans _ (mul_le_mul_of_nonneg_right hb hp')
  by_cases hh : 0 ≤ (b : ℝ)
  · apply le_trans (Int.cast_le.mpr (min_le_left _ _))
    push_cast
    exact mul_le_mul_of_nonneg_left hlo hh
  · apply le_trans (Int.cast_le.mpr (min_le_right _ _))
    push_cast
    exact mul_le_mul_of_nonpos_left hhi (le_of_not_ge hh)

/-- A passing row check and passing endpoint enclosures give strict positivity on the cell. -/
theorem rowCheck_sound {r : Row} {lo hi : Endpoint} (hlo : lo.check = true)
    (hhi : hi.check = true) (hrow : rowCheck r lo hi = true)
    {s : ℝ} (hs : s ∈ Set.Icc lo.s hi.s) : 0 < r.eval s := by
  have hl := Endpoint.check_sound hlo
  have hh := Endpoint.check_sound hhi
  have hs' : s ∈ Set.Icc ((lo.n : ℝ) / 1024) ((hi.n : ℝ) / 1024) := hs
  have hu : (hi.uLo : ℝ) ≤ (powerDen : ℝ) * u s ∧ (powerDen : ℝ) * u s ≤ (lo.uHi : ℝ) :=
    power_bounds (x := (2 / 3 : ℝ)) (by norm_num) (by norm_num) hs hh.1.1 hl.1.2
  have hv : (hi.vLo : ℝ) ≤ (powerDen : ℝ) * v s ∧ (powerDen : ℝ) * v s ≤ (lo.vHi : ℝ) :=
    power_bounds (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hs hh.2.1 hl.2.2
  have ha := linLower_le r.a0 r.a1 hs'
  have hb := linLower_le r.b0 r.b1 hs'
  have hpa := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg powerDen : (0 : ℝ) ≤ powerDen)
  have hpu := product_lower (by unfold u; positivity : 0 ≤ u s) hu.1 hu.2 hb
  have hpv := product_lower (b := 2048 * r.c0) (q := 2048 * (r.c0 : ℝ))
    (by unfold v; positivity : 0 ≤ v s) hv.1 hv.2 (by push_cast; exact le_rfl)
  push_cast at hpu hpv
  have hpos : 0 < rowLower r lo hi := of_decide_eq_true hrow
  have hscaled : 0 < (2048 : ℝ) * (powerDen : ℝ) * r.eval s := by
    calc
      0 < (rowLower r lo hi : ℝ) := Int.cast_pos.mpr hpos
      _ ≤ (2048 * ((r.a0 : ℝ) + r.a1 * s)) * powerDen +
          (2048 * ((r.b0 : ℝ) + r.b1 * s)) * (powerDen * u s) +
          (2048 * (r.c0 : ℝ)) * (powerDen * v s) := by
        unfold rowLower
        push_cast
        exact add_le_add (add_le_add hpa hpu) hpv
      _ = (2048 : ℝ) * (powerDen : ℝ) * r.eval s := by
        unfold Row.eval
        ring
  exact pos_of_mul_pos_right hscaled (by norm_num [powerDen])

/-! ## Chains of cells -/

/-- Strict positivity of every row of a family on the grid interval `[lo/1024, hi/1024]`. -/
def PosOnGrid (rows : List Row) (lo hi : ℕ) : Prop :=
  ∀ s ∈ Set.Icc ((lo : ℝ) / 1024) ((hi : ℝ) / 1024), ∀ r ∈ rows, 0 < r.eval s

theorem PosOnGrid.glue {rows : List Row} {a b c : ℕ} (h1 : PosOnGrid rows a b)
    (h2 : PosOnGrid rows b c) : PosOnGrid rows a c := by
  intro s hs r hr
  by_cases h : s ≤ (b : ℝ) / 1024
  · exact h1 s ⟨hs.1, h⟩ r hr
  · exact h2 s ⟨le_of_lt (not_le.mp h), hs.2⟩ r hr

def lastEndpoint (a : Endpoint) : List Endpoint → Endpoint
  | [] => a
  | b :: bs => lastEndpoint b bs

def chainCheck (rows : List Row) (a : Endpoint) : List Endpoint → Bool
  | [] => a.check
  | b :: bs => a.check && ((rows.all fun r => rowCheck r a b) && chainCheck rows b bs)

theorem chainCheck_first {rows : List Row} {a : Endpoint} {bs : List Endpoint}
    (h : chainCheck rows a bs = true) : a.check = true := by
  cases bs with
  | nil => exact h
  | cons b rest => exact (Bool.and_eq_true_iff.mp h).1

theorem chainCheck_sound {rows : List Row} {a : Endpoint} {bs : List Endpoint}
    (h : chainCheck rows a bs = true) (hne : bs ≠ []) :
    PosOnGrid rows a.n (lastEndpoint a bs).n := by
  induction bs generalizing a with
  | nil => exact (hne rfl).elim
  | cons b rest ih =>
    intro s hs r hr
    have ha := chainCheck_first h
    have ⟨hrows, hrest⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2
    by_cases hab : s ≤ b.s
    · exact rowCheck_sound ha (chainCheck_first hrest) (List.all_eq_true.mp hrows r hr)
        ⟨hs.1, hab⟩
    · have hrest_ne : rest ≠ [] := by
        intro he
        subst rest
        exact hab hs.2
      exact ih hrest hrest_ne s ⟨(lt_of_not_ge hab).le, hs.2⟩ r hr

end FivePointEnergy.Tasks.G1.Task_G1_2.Cells
