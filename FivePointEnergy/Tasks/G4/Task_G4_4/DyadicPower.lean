module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Outward-rounded nonnegative intervals for powers with dyadic exponents.
All endpoints are natural numbers in units of 2^-64. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G4.Task_G4_4.DyadicPower

def scale : ℕ := 2^64

private theorem scale_pos : 0 < scale := by decide

structure Bounds where
  lo : ℕ
  hi : ℕ

def Bounds.Holds (a : Bounds) (x : ℝ) : Prop :=
  a.lo ≤ x * scale ∧ x * scale ≤ a.hi

private theorem nonneg {a : Bounds} {x : ℝ} (h : a.Holds x) : 0 ≤ x := by
  exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg a.lo).trans h.1) (by exact_mod_cast scale_pos)

def enclose (q : ℚ) : Bounds :=
  let m := ⌊q * scale⌋₊
  ⟨m, m+1⟩

theorem enclose_sound {q : ℚ} (hq : 0 ≤ q) : (enclose q).Holds q := by
  constructor
  · exact_mod_cast Nat.floor_le (mul_nonneg hq (Nat.cast_nonneg scale))
  · exact_mod_cast (Nat.lt_floor_add_one (q * scale)).le

def Bounds.mul (a b : Bounds) : Bounds :=
  ⟨a.lo * b.lo / scale, a.hi * b.hi / scale + 1⟩

theorem mul_sound {a b : Bounds} {x y : ℝ} (hx : a.Holds x) (hy : b.Holds y) :
    (a.mul b).Holds (x*y) := by
  have hd : (0:ℝ) < scale := by exact_mod_cast scale_pos
  constructor
  · apply (mul_le_mul_iff_left₀ hd).mp
    have h : ((a.lo * b.lo / scale : ℕ) : ℝ) * scale ≤ (a.lo : ℝ) * b.lo := by
      exact_mod_cast Nat.div_mul_le_self (a.lo*b.lo) scale
    calc
      _ ≤ _ := h
      _ ≤ (x*scale)*(y*scale) :=
        mul_le_mul hx.1 hy.1 (Nat.cast_nonneg _) (mul_nonneg (nonneg hx) hd.le)
      _ = _ := by ring
  · apply (mul_le_mul_iff_left₀ hd).mp
    have h : (a.hi : ℝ)*b.hi ≤ ((a.hi*b.hi/scale + 1 : ℕ):ℝ)*scale := by
      rw [mul_comm _ (scale:ℝ)]
      exact_mod_cast (Nat.lt_mul_div_succ (a.hi*b.hi) scale_pos).le
    have v := mul_le_mul hx.2 hy.2 (mul_nonneg (nonneg hy) hd.le) (Nat.cast_nonneg _)
    calc x*y*scale*scale = (x*scale)*(y*scale) := by ring
         _ ≤ _ := v
         _ ≤ _ := h

/-- The G4 radicands are close to scale². Seven Newton steps from 2*scale
give a short kernel computation. Check both squares before using the candidate. -/
def newton (n : ℕ) : ℕ → ℕ
  | 0 => 2 * scale
  | k+1 => let x := newton n k; (x + n/x)/2

def sqrtFloor (n : ℕ) : ℕ :=
  let x := newton n 7
  if x^2 ≤ n ∧ n < (x+1)^2 then x else Nat.sqrt n

private theorem sqrtFloor_eq (n : ℕ) : sqrtFloor n = Nat.sqrt n := by
  dsimp only [sqrtFloor]
  split
  · exact Nat.eq_sqrt'.mpr (by assumption)
  · rfl

def Bounds.root (a : Bounds) : Bounds :=
  ⟨sqrtFloor (a.lo * scale), sqrtFloor (a.hi * scale) + 1⟩

theorem root_sound {a : Bounds} {x : ℝ} (hx : a.Holds x) :
    a.root.Holds (Real.sqrt x) := by
  have hd : (0:ℝ) < scale := by exact_mod_cast scale_pos
  simp only [Bounds.root, Bounds.Holds, sqrtFloor_eq]
  have hsq : (Real.sqrt x * scale)^2 = x * scale * scale := by
    rw [mul_pow, Real.sq_sqrt (nonneg hx)]; ring
  have hl : ((a.lo*scale).sqrt : ℝ)^2 ≤ a.lo*(scale:ℝ) := by exact_mod_cast Nat.sqrt_le' _
  have hh : a.hi*(scale:ℝ) ≤ (((a.hi*scale).sqrt + 1 : ℕ):ℝ)^2 := by
    exact_mod_cast (Nat.lt_succ_sqrt' (a.hi*scale)).le
  have hn := mul_nonneg (Real.sqrt_nonneg x) hd.le
  constructor
  · nlinarith only [hsq, hl, hn, mul_le_mul_of_nonneg_right hx.1 hd.le]
  · nlinarith only [hsq, hh, Nat.cast_nonneg (α := ℝ) ((a.hi*scale).sqrt+1), mul_le_mul_of_nonneg_right hx.2 hd.le]

def roots (a : Bounds) : ℕ → Bounds
  | 0 => a
  | k+1 => (roots a k).root

theorem roots_sound {a : Bounds} {x : ℝ} (h : a.Holds x) (k : ℕ) :
    (roots a k).Holds (x^(1/(2:ℝ)^k)) := by
  induction k with
  | zero => simpa [roots] using h
  | succ k ih =>
    rw [show (1/(2:ℝ)^(k+1)) = (1/2^k)*(1/2) by rw [pow_succ]; ring,
      Real.rpow_mul (nonneg h), ← Real.sqrt_eq_rpow]
    exact root_sound ih

/-- Binary powering rounds after every multiplication. -/
def powerAux (a : Bounds) (n : ℕ) : ℕ → Bounds
  | 0 => ⟨scale, scale⟩
  | fuel+1 =>
    if n = 0 then ⟨scale, scale⟩
    else
      let p := powerAux (a.mul a) (n/2) fuel
      if n%2 = 0 then p else p.mul a

def power (a : Bounds) (n : ℕ) := powerAux a n n

private theorem powerAux_sound {fuel n : ℕ} (hn : n ≤ fuel) {a : Bounds} {x : ℝ}
    (h : a.Holds x) : (powerAux a n fuel).Holds (x^n) := by
  induction fuel generalizing n a x with
  | zero => simp_all [powerAux, Bounds.Holds]
  | succ fuel ih =>
    rw [powerAux]
    split_ifs with h0 he
    · simp [h0, Bounds.Holds]
    · have heq : n = 2*(n/2) := by omega
      simpa only [← sq, ← pow_mul, ← heq] using ih (n := n/2) (by omega) (mul_sound h h)
    · have heq : n = 2*(n/2)+1 := by omega
      simpa only [← sq, ← pow_mul, ← pow_succ, ← heq] using
        mul_sound (ih (n := n/2) (by omega) (mul_sound h h)) h

theorem power_sound (n : ℕ) {a : Bounds} {x : ℝ} (h : a.Holds x) :
    (power a n).Holds (x^n) := powerAux_sound le_rfl h

def value (q : ℚ) (k n : ℕ) : Bounds := power (roots (enclose q) k) n

theorem value_sound {q : ℚ} (hq : 0 ≤ q) (k n : ℕ) :
    (value q k n).Holds ((q:ℝ)^((n:ℝ)/2^k)) := by
  rw [show (n:ℝ)/2^k = (1/2^k)*n by ring, Real.rpow_mul (Rat.cast_nonneg.mpr hq), Real.rpow_natCast]
  exact power_sound n (roots_sound (enclose_sound hq) k)

end FivePointEnergy.Tasks.G4.Task_G4_4.DyadicPower
