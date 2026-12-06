module

public import FivePointEnergy.Tasks.G1.Task_G1_N.Terms
public import FivePointEnergy.Shared.PowerLogBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Endpoint Taylor bounds for the six G1-N exponential sums. All polynomial
coefficients and bounds are rational. Each half is parametrized by 0 ≤ t ≤ 1,
starting at the corresponding endpoint. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G1.Task_G1_N.Bernstein

/-- An absolute-error enclosure. -/
structure Ball where
  mid : ℚ
  rad : ℚ

namespace Ball

def exactQ (q : ℚ) : Ball := ⟨q, 0⟩
def segment (lo hi : ℚ) : Ball := ⟨(lo + hi) / 2, (hi - lo) / 2⟩
def Holds (b : Ball) (x : ℝ) : Prop := |x - b.mid| ≤ b.rad

instance : Add Ball := ⟨fun a b => ⟨a.mid + b.mid, a.rad + b.rad⟩⟩
instance : Mul Ball := ⟨fun a b =>
  ⟨a.mid * b.mid, |a.mid| * b.rad + |b.mid| * a.rad + a.rad * b.rad⟩⟩

theorem exact_mem (q : ℚ) : (exactQ q).Holds q := by simp [Holds, exactQ]

theorem segment_mem {l h : ℚ} {x : ℝ} (hl : (l : ℝ) ≤ x) (hh : x ≤ (h : ℝ)) :
    (segment l h).Holds x := by
  simp only [Holds, segment, Rat.cast_div, Rat.cast_ofNat, Rat.cast_add, Rat.cast_sub, abs_le]
  constructor <;> linarith

theorem add_mem {a b : Ball} {x y : ℝ} (hx : a.Holds x) (hy : b.Holds y) :
    (a + b).Holds (x + y) := by
  change |x + y - ((a.mid + b.mid : ℚ) : ℝ)| ≤ ((a.rad + b.rad : ℚ) : ℝ)
  push_cast
  rw [show x + y - (a.mid + b.mid) = (x - a.mid) + (y - b.mid) by ring]
  exact (abs_add_le ..).trans (add_le_add hx hy)

theorem mul_mem {a b : Ball} {x y : ℝ} (hx : a.Holds x) (hy : b.Holds y) :
    (a * b).Holds (x * y) := by
  change |x * y - ((a.mid * b.mid : ℚ) : ℝ)| ≤ ((|a.mid| * b.rad+|b.mid| * a.rad + a.rad * b.rad : ℚ) : ℝ)
  push_cast
  rw [show x * y - (a.mid : ℝ) * b.mid = a.mid * (y - b.mid) + b.mid * (x - a.mid) + (x - a.mid) * (y - b.mid) by ring]
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans ?_) ?_)
  · simp only [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
  · rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem lower {a : Ball} {x : ℝ} (h : a.Holds x) : ((a.mid - a.rad : ℚ) : ℝ) ≤ x := by
  rw [Rat.cast_sub]
  linarith [(abs_le.mp h).1]

end Ball

/-- The polynomial part of each derivative is affine. Differentiating
(A+B*t)*b^(m+d*t) changes its coefficient pair to (B+A*k,B*k), k=d*log b. -/
def jet {R : Type} [Add R] [Mul R] (a b k : R) : ℕ → R × R
  | 0 => (a, b)
  | n + 1 => let j := jet a b k n; (j.2 + j.1 * k, j.2 * k)

private theorem jet_mem {a b k : Ball} {x y z : ℝ}
    (ha : a.Holds x) (hb : b.Holds y) (hk : k.Holds z) (n : ℕ) :
    (jet a b k n).1.Holds (jet x y z n).1 ∧ (jet a b k n).2.Holds (jet x y z n).2 := by
  induction n with
  | zero => exact ⟨ha, hb⟩
  | succ n ih => exact ⟨Ball.add_mem ih.2 (Ball.mul_mem ih.1 hk), Ball.mul_mem ih.2 hk⟩

def start (right : Bool) : ℚ := if right then 1 else 0
def step (right : Bool) : ℚ := if right then - 1 / 2 else 1 / 2

private def argument (r : Bool) (t : ℝ) : ℝ := start r + step r * t

private theorem arg_mem {r : Bool} {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    argument r t ∈ Set.Icc 0 1 := by
  rcases ht with ⟨hl, hu⟩
  cases r <;> norm_num [argument, start, step, Set.mem_Icc] <;> constructor <;> linarith

def initialA (T : Term) (r : Bool) := T.alpha + T.beta * start r
def initialB (T : Term) (r : Bool) := T.beta * step r

private noncomputable def termJet (T : Term) (r : Bool) (n : ℕ) (t : ℝ) : ℝ :=
  let j := jet (initialA T r : ℝ) (initialB T r : ℝ) ((step r : ℝ) * Real.log T.base) n
  (j.1 + j.2 * t) * (T.base : ℝ)^argument r t

private theorem term_deriv {T : Term} (hb : 1 ≤ T.base) (r : Bool) (n : ℕ) (t : ℝ) :
    HasDerivAt (termJet T r n) (termJet T r (n + 1) t) t := by
  have hb' : (0 : ℝ) < T.base := by exact_mod_cast (lt_of_lt_of_le (by decide : (0 : ℚ)<1) hb)
  have hu : HasDerivAt (argument r) (step r : ℝ) t := by
    change HasDerivAt (fun v : ℝ => (start r : ℝ) + (step r : ℝ) * v) _ t
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul (step r : ℝ)).const_add (start r : ℝ))
  have he := (hu.const_mul (Real.log (T.base : ℝ))).exp
  let j := jet (initialA T r : ℝ) (initialB T r : ℝ) ((step r : ℝ) * Real.log T.base) n
  have ha := (((hasDerivAt_id' t).const_mul j.2).const_add j.1)
  convert ha.mul he using 1
  · ext s; simp [termJet, j, Real.rpow_def_of_pos hb', mul_comm]
  · simp [termJet, jet, j, Real.rpow_def_of_pos hb']; ring

private noncomputable def sumJet (ts : List Term) (r : Bool) (n : ℕ) (t : ℝ) :=
  (ts.map fun T => termJet T r n t).sum

private theorem sum_deriv {ts : List Term} (hb : ∀ T ∈ ts, 1 ≤ T.base)
    (r : Bool) (n : ℕ) (t : ℝ) :
    HasDerivAt (sumJet ts r n) (sumJet ts r (n + 1) t) t := by
  induction ts with
  | nil => exact hasDerivAt_const t (0 : ℝ)
  | cons T ts ih =>
    exact (term_deriv (hb T (by simp)) r n t).add (ih (fun s hs => hb s (by simp [hs])))

private theorem sum_zero (ts : List Term) (r : Bool) (t : ℝ) :
    sumJet ts r 0 t = claim ts (argument r t) := by
  unfold sumJet claim
  congr 1
  apply List.map_congr_left
  intro T _
  simp only [termJet, jet, Term.eval, initialA, initialB, argument, Rat.cast_add, Rat.cast_mul]
  ring

/-- On the full half interval 1 ≤ b^u ≤ b. At its starting point b^u is exact. -/
def termBall (logs : ℚ → Ball) (T : Term) (r whole : Bool) (n : ℕ) : Ball :=
  let j := jet (Ball.exactQ (initialA T r)) (Ball.exactQ (initialB T r))
    (Ball.exactQ (step r) * logs T.base) n
  let t := if whole then Ball.segment 0 1 else Ball.exactQ 0
  let p := if whole then Ball.segment 1 T.base else Ball.exactQ (if r then T.base else 1)
  (j.1 + j.2 * t) * p

private theorem term_mem {logs : ℚ → Ball} {T : Term} (hb : 1 ≤ T.base)
    (hl : (logs T.base).Holds (Real.log T.base)) {r whole : Bool} {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) (h0 : whole = false → t = 0) (n : ℕ) :
    (termBall logs T r whole n).Holds (termJet T r n t) := by
  have hj := jet_mem (Ball.exact_mem (initialA T r)) (Ball.exact_mem (initialB T r))
    (Ball.mul_mem (Ball.exact_mem (step r)) hl) n
  refine Ball.mul_mem (Ball.add_mem hj.1 (Ball.mul_mem hj.2 ?_)) ?_
  · cases whole with
    | false => simpa [h0 rfl] using Ball.exact_mem 0
    | true => exact Ball.segment_mem (by simpa using ht.1) (by simpa using ht.2)
  · cases whole with
    | false => cases r <;> simp [h0 rfl, argument, start, step, Ball.Holds, Ball.exactQ]
    | true =>
      have hb' : (1 : ℝ) ≤ T.base := by exact_mod_cast hb
      exact Ball.segment_mem (by simpa using Real.one_le_rpow hb' (arg_mem (r := r) ht).1)
        (by simpa using Real.rpow_le_rpow_of_exponent_le hb' (arg_mem (r := r) ht).2)

def lowerBound (logs : ℚ → Ball) (ts : List Term) (r whole : Bool) (n : ℕ) : ℚ :=
  (ts.map fun T => let b := termBall logs T r whole n; b.mid - b.rad).sum

private theorem bound_le {logs : ℚ → Ball} {ts : List Term}
    (hv : ∀ T ∈ ts, 1 ≤ T.base ∧ (logs T.base).Holds (Real.log T.base))
    {r whole : Bool} {t : ℝ} (ht : t ∈ Set.Icc 0 1) (h0 : whole = false → t = 0) (n : ℕ) :
    (lowerBound logs ts r whole n : ℝ) ≤ sumJet ts r n t := by
  induction ts with
  | nil => simp [lowerBound, sumJet]
  | cons T ts ih =>
    simp only [lowerBound, sumJet, List.map_cons, List.sum_cons, Rat.cast_add]
    have hT := hv T (by simp)
    exact add_le_add (Ball.lower (term_mem hT.1 hT.2 ht h0 n))
      (ih (fun s hs => hv s (by simp [hs])))

/-- Power-basis polynomial of degree at most n. -/
private def poly (c : ℕ → ℚ) : ℕ → ℝ → ℝ
  | 0, _ => c 0
  | n + 1, t => poly c n t + (c (n + 1):ℝ) * t^(n + 1)

def nextCoeff (c : ℕ → ℚ) (j : ℕ) : ℚ := (j + 1) * c (j + 1)

private theorem poly_zero (c : ℕ → ℚ) (n : ℕ) : poly c n 0 = c 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [poly, ih]

private theorem poly_deriv (c : ℕ → ℚ) (n : ℕ) (t : ℝ) :
    HasDerivAt (poly c (n + 1)) (poly (nextCoeff c) n t) t := by
  induction n with
  | zero =>
    convert (hasDerivAt_id' t).const_mul (c 1 : ℝ) |>.const_add (c 0 : ℝ) using 1
    · ext; simp [poly]
    · simp [poly, nextCoeff]
  | succ n ih =>
    apply (ih.add (((hasDerivAt_id' t).pow (n + 2)).const_mul (c (n + 2) : ℝ))).congr_deriv
    simp [poly, nextCoeff]; ring

/-- Coefficients of (1+z)Q(z)+a, in increasing powers of z. -/
def elevate (a : ℚ) : List ℚ → List ℚ
  | [] => [a]
  | b :: bs => (a + b) :: elevate b bs

def controls (c : ℕ → ℚ) : ℕ → List ℚ
  | 0 => [c 0]
  | n + 1 => elevate (c (n + 1)) (controls c n)

private def horner (z : ℝ) : List ℚ → ℝ
  | [] => 0
  | a :: as => a + z * horner z as

private theorem horner_elevate (z : ℝ) (bs : List ℚ) (a : ℚ) :
    horner z (elevate a bs) = a + (1 + z) * horner z bs := by
  induction bs generalizing a with
  | nil => simp [elevate, horner]
  | cons b bs ih => simp [elevate, horner, ih]; ring

/-- Reversed, unnormalized Bernstein coefficients:
P(t) = t^n Q((1-t)/t), including t=1. -/
private theorem bernstein_identity (c : ℕ → ℚ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    t^n * horner ((1 - t) / t) (controls c n) = poly c n t := by
  induction n with
  | zero => simp [poly, controls, horner]
  | succ n ih =>
    rw [controls, horner_elevate, poly, ← ih, pow_succ]
    field_simp
    ring

def positiveControls : List ℚ → Bool
  | [] => false
  | a :: as => decide (0 < a) && as.all fun b => decide (0 ≤ b)

private theorem poly_positive {c : ℕ → ℚ} {n : ℕ} (hc : positiveControls (controls c n) = true)
    {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) : 0 < poly c n t := by
  rw [← bernstein_identity c n ht]
  apply mul_pos (pow_pos ht _)
  have hz : 0 ≤ (1 - t) / t := div_nonneg (by linarith) ht.le
  have nn : ∀ l : List ℚ, (∀ q ∈ l, 0 ≤ q) → 0 ≤ horner ((1 - t) / t) l := by
    intro l h
    induction l with
    | nil => exact le_rfl
    | cons a l ih =>
      exact add_nonneg (Rat.cast_nonneg.mpr (h a (by simp)))
        (mul_nonneg hz (ih (fun b hb => h b (by simp [hb]))))
  cases h : controls c n with
  | nil => simp [h, positiveControls] at hc
  | cons a as =>
    simp only [h, positiveControls, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    exact add_pos_of_pos_of_nonneg (Rat.cast_pos.mpr hc.1) (mul_nonneg hz (nn _ hc.2))

/-- Compare successive derivatives at the endpoint. The last derivative is
bounded on the whole interval; repeated monotonicity gives Taylor's lower bound. -/
def fits (atZero global : ℕ → ℚ) (j : ℕ) (c : ℕ → ℚ) : ℕ → Bool
  | 0 => decide (c 0 ≤ global j)
  | n + 1 => decide (c 0 ≤ atZero j) && fits atZero global (j + 1) (nextCoeff c) n

private theorem poly_lower {f : ℕ → ℝ → ℝ} (hf : ∀ j x, HasDerivAt (f j) (f (j + 1) x) x)
    {a b : ℕ → ℚ} (ha : ∀ j, (a j : ℝ) ≤ f j 0)
    (hb : ∀ j t, t ∈ Set.Icc (0 : ℝ) 1 → (b j : ℝ) ≤ f j t)
    {j n : ℕ} {c : ℕ → ℚ} (hc : fits a b j c n = true) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    poly c n t ≤ f j t := by
  induction n generalizing j c t with
  | zero => exact (Rat.cast_le.mpr (of_decide_eq_true hc)).trans (hb j t ht)
  | succ n ih =>
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hd := fun x => (hf j x).sub (poly_deriv c n x)
    have hm : MonotoneOn (fun x => f j x - poly c (n + 1) x) (Set.Icc 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc ..)
        (fun x _ => (hd x).continuousAt.continuousWithinAt)
        (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          change 0 ≤ deriv (f j - poly c (n + 1)) x
          rw [(hd x).deriv]
          rw [interior_Icc] at hx
          exact sub_nonneg.mpr (ih hc.2 (Set.Ioo_subset_Icc_self hx)))
    have h := hm (show 0 ∈ Set.Icc (0 : ℝ) 1 by constructor <;> norm_num) ht ht.1
    simp only [poly_zero] at h
    linarith [(Rat.cast_le (K := ℝ)).mpr hc.1, ha j]

/-- Compute Taylor coefficients from the certified bounds; rounding downward
keeps the subsequent rational polynomial arithmetic small. -/
def coefficients (a b : ℕ → ℚ) (degree k : ℕ) : ℚ :=
  let q := (if k = degree then b k else a k) / k.factorial
  (⌊q * 2^40⌋ : ℚ) / 2^40

def check (logs : ℚ → Ball) (ts : List Term) (r : Bool) (degree : ℕ) : Bool :=
  let a := lowerBound logs ts r false
  let b := lowerBound logs ts r true
  let c := coefficients a b degree
  positiveControls (controls c degree) && fits a b 0 c degree

private theorem half_positive {logs : ℚ → Ball} {ts : List Term}
    (hv : ∀ T ∈ ts, 1 ≤ T.base ∧ (logs T.base).Holds (Real.log T.base))
    {r : Bool} {n : ℕ} (h : check logs ts r n = true)
    {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) : 0 < claim ts (argument r t) := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨hp, hc⟩ := h
  rw [← sum_zero]
  apply (poly_positive hp ht h1).trans_le
  apply poly_lower (sum_deriv (fun T hT => (hv T hT).1) r)
    (fun j => bound_le hv (by constructor <;> norm_num) (fun _ => rfl) j)
    (fun j x hx => bound_le hv hx (by simp) j) hc ⟨ht.le, h1⟩

theorem positive {logs : ℚ → Ball} {ts : List Term}
    (hv : ∀ T ∈ ts, 1 ≤ T.base ∧ (logs T.base).Holds (Real.log T.base))
    {n m : ℕ} (hl : check logs ts false n = true) (hr : check logs ts true m = true)
    (u : ℝ) (hu : u ∈ Set.Ioo 0 1) : 0 < claim ts u := by
  rcases hu with ⟨h0, h1⟩
  by_cases h : u ≤ 1 / 2
  · have hh := half_positive hv hl (t := 2 * u) (by linarith) (by linarith)
    convert hh using 2; norm_num [argument, start, step]; ring
  · have hh := half_positive hv hr (t := 2 * (1 - u)) (by linarith) (by linarith)
    convert hh using 2; norm_num [argument, start, step]; ring

end FivePointEnergy.Tasks.G1.Task_G1_N.Bernstein
