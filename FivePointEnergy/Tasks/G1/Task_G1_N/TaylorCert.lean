module

public import FivePointEnergy.Tasks.G1.Task_G1_N.Terms
public import FivePointEnergy.Shared.PowerLogBounds

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G1-N 的二阶 Taylor 证书框架

两个数值切片 `DeltaPositive` 与 `CoefficientsAndOrigin` 的六个待证量都是

`claim terms u = Σ_j (alpha_j + beta_j * u) * base_j ^ u`

的形式，`base_j ∈ {2, 3, 4}`。本模块把「叶区间上的二阶 Taylor 下界」写成一个可执行
的布尔判定 `leafCheck`，并给出它的可靠性定理 `leafCheck_sound`。

## 提纲

- 证书数据：`BaseEnclosure` 给出 `base ^ m` 与 `base ^ q` 的有理包围，`LogEnclosure`
  给出 `log base` 的有理包围，`Leaf` 给出叶区间 `[p, q]` 与展开点 `m`。
- 判定 `leafCheck` 分四步：核验包围（`encCheck`、`logCheckAll`）、核验区间形状
  （`shapeCheck`）、由区间算术算出 `A`、`B`、`K` 并核验端点条件（`quadCheck`）。
- 可靠性：包围给出 `f(m) ≥ A`、展开点处一阶导的界、以及 `[p, q]` 上 `|f''| ≤ K`；
  二阶 Taylor 余项给出 `f(u) ≥ Q(u)`，其中 `Q` 是严格凹二次式，端点条件给出
  `Q > 0`。
- 链式覆盖：`chainCheck` 把叶表排成首叶 `m = p`、其余叶 `m = q` 的链，
  `chainCheck_sound` 由此得到 `(0, 1)` 上的严格正性。

## 路线与实现

路线层：函数 `f` 在 `[p, q]` 上取展开点 `m ∈ {p, q}`，由 `|f''| ≤ K` 得

`f(u) ≥ f(m) + f'(m) (u - m) - K (u - m)^2 / 2`。

实现层：`A` 是 `f(m)` 的下界；`B` 在 `m = p` 时是 `f'(m)` 的下界，在 `m = q` 时是
`f'(m)` 的上界；`K` 由逐项取绝对值得到。`Q` 在 `[p, q]` 上是凹函数，恒等式

`Q(p + t (q - p)) = (1 - t) Q(p) + t Q(q) + (K / 2) t (1 - t) (p - q)^2`

把端点条件传到整个区间。`f - Q` 的二阶导非负，展开点处一阶导与函数值符号受控，
于是 `f - Q ≥ 0` 在 `[p, q]` 上成立。
-/

@[expose] public section

open scoped BigOperators

namespace FivePointEnergy.Tasks.G1.Task_G1_N

/-! ## 证书数据结构 -/

/-- `base ^ m ∈ [mLo, mHi]` 与 `base ^ q ∈ [qLo, qHi]` 的有理包围。 -/
structure BaseEnclosure where
  base : ℚ
  mLo : ℚ
  mHi : ℚ
  qLo : ℚ
  qHi : ℚ

/-- 一个叶区间 `[p, q]` 及其展开点 `m`。 -/
structure Leaf where
  p : ℚ
  q : ℚ
  m : ℚ
  enc : List BaseEnclosure

/-- `log base ∈ [lo, hi]` 的有理包围。 -/
structure LogEnclosure where
  base : ℚ
  lo : ℚ
  hi : ℚ

/-- `logCheck` 使用的级数截断项数。 -/
def logN : ℕ := 30

/-! ## 包围的查找 -/

/-- 按底数取出包围，缺失时退回空包围。 -/
def encOf : List BaseEnclosure → ℚ → BaseEnclosure
  | [], b => ⟨b, 0, 0, 0, 0⟩
  | e :: es, b => if e.base = b then e else encOf es b

/-- 按底数取出对数包围，缺失时退回空包围。 -/
def logOf : List LogEnclosure → ℚ → LogEnclosure
  | [], b => ⟨b, 0, 0⟩
  | g :: gs, b => if g.base = b then g else logOf gs b

theorem encOf_base (enc : List BaseEnclosure) (b : ℚ) : (encOf enc b).base = b := by
  induction enc with
  | nil => rfl
  | cons e es ih =>
    unfold encOf
    by_cases h : e.base = b
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]; exact ih

theorem logOf_base (logs : List LogEnclosure) (b : ℚ) : (logOf logs b).base = b := by
  induction logs with
  | nil => rfl
  | cons g gs ih =>
    unfold logOf
    by_cases h : g.base = b
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]; exact ih

/-! ## 区间算术 -/

/-- `alpha + beta * m`。 -/
def coeff (T : Term) (m : ℚ) : ℚ := T.alpha + T.beta * m

/-- `c * x` 在 `x ∈ [lo, hi]` 上的下界。 -/
def mulLo (c lo hi : ℚ) : ℚ := if 0 ≤ c then c * lo else c * hi

/-- `c * x` 在 `x ∈ [lo, hi]` 上的上界。 -/
def mulHi (c lo hi : ℚ) : ℚ := if 0 ≤ c then c * hi else c * lo

/-- `d * x` 在 `d ∈ [dLo, dHi]`、`x ∈ [xLo, xHi]`、`0 ≤ xLo` 上的下界。 -/
def prodLo (dLo _dHi xLo xHi : ℚ) : ℚ := if 0 ≤ dLo then dLo * xLo else dLo * xHi

/-- `d * x` 在 `d ∈ [dLo, dHi]`、`x ∈ [xLo, xHi]`、`0 ≤ xLo` 上的上界。 -/
def prodHi (_dLo dHi xLo xHi : ℚ) : ℚ := if 0 ≤ dHi then dHi * xHi else dHi * xLo

/-- 二次下界 `A + B (x - m) - K (x - m)^2 / 2` 在 `x` 处的值。 -/
def Qval (A B K m x : ℚ) : ℚ := A + B * (x - m) - K * (x - m) ^ 2 / 2

/-- `f(m)` 的下界。 -/
def sumA (terms : List Term) (enc : List BaseEnclosure) (m : ℚ) : ℚ :=
  (terms.map fun T => mulLo (coeff T m) (encOf enc T.base).mLo (encOf enc T.base).mHi).sum

/-- `beta + (alpha + beta m) * log base` 的下界。 -/
def dLo (T : Term) (g : LogEnclosure) (m : ℚ) : ℚ := T.beta + mulLo (coeff T m) g.lo g.hi

/-- `beta + (alpha + beta m) * log base` 的上界。 -/
def dHi (T : Term) (g : LogEnclosure) (m : ℚ) : ℚ := T.beta + mulHi (coeff T m) g.lo g.hi

/-- `f'(m)` 的下界。 -/
def sumBLo (terms : List Term) (enc : List BaseEnclosure) (logs : List LogEnclosure) (m : ℚ) : ℚ :=
  (terms.map fun T =>
    let e := encOf enc T.base
    let g := logOf logs T.base
    prodLo (dLo T g m) (dHi T g m) e.mLo e.mHi).sum

/-- `f'(m)` 的上界。 -/
def sumBHi (terms : List Term) (enc : List BaseEnclosure) (logs : List LogEnclosure) (m : ℚ) : ℚ :=
  (terms.map fun T =>
    let e := encOf enc T.base
    let g := logOf logs T.base
    prodHi (dLo T g m) (dHi T g m) e.mLo e.mHi).sum

/-- `[p, q]` 上 `|f''|` 的上界。 -/
def sumK (terms : List Term) (enc : List BaseEnclosure) (logs : List LogEnclosure) (q : ℚ) : ℚ :=
  (terms.map fun T =>
    let e := encOf enc T.base
    let g := logOf logs T.base
    (2 * |T.beta| * g.hi + (|T.alpha| + |T.beta| * q) * g.hi ^ 2) * e.qHi).sum

/-! ## 判定 -/

/-- 核验每个项用到的幂包围。 `m = q` 时 `q` 的包围与 `m` 的包围相同，只需核验一次。 -/
def encCheck (terms : List Term) (L : Leaf) : Bool :=
  terms.all fun T =>
    let e := encOf L.enc T.base
    rpowPointCheck T.base L.m.num L.m.den e.mLo e.mHi &&
    (if L.m = L.q then decide (e.qLo = e.mLo ∧ e.qHi = e.mHi)
     else rpowPointCheck T.base L.q.num L.q.den e.qLo e.qHi)

/-- 核验每个项用到的对数包围。 -/
def logCheckAll (logs : List LogEnclosure) (terms : List Term) : Bool :=
  terms.all fun T =>
    let g := logOf logs T.base
    logCheck T.base logN g.lo g.hi

/-- 核验区间形状与底数条件。 -/
def shapeCheck (terms : List Term) (L : Leaf) : Bool :=
  decide (0 ≤ L.p ∧ L.p ≤ L.q) && terms.all fun T => decide (1 < T.base)

/-- 核验二次下界的系数与端点条件。 -/
def quadCheck (logs : List LogEnclosure) (terms : List Term) (L : Leaf) : Bool :=
  let A := sumA terms L.enc L.m
  let BLo := sumBLo terms L.enc logs L.m
  let BHi := sumBHi terms L.enc logs L.m
  let K := sumK terms L.enc logs L.q
  decide (0 < K) && (decide (L.m = L.p) || decide (L.m = L.q)) &&
  (decide (L.m ≠ L.p) || (decide (0 ≤ Qval A BLo K L.m L.p) &&
    decide (0 < Qval A BLo K L.m L.q))) &&
  (decide (L.m = L.p) || (decide (0 < Qval A BHi K L.m L.p) &&
    decide (0 ≤ Qval A BHi K L.m L.q)))

/-- 一个叶区间上的全部判定。 -/
def leafCheck (logs : List LogEnclosure) (terms : List Term) (L : Leaf) : Bool :=
  encCheck terms L && logCheckAll logs terms && shapeCheck terms L && quadCheck logs terms L

/-! ## 实数侧的定义 -/

/-- `claim terms` 的一阶导数。 -/
noncomputable def claimD (terms : List Term) (u : ℝ) : ℝ :=
  (terms.map fun T =>
    (T.beta + (T.alpha + T.beta * u) * Real.log (T.base : ℝ)) * (T.base : ℝ) ^ u).sum

/-- `claim terms` 的二阶导数。 -/
noncomputable def claimD2 (terms : List Term) (u : ℝ) : ℝ :=
  (terms.map fun T =>
    (2 * T.beta * Real.log (T.base : ℝ) +
      (T.alpha + T.beta * u) * (Real.log (T.base : ℝ)) ^ 2) * (T.base : ℝ) ^ u).sum

/-- 二次下界的实数形式。 -/
noncomputable def Qr (A B K m x : ℝ) : ℝ := A + B * (x - m) - K * (x - m) ^ 2 / 2

/-- `claim terms - Qr A B K m`。 -/
noncomputable def gfun (terms : List Term) (A B K m : ℝ) (u : ℝ) : ℝ :=
  claim terms u - Qr A B K m u

theorem claim_nil (u : ℝ) : claim [] u = 0 := by simp [claim]

theorem claim_cons (T : Term) (ts : List Term) (u : ℝ) :
    claim (T :: ts) u = T.eval u + claim ts u := by
  simp [claim, List.map_cons, List.sum_cons]

theorem claimD_nil (u : ℝ) : claimD [] u = 0 := by simp [claimD]

theorem claimD_cons (T : Term) (ts : List Term) (u : ℝ) :
    claimD (T :: ts) u =
      (T.beta + (T.alpha + T.beta * u) * Real.log (T.base : ℝ)) * (T.base : ℝ) ^ u +
        claimD ts u := by
  simp [claimD, List.map_cons, List.sum_cons]

theorem claimD2_nil (u : ℝ) : claimD2 [] u = 0 := by simp [claimD2]

theorem claimD2_cons (T : Term) (ts : List Term) (u : ℝ) :
    claimD2 (T :: ts) u =
      (2 * T.beta * Real.log (T.base : ℝ) +
        (T.alpha + T.beta * u) * (Real.log (T.base : ℝ)) ^ 2) * (T.base : ℝ) ^ u +
        claimD2 ts u := by
  simp [claimD2, List.map_cons, List.sum_cons]

theorem sumA_nil (enc : List BaseEnclosure) (m : ℚ) : sumA [] enc m = 0 := by simp [sumA]

theorem sumA_cons (T : Term) (ts : List Term) (enc : List BaseEnclosure) (m : ℚ) :
    sumA (T :: ts) enc m =
      mulLo (coeff T m) (encOf enc T.base).mLo (encOf enc T.base).mHi + sumA ts enc m := by
  simp [sumA, List.map_cons, List.sum_cons]

theorem sumBLo_nil (enc : List BaseEnclosure) (logs : List LogEnclosure) (m : ℚ) :
    sumBLo [] enc logs m = 0 := by simp [sumBLo]

theorem sumBLo_cons (T : Term) (ts : List Term) (enc : List BaseEnclosure)
    (logs : List LogEnclosure) (m : ℚ) :
    sumBLo (T :: ts) enc logs m =
      prodLo (dLo T (logOf logs T.base) m) (dHi T (logOf logs T.base) m)
        (encOf enc T.base).mLo (encOf enc T.base).mHi + sumBLo ts enc logs m := by
  simp [sumBLo, List.map_cons, List.sum_cons]

theorem sumBHi_nil (enc : List BaseEnclosure) (logs : List LogEnclosure) (m : ℚ) :
    sumBHi [] enc logs m = 0 := by simp [sumBHi]

theorem sumBHi_cons (T : Term) (ts : List Term) (enc : List BaseEnclosure)
    (logs : List LogEnclosure) (m : ℚ) :
    sumBHi (T :: ts) enc logs m =
      prodHi (dLo T (logOf logs T.base) m) (dHi T (logOf logs T.base) m)
        (encOf enc T.base).mLo (encOf enc T.base).mHi + sumBHi ts enc logs m := by
  simp [sumBHi, List.map_cons, List.sum_cons]

theorem sumK_nil (enc : List BaseEnclosure) (logs : List LogEnclosure) (q : ℚ) :
    sumK [] enc logs q = 0 := by simp [sumK]

theorem sumK_cons (T : Term) (ts : List Term) (enc : List BaseEnclosure)
    (logs : List LogEnclosure) (q : ℚ) :
    sumK (T :: ts) enc logs q =
      (2 * |T.beta| * (logOf logs T.base).hi +
        (|T.alpha| + |T.beta| * q) * (logOf logs T.base).hi ^ 2) * (encOf enc T.base).qHi +
        sumK ts enc logs q := by
  simp [sumK, List.map_cons, List.sum_cons]

/-! ## 区间算术的可靠性 -/

theorem cast_mulLo (c lo hi : ℚ) :
    ((mulLo c lo hi : ℚ) : ℝ) =
      if 0 ≤ (c : ℝ) then (c : ℝ) * (lo : ℝ) else (c : ℝ) * (hi : ℝ) := by
  unfold mulLo
  by_cases h : 0 ≤ c
  · have h' : 0 ≤ (c : ℝ) := Rat.cast_nonneg.mpr h
    simp only [h, h', ↓reduceIte]; push_cast; rfl
  · have h' : ¬(0 ≤ (c : ℝ)) := fun hc => h (Rat.cast_nonneg.mp hc)
    simp only [h, h', ↓reduceIte]; push_cast; rfl

theorem cast_mulHi (c lo hi : ℚ) :
    ((mulHi c lo hi : ℚ) : ℝ) =
      if 0 ≤ (c : ℝ) then (c : ℝ) * (hi : ℝ) else (c : ℝ) * (lo : ℝ) := by
  unfold mulHi
  by_cases h : 0 ≤ c
  · have h' : 0 ≤ (c : ℝ) := Rat.cast_nonneg.mpr h
    simp only [h, h', ↓reduceIte]; push_cast; rfl
  · have h' : ¬(0 ≤ (c : ℝ)) := fun hc => h (Rat.cast_nonneg.mp hc)
    simp only [h, h', ↓reduceIte]; push_cast; rfl

theorem cast_prodLo (dLo dHi xLo xHi : ℚ) :
    ((prodLo dLo dHi xLo xHi : ℚ) : ℝ) =
      if 0 ≤ (dLo : ℝ) then (dLo : ℝ) * (xLo : ℝ) else (dLo : ℝ) * (xHi : ℝ) := by
  unfold prodLo
  by_cases h : 0 ≤ dLo
  · have h' : 0 ≤ (dLo : ℝ) := Rat.cast_nonneg.mpr h
    simp only [h, h', ↓reduceIte]; push_cast; rfl
  · have h' : ¬(0 ≤ (dLo : ℝ)) := fun hc => h (Rat.cast_nonneg.mp hc)
    simp only [h, h', ↓reduceIte]; push_cast; rfl

theorem cast_prodHi (dLo dHi xLo xHi : ℚ) :
    ((prodHi dLo dHi xLo xHi : ℚ) : ℝ) =
      if 0 ≤ (dHi : ℝ) then (dHi : ℝ) * (xHi : ℝ) else (dHi : ℝ) * (xLo : ℝ) := by
  unfold prodHi
  by_cases h : 0 ≤ dHi
  · have h' : 0 ≤ (dHi : ℝ) := Rat.cast_nonneg.mpr h
    simp only [h, h', ↓reduceIte]; push_cast; rfl
  · have h' : ¬(0 ≤ (dHi : ℝ)) := fun hc => h (Rat.cast_nonneg.mp hc)
    simp only [h, h', ↓reduceIte]; push_cast; rfl

theorem cast_coeff (T : Term) (m : ℚ) :
    ((coeff T m : ℚ) : ℝ) = (T.alpha : ℝ) + (T.beta : ℝ) * (m : ℝ) := by
  unfold coeff; push_cast; rfl

theorem cast_dLo (T : Term) (g : LogEnclosure) (m : ℚ) :
    ((dLo T g m : ℚ) : ℝ) = (T.beta : ℝ) +
      (if 0 ≤ ((coeff T m : ℚ) : ℝ) then ((coeff T m : ℚ) : ℝ) * (g.lo : ℝ)
       else ((coeff T m : ℚ) : ℝ) * (g.hi : ℝ)) := by
  unfold dLo; rw [Rat.cast_add, cast_mulLo]

theorem cast_dHi (T : Term) (g : LogEnclosure) (m : ℚ) :
    ((dHi T g m : ℚ) : ℝ) = (T.beta : ℝ) +
      (if 0 ≤ ((coeff T m : ℚ) : ℝ) then ((coeff T m : ℚ) : ℝ) * (g.hi : ℝ)
       else ((coeff T m : ℚ) : ℝ) * (g.lo : ℝ)) := by
  unfold dHi; rw [Rat.cast_add, cast_mulHi]

theorem mulLo_le {c x lo hi : ℝ} (hx : x ∈ Set.Icc lo hi) :
    (if 0 ≤ c then c * lo else c * hi) ≤ c * x := by
  by_cases hc : 0 ≤ c
  · simp only [hc, ↓reduceIte]; exact mul_le_mul_of_nonneg_left hx.1 hc
  · simp only [hc, ↓reduceIte]; exact mul_le_mul_of_nonpos_left hx.2 (le_of_not_ge hc)

theorem mulHi_ge {c x lo hi : ℝ} (hx : x ∈ Set.Icc lo hi) :
    c * x ≤ (if 0 ≤ c then c * hi else c * lo) := by
  by_cases hc : 0 ≤ c
  · simp only [hc, ↓reduceIte]; exact mul_le_mul_of_nonneg_left hx.2 hc
  · simp only [hc, ↓reduceIte]; exact mul_le_mul_of_nonpos_left hx.1 (le_of_not_ge hc)

theorem prodLo_le {d dLo dHi x xLo xHi : ℝ} (hd : d ∈ Set.Icc dLo dHi)
    (hx : x ∈ Set.Icc xLo xHi) (hx0 : 0 ≤ xLo) :
    (if 0 ≤ dLo then dLo * xLo else dLo * xHi) ≤ d * x := by
  have hx0' : 0 ≤ x := le_trans hx0 hx.1
  have h1 : dLo * x ≤ d * x := mul_le_mul_of_nonneg_right hd.1 hx0'
  by_cases h : 0 ≤ dLo
  · simp only [h, ↓reduceIte]; exact le_trans (mul_le_mul_of_nonneg_left hx.1 h) h1
  · simp only [h, ↓reduceIte]; exact le_trans (mul_le_mul_of_nonpos_left hx.2 (le_of_not_ge h)) h1

theorem prodHi_ge {d dLo dHi x xLo xHi : ℝ} (hd : d ∈ Set.Icc dLo dHi)
    (hx : x ∈ Set.Icc xLo xHi) (hx0 : 0 ≤ xLo) :
    d * x ≤ (if 0 ≤ dHi then dHi * xHi else dHi * xLo) := by
  have hx0' : 0 ≤ x := le_trans hx0 hx.1
  have h1 : d * x ≤ dHi * x := mul_le_mul_of_nonneg_right hd.2 hx0'
  by_cases h : 0 ≤ dHi
  · simp only [h, ↓reduceIte]; exact le_trans h1 (mul_le_mul_of_nonneg_left hx.2 h)
  · simp only [h, ↓reduceIte]; exact le_trans h1 (mul_le_mul_of_nonpos_left hx.1 (le_of_not_ge h))

/-! ## 导数 -/

theorem hasDerivAt_const_rpow {x : ℝ} (hx : 0 < x) (y : ℝ) :
    HasDerivAt (fun t : ℝ => x ^ t) (x ^ y * Real.log x) y := by
  have hfun : (fun t : ℝ => x ^ t) = fun t => Real.exp (t * Real.log x) := by
    ext t; rw [Real.rpow_def_of_pos hx, mul_comm]
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ => t * Real.log x) (Real.log x) y := by
    simpa using (hasDerivAt_id y).mul_const (Real.log x)
  have h2 := h1.exp
  convert h2 using 1
  rw [Real.rpow_def_of_pos hx, mul_comm (Real.log x) y]

theorem hasDerivAt_termEval (T : Term) (hb : 0 < (T.base : ℝ)) (u : ℝ) :
    HasDerivAt (fun v => T.eval v)
      ((T.beta + (T.alpha + T.beta * u) * Real.log (T.base : ℝ)) * (T.base : ℝ) ^ u) u := by
  unfold Term.eval
  have hid : HasDerivAt (fun v : ℝ => v) 1 u := hasDerivAt_id u
  have h1 : HasDerivAt (fun v : ℝ => (T.alpha : ℝ) + (T.beta : ℝ) * v)
      ((T.beta : ℝ) * 1) u :=
    (hid.const_mul (T.beta : ℝ)).const_add (T.alpha : ℝ)
  have h2 : HasDerivAt (fun v : ℝ => (T.base : ℝ) ^ v)
      ((T.base : ℝ) ^ u * Real.log (T.base : ℝ)) u := hasDerivAt_const_rpow hb u
  convert h1.mul h2 using 1
  ring

theorem hasDerivAt_claim (terms : List Term) (hb : ∀ T ∈ terms, 0 < (T.base : ℝ)) (u : ℝ) :
    HasDerivAt (claim terms) (claimD terms u) u := by
  induction terms with
  | nil =>
    simp only [claimD, List.map_nil, List.sum_nil]
    exact hasDerivAt_const u (0 : ℝ)
  | cons T ts ih =>
    have hT := hasDerivAt_termEval T (hb T (List.mem_cons_self ..)) u
    have hts := ih (fun S hS => hb S (List.mem_cons_of_mem T hS))
    have hc : claim (T :: ts) = fun v => T.eval v + claim ts v := by
      ext v; exact claim_cons T ts v
    have hd : claimD (T :: ts) u =
        (T.beta + (T.alpha + T.beta * u) * Real.log (T.base : ℝ)) * (T.base : ℝ) ^ u +
          claimD ts u := claimD_cons T ts u
    rw [hc, hd]
    convert hT.add hts using 1

theorem hasDerivAt_claimD (terms : List Term) (hb : ∀ T ∈ terms, 0 < (T.base : ℝ)) (u : ℝ) :
    HasDerivAt (claimD terms) (claimD2 terms u) u := by
  induction terms with
  | nil =>
    simp only [claimD2, List.map_nil, List.sum_nil]
    exact hasDerivAt_const u (0 : ℝ)
  | cons T ts ih =>
    have hbT := hb T (List.mem_cons_self ..)
    have hid : HasDerivAt (fun v : ℝ => v) 1 u := hasDerivAt_id u
    have ha : HasDerivAt (fun v : ℝ => (T.alpha : ℝ) + (T.beta : ℝ) * v)
        ((T.beta : ℝ) * 1) u :=
      (hid.const_mul (T.beta : ℝ)).const_add (T.alpha : ℝ)
    have hb' : HasDerivAt (fun v : ℝ => ((T.alpha : ℝ) + (T.beta : ℝ) * v) *
        Real.log (T.base : ℝ)) ((T.beta : ℝ) * 1 * Real.log (T.base : ℝ)) u :=
      ha.mul_const (Real.log (T.base : ℝ))
    have h1 : HasDerivAt (fun v : ℝ => (T.beta : ℝ) +
        ((T.alpha : ℝ) + (T.beta : ℝ) * v) * Real.log (T.base : ℝ))
        ((T.beta : ℝ) * 1 * Real.log (T.base : ℝ)) u := hb'.const_add (T.beta : ℝ)
    have h2 : HasDerivAt (fun v : ℝ => (T.base : ℝ) ^ v)
        ((T.base : ℝ) ^ u * Real.log (T.base : ℝ)) u := hasDerivAt_const_rpow hbT u
    have hT : HasDerivAt
        (fun v : ℝ => (T.beta + (T.alpha + T.beta * v) * Real.log (T.base : ℝ)) *
          (T.base : ℝ) ^ v)
        ((T.beta * 1 * Real.log (T.base : ℝ)) * (T.base : ℝ) ^ u +
          (T.beta + (T.alpha + T.beta * u) * Real.log (T.base : ℝ)) *
            ((T.base : ℝ) ^ u * Real.log (T.base : ℝ))) u := h1.mul h2
    have hts := ih (fun S hS => hb S (List.mem_cons_of_mem T hS))
    have hc : claimD (T :: ts) = fun v =>
        (T.beta + (T.alpha + T.beta * v) * Real.log (T.base : ℝ)) * (T.base : ℝ) ^ v +
          claimD ts v := by
      ext v; exact claimD_cons T ts v
    have hd : claimD2 (T :: ts) u =
        (2 * T.beta * Real.log (T.base : ℝ) +
          (T.alpha + T.beta * u) * (Real.log (T.base : ℝ)) ^ 2) * (T.base : ℝ) ^ u +
          claimD2 ts u := claimD2_cons T ts u
    rw [hc, hd]
    convert hT.add hts using 1
    ring

set_option linter.unusedVariables false in
theorem hasDerivAt_Qr (A B K m u : ℝ) :
    HasDerivAt (fun v => Qr A B K m v) (B - K * (u - m)) u := by
  unfold Qr
  have hid : HasDerivAt (fun v : ℝ => v) 1 u := hasDerivAt_id u
  have hsub : HasDerivAt (fun v : ℝ => v - m) 1 u := hid.sub_const m
  have hsq : HasDerivAt (fun v : ℝ => (v - m) ^ 2) (2 * (u - m) ^ 1 * 1) u := hsub.pow 2
  have hA : HasDerivAt (fun v : ℝ => A + B * (v - m) - K * (v - m) ^ 2 / 2)
      ((0 + B * 1 - K * (2 * (u - m) ^ 1 * 1) / 2)) u :=
    ((hasDerivAt_const u A).add (hsub.const_mul B)).sub ((hsq.const_mul K).div_const 2)
  convert hA using 1
  ring

theorem hasDerivAt_gfun (terms : List Term) (hb : ∀ T ∈ terms, 0 < (T.base : ℝ))
    (A B K m u : ℝ) :
    HasDerivAt (gfun terms A B K m) (claimD terms u - (B - K * (u - m))) u := by
  unfold gfun
  have h := (hasDerivAt_claim terms hb u).sub (hasDerivAt_Qr A B K m u)
  convert h using 1

theorem hasDerivAt_gfunD (terms : List Term) (hb : ∀ T ∈ terms, 0 < (T.base : ℝ))
    (B K m u : ℝ) :
    HasDerivAt (fun v => claimD terms v - (B - K * (v - m))) (claimD2 terms u + K) u := by
  have h1 := hasDerivAt_claimD terms hb u
  have hid : HasDerivAt (fun v : ℝ => v) 1 u := hasDerivAt_id u
  have hsub : HasDerivAt (fun v : ℝ => v - m) 1 u := hid.sub_const m
  have hc : HasDerivAt (fun _ : ℝ => B) 0 u := hasDerivAt_const u B
  have h2 := hc.sub (hsub.const_mul K)
  have h := h1.sub h2
  convert h using 1
  ring

theorem deriv_gfun (terms : List Term) (hb : ∀ T ∈ terms, 0 < (T.base : ℝ))
    (A B K m u : ℝ) :
    deriv (gfun terms A B K m) u = claimD terms u - (B - K * (u - m)) :=
  (hasDerivAt_gfun terms hb A B K m u).deriv

theorem deriv_deriv_gfun (terms : List Term) (hb : ∀ T ∈ terms, 0 < (T.base : ℝ))
    (A B K m u : ℝ) :
    deriv (deriv (gfun terms A B K m)) u = claimD2 terms u + K := by
  have h1 : deriv (gfun terms A B K m) = fun v => claimD terms v - (B - K * (v - m)) := by
    ext v; exact deriv_gfun terms hb A B K m v
  rw [h1, (hasDerivAt_gfunD terms hb B K m u).deriv]

theorem continuous_claim (terms : List Term) (hb : ∀ T ∈ terms, 0 < (T.base : ℝ)) :
    Continuous (claim terms) :=
  continuous_iff_continuousAt.mpr fun u => (hasDerivAt_claim terms hb u).continuousAt

theorem continuous_claimD (terms : List Term) (hb : ∀ T ∈ terms, 0 < (T.base : ℝ)) :
    Continuous (claimD terms) :=
  continuous_iff_continuousAt.mpr fun u => (hasDerivAt_claimD terms hb u).continuousAt

theorem continuous_gfun (terms : List Term) (hb : ∀ T ∈ terms, 0 < (T.base : ℝ))
    (A B K m : ℝ) : Continuous (gfun terms A B K m) :=
  continuous_iff_continuousAt.mpr fun u => (hasDerivAt_gfun terms hb A B K m u).continuousAt

theorem continuous_deriv_gfun (terms : List Term) (hb : ∀ T ∈ terms, 0 < (T.base : ℝ))
    (A B K m : ℝ) : Continuous (deriv (gfun terms A B K m)) := by
  have h1 : deriv (gfun terms A B K m) = fun v => claimD terms v - (B - K * (v - m)) := by
    ext v; exact deriv_gfun terms hb A B K m v
  rw [h1]
  exact continuous_iff_continuousAt.mpr fun u =>
    (hasDerivAt_gfunD terms hb B K m u).continuousAt

theorem differentiableOn_deriv_gfun (terms : List Term) (hb : ∀ T ∈ terms, 0 < (T.base : ℝ))
    (A B K m : ℝ) (s : Set ℝ) :
    DifferentiableOn ℝ (deriv (gfun terms A B K m)) s := by
  have h1 : deriv (gfun terms A B K m) = fun v => claimD terms v - (B - K * (v - m)) := by
    ext v; exact deriv_gfun terms hb A B K m v
  rw [h1]
  intro u _
  exact (hasDerivAt_gfunD terms hb B K m u).differentiableAt.differentiableWithinAt

theorem differentiableOn_gfun (terms : List Term) (hb : ∀ T ∈ terms, 0 < (T.base : ℝ))
    (A B K m : ℝ) (s : Set ℝ) :
    DifferentiableOn ℝ (gfun terms A B K m) s :=
  fun u _ => (hasDerivAt_gfun terms hb A B K m u).differentiableAt.differentiableWithinAt

/-! ## 二次式的凹性恒等式 -/

theorem Qr_concave (A B K m p q t : ℝ) :
    Qr A B K m (p + t * (q - p)) =
      (1 - t) * Qr A B K m p + t * Qr A B K m q + K / 2 * t * (1 - t) * (p - q) ^ 2 := by
  unfold Qr; ring

theorem cast_Qval (A B K m x : ℚ) :
    ((Qval A B K m x : ℚ) : ℝ) = Qr (A : ℝ) (B : ℝ) (K : ℝ) (m : ℝ) (x : ℝ) := by
  unfold Qval Qr; push_cast; rfl

/-! ## `sumA`、`sumBLo`、`sumBHi`、`sumK` 的界 -/

theorem sumA_le (terms : List Term) (enc : List BaseEnclosure) (m : ℚ)
    (henc : ∀ T ∈ terms, (T.base : ℝ) ^ (m : ℝ) ∈
      Set.Icc ((encOf enc T.base).mLo : ℝ) ((encOf enc T.base).mHi : ℝ)) :
    (sumA terms enc m : ℝ) ≤ claim terms (m : ℝ) := by
  induction terms with
  | nil =>
    rw [sumA_nil, claim_nil]; push_cast; linarith
  | cons T ts ih =>
    have hT := henc T (List.mem_cons_self ..)
    have hts := ih (fun S hS => henc S (List.mem_cons_of_mem T hS))
    rw [sumA_cons, claim_cons]
    push_cast
    have h1 : ((mulLo (coeff T m) (encOf enc T.base).mLo (encOf enc T.base).mHi : ℚ) : ℝ) ≤
        (T.alpha + T.beta * (m : ℝ)) * (T.base : ℝ) ^ (m : ℝ) := by
      rw [cast_mulLo, cast_coeff]
      have hx := mulLo_le (c := ((coeff T m : ℚ) : ℝ)) hT
      rw [cast_coeff] at hx
      exact hx
    have h2 : T.eval (m : ℝ) = (T.alpha + T.beta * (m : ℝ)) * (T.base : ℝ) ^ (m : ℝ) := rfl
    linarith [h1, h2, hts]

theorem sumBLo_le (terms : List Term) (enc : List BaseEnclosure) (logs : List LogEnclosure)
    (m : ℚ)
    (henc : ∀ T ∈ terms, (T.base : ℝ) ^ (m : ℝ) ∈
      Set.Icc ((encOf enc T.base).mLo : ℝ) ((encOf enc T.base).mHi : ℝ))
    (hlog : ∀ T ∈ terms, Real.log (T.base : ℝ) ∈
      Set.Icc ((logOf logs T.base).lo : ℝ) ((logOf logs T.base).hi : ℝ))
    (hnn : ∀ T ∈ terms, (0 : ℝ) ≤ ((encOf enc T.base).mLo : ℝ)) :
    (sumBLo terms enc logs m : ℝ) ≤ claimD terms (m : ℝ) := by
  induction terms with
  | nil =>
    rw [sumBLo_nil, claimD_nil]; push_cast; linarith
  | cons T ts ih =>
    have hT := henc T (List.mem_cons_self ..)
    have hTl := hlog T (List.mem_cons_self ..)
    have hT0 := hnn T (List.mem_cons_self ..)
    have hts := ih (fun S hS => henc S (List.mem_cons_of_mem T hS))
      (fun S hS => hlog S (List.mem_cons_of_mem T hS))
      (fun S hS => hnn S (List.mem_cons_of_mem T hS))
    rw [sumBLo_cons, claimD_cons]
    push_cast
    have h1 : ((prodLo (dLo T (logOf logs T.base) m) (dHi T (logOf logs T.base) m)
        (encOf enc T.base).mLo (encOf enc T.base).mHi : ℚ) : ℝ) ≤
        (T.beta + (T.alpha + T.beta * (m : ℝ)) * Real.log (T.base : ℝ)) *
          (T.base : ℝ) ^ (m : ℝ) := by
      rw [cast_prodLo]
      have hd : (T.beta + (T.alpha + T.beta * (m : ℝ)) * Real.log (T.base : ℝ)) ∈
          Set.Icc ((dLo T (logOf logs T.base) m : ℚ) : ℝ)
            ((dHi T (logOf logs T.base) m : ℚ) : ℝ) := by
        rw [cast_dLo, cast_dHi, cast_coeff]
        have hx := mulLo_le (c := ((coeff T m : ℚ) : ℝ)) hTl
        have hy := mulHi_ge (c := ((coeff T m : ℚ) : ℝ)) hTl
        rw [cast_coeff] at hx hy
        exact ⟨by linarith, by linarith⟩
      exact prodLo_le hd hT hT0
    linarith [h1, hts]

theorem sumBHi_ge (terms : List Term) (enc : List BaseEnclosure) (logs : List LogEnclosure)
    (m : ℚ)
    (henc : ∀ T ∈ terms, (T.base : ℝ) ^ (m : ℝ) ∈
      Set.Icc ((encOf enc T.base).mLo : ℝ) ((encOf enc T.base).mHi : ℝ))
    (hlog : ∀ T ∈ terms, Real.log (T.base : ℝ) ∈
      Set.Icc ((logOf logs T.base).lo : ℝ) ((logOf logs T.base).hi : ℝ))
    (hnn : ∀ T ∈ terms, (0 : ℝ) ≤ ((encOf enc T.base).mLo : ℝ)) :
    claimD terms (m : ℝ) ≤ (sumBHi terms enc logs m : ℝ) := by
  induction terms with
  | nil =>
    rw [sumBHi_nil, claimD_nil]; push_cast; linarith
  | cons T ts ih =>
    have hT := henc T (List.mem_cons_self ..)
    have hTl := hlog T (List.mem_cons_self ..)
    have hT0 := hnn T (List.mem_cons_self ..)
    have hts := ih (fun S hS => henc S (List.mem_cons_of_mem T hS))
      (fun S hS => hlog S (List.mem_cons_of_mem T hS))
      (fun S hS => hnn S (List.mem_cons_of_mem T hS))
    rw [sumBHi_cons, claimD_cons]
    push_cast
    have h1 : (T.beta + (T.alpha + T.beta * (m : ℝ)) * Real.log (T.base : ℝ)) *
          (T.base : ℝ) ^ (m : ℝ) ≤
        ((prodHi (dLo T (logOf logs T.base) m) (dHi T (logOf logs T.base) m)
          (encOf enc T.base).mLo (encOf enc T.base).mHi : ℚ) : ℝ) := by
      rw [cast_prodHi]
      have hd : (T.beta + (T.alpha + T.beta * (m : ℝ)) * Real.log (T.base : ℝ)) ∈
          Set.Icc ((dLo T (logOf logs T.base) m : ℚ) : ℝ)
            ((dHi T (logOf logs T.base) m : ℚ) : ℝ) := by
        rw [cast_dLo, cast_dHi, cast_coeff]
        have hx := mulLo_le (c := ((coeff T m : ℚ) : ℝ)) hTl
        have hy := mulHi_ge (c := ((coeff T m : ℚ) : ℝ)) hTl
        rw [cast_coeff] at hx hy
        exact ⟨by linarith, by linarith⟩
      exact prodHi_ge hd hT hT0
    linarith [h1, hts]

theorem sumK_ge (terms : List Term) (enc : List BaseEnclosure) (logs : List LogEnclosure)
    (p q : ℚ) (u : ℝ) (hp0 : 0 ≤ (p : ℝ)) (hpu : (p : ℝ) ≤ u) (huq : u ≤ (q : ℝ))
    (hbase : ∀ T ∈ terms, 1 < (T.base : ℝ))
    (hlog : ∀ T ∈ terms, Real.log (T.base : ℝ) ∈
      Set.Icc ((logOf logs T.base).lo : ℝ) ((logOf logs T.base).hi : ℝ))
    (henc : ∀ T ∈ terms, (T.base : ℝ) ^ (q : ℝ) ∈
      Set.Icc ((encOf enc T.base).qLo : ℝ) ((encOf enc T.base).qHi : ℝ)) :
    |claimD2 terms u| ≤ (sumK terms enc logs q : ℝ) := by
  induction terms with
  | nil =>
    rw [sumK_nil, claimD2_nil]; norm_num
  | cons T ts ih =>
    have hT := hbase T (List.mem_cons_self ..)
    have hTl := hlog T (List.mem_cons_self ..)
    have hTe := henc T (List.mem_cons_self ..)
    have hts := ih (fun S hS => hbase S (List.mem_cons_of_mem T hS))
      (fun S hS => hlog S (List.mem_cons_of_mem T hS))
      (fun S hS => henc S (List.mem_cons_of_mem T hS))
    rw [sumK_cons, claimD2_cons]
    push_cast
    set L := Real.log (T.base : ℝ)
    set ghi : ℝ := ((logOf logs T.base).hi : ℝ)
    set qHi : ℝ := ((encOf enc T.base).qHi : ℝ)
    have hT1 : 1 ≤ (T.base : ℝ) := (hbase T (List.mem_cons_self ..)).le
    have hL0 : 0 < L := Real.log_pos (hbase T (List.mem_cons_self ..))
    have hLghi : L ≤ ghi := hTl.2
    have hbpos : 0 < (T.base : ℝ) := lt_trans zero_lt_one (hbase T (List.mem_cons_self ..))
    have hbu : (T.base : ℝ) ^ u ≤ qHi :=
      (Real.rpow_le_rpow_of_exponent_le hT1 huq).trans hTe.2
    have habs : |2 * (T.beta : ℝ) * L + ((T.alpha : ℝ) + (T.beta : ℝ) * u) * L ^ 2| ≤
        2 * |(T.beta : ℝ)| * L + (|(T.alpha : ℝ)| + |(T.beta : ℝ)| * u) * L ^ 2 := by
      have h1 : |2 * (T.beta : ℝ) * L| = 2 * |(T.beta : ℝ)| * L := by
        rw [abs_mul, abs_mul, abs_of_pos hL0]; ring
      have h2 : |((T.alpha : ℝ) + (T.beta : ℝ) * u) * L ^ 2| =
          |(T.alpha : ℝ) + (T.beta : ℝ) * u| * L ^ 2 := by
        rw [abs_mul, abs_of_pos (pow_pos hL0 2)]
      have h3 : |(T.alpha : ℝ) + (T.beta : ℝ) * u| ≤
          |(T.alpha : ℝ)| + |(T.beta : ℝ)| * u := by
        have h4 := abs_add_le (T.alpha : ℝ) ((T.beta : ℝ) * u)
        rwa [abs_mul, abs_of_nonneg (le_trans hp0 hpu)] at h4
      calc |2 * (T.beta : ℝ) * L + ((T.alpha : ℝ) + (T.beta : ℝ) * u) * L ^ 2|
          ≤ |2 * (T.beta : ℝ) * L| + |((T.alpha : ℝ) + (T.beta : ℝ) * u) * L ^ 2| :=
            abs_add_le _ _
        _ = 2 * |(T.beta : ℝ)| * L + |(T.alpha : ℝ) + (T.beta : ℝ) * u| * L ^ 2 := by
            rw [h1, h2]
        _ ≤ 2 * |(T.beta : ℝ)| * L + (|(T.alpha : ℝ)| + |(T.beta : ℝ)| * u) * L ^ 2 := by
            have h5 := mul_le_mul_of_nonneg_right h3 (sq_nonneg L)
            linarith
    have hq0 : 0 ≤ (q : ℝ) := le_trans (le_trans hp0 hpu) huq
    have hub : 2 * |(T.beta : ℝ)| * L + (|(T.alpha : ℝ)| + |(T.beta : ℝ)| * u) * L ^ 2 ≤
        2 * |(T.beta : ℝ)| * ghi +
          (|(T.alpha : ℝ)| + |(T.beta : ℝ)| * (q : ℝ)) * ghi ^ 2 := by
      have hnn1 : 0 ≤ 2 * |(T.beta : ℝ)| := mul_nonneg (by norm_num) (abs_nonneg _)
      have hL2 : L ^ 2 ≤ ghi ^ 2 := pow_le_pow_left₀ hL0.le hLghi 2
      have huq' : |(T.beta : ℝ)| * u ≤ |(T.beta : ℝ)| * (q : ℝ) :=
        mul_le_mul_of_nonneg_left huq (abs_nonneg _)
      have h6 : 2 * |(T.beta : ℝ)| * L ≤ 2 * |(T.beta : ℝ)| * ghi :=
        mul_le_mul_of_nonneg_left hLghi hnn1
      have h7 : (|(T.alpha : ℝ)| + |(T.beta : ℝ)| * u) * L ^ 2 ≤
          (|(T.alpha : ℝ)| + |(T.beta : ℝ)| * (q : ℝ)) * ghi ^ 2 := by
        have h8 : |(T.alpha : ℝ)| + |(T.beta : ℝ)| * u ≤
            |(T.alpha : ℝ)| + |(T.beta : ℝ)| * (q : ℝ) := by linarith
        exact mul_le_mul h8 hL2 (sq_nonneg L)
          (add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) hq0))
      linarith
    have hghi0 : 0 ≤ ghi := le_trans hL0.le hLghi
    have hcoef0 : 0 ≤ 2 * |(T.beta : ℝ)| * ghi +
        (|(T.alpha : ℝ)| + |(T.beta : ℝ)| * (q : ℝ)) * ghi ^ 2 := by
      have h1 : 0 ≤ 2 * |(T.beta : ℝ)| * ghi :=
        mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) hghi0
      have h2 : 0 ≤ (|(T.alpha : ℝ)| + |(T.beta : ℝ)| * (q : ℝ)) * ghi ^ 2 :=
        mul_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) hq0)) (sq_nonneg ghi)
      linarith
    have hterm : |(2 * (T.beta : ℝ) * L + ((T.alpha : ℝ) + (T.beta : ℝ) * u) * L ^ 2) *
        (T.base : ℝ) ^ u| ≤
        (2 * |(T.beta : ℝ)| * ghi +
          (|(T.alpha : ℝ)| + |(T.beta : ℝ)| * (q : ℝ)) * ghi ^ 2) * qHi := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hbpos u)]
      calc |2 * (T.beta : ℝ) * L + ((T.alpha : ℝ) + (T.beta : ℝ) * u) * L ^ 2| *
            (T.base : ℝ) ^ u
          ≤ (2 * |(T.beta : ℝ)| * ghi +
              (|(T.alpha : ℝ)| + |(T.beta : ℝ)| * (q : ℝ)) * ghi ^ 2) * (T.base : ℝ) ^ u :=
            mul_le_mul_of_nonneg_right (le_trans habs hub) (Real.rpow_pos_of_pos hbpos u).le
        _ ≤ (2 * |(T.beta : ℝ)| * ghi +
              (|(T.alpha : ℝ)| + |(T.beta : ℝ)| * (q : ℝ)) * ghi ^ 2) * qHi :=
            mul_le_mul_of_nonneg_left hbu hcoef0
    have hsum := abs_add_le
      ((2 * (T.beta : ℝ) * L + ((T.alpha : ℝ) + (T.beta : ℝ) * u) * L ^ 2) *
        (T.base : ℝ) ^ u) (claimD2 ts u)
    linarith [hterm, hsum, hts]

/-! ## `leafCheck` 的可靠性 -/

/-- `leafCheck` 通过时叶区间上的实数包围。 -/
theorem leafCheck_bounds (logs : List LogEnclosure) (terms : List Term) (L : Leaf)
    (h : leafCheck logs terms L = true) :
    (∀ T ∈ terms, (T.base : ℝ) ^ (L.m : ℝ) ∈
      Set.Icc ((encOf L.enc T.base).mLo : ℝ) ((encOf L.enc T.base).mHi : ℝ)) ∧
    (∀ T ∈ terms, (T.base : ℝ) ^ (L.q : ℝ) ∈
      Set.Icc ((encOf L.enc T.base).qLo : ℝ) ((encOf L.enc T.base).qHi : ℝ)) ∧
    (∀ T ∈ terms, Real.log (T.base : ℝ) ∈
      Set.Icc ((logOf logs T.base).lo : ℝ) ((logOf logs T.base).hi : ℝ)) ∧
    (0 ≤ L.p ∧ L.p ≤ L.q) ∧
    (∀ T ∈ terms, 1 < (T.base : ℝ)) ∧
    (∀ T ∈ terms, (0 : ℝ) ≤ ((encOf L.enc T.base).mLo : ℝ)) := by
  simp only [leafCheck, Bool.and_eq_true] at h
  obtain ⟨⟨⟨henc, hlg⟩, hshape⟩, _⟩ := h
  unfold encCheck at henc
  unfold logCheckAll at hlg
  unfold shapeCheck at hshape
  rw [List.all_eq_true] at henc hlg
  simp only [Bool.and_eq_true] at hshape
  obtain ⟨hshape1, hshape2⟩ := hshape
  rw [List.all_eq_true] at hshape2
  have hm : ∀ T ∈ terms, (T.base : ℝ) ^ (L.m : ℝ) ∈
      Set.Icc ((encOf L.enc T.base).mLo : ℝ) ((encOf L.enc T.base).mHi : ℝ) := by
    intro T hT
    have h1 := henc T hT
    simp only [Bool.and_eq_true] at h1
    have hs := rpowPointCheck_sound h1.1
    rwa [← Rat.cast_def] at hs
  have hq : ∀ T ∈ terms, (T.base : ℝ) ^ (L.q : ℝ) ∈
      Set.Icc ((encOf L.enc T.base).qLo : ℝ) ((encOf L.enc T.base).qHi : ℝ) := by
    intro T hT
    have h1 := henc T hT
    simp only [Bool.and_eq_true] at h1
    by_cases hmq : L.m = L.q
    · simp only [hmq, ↓reduceIte] at h1
      obtain ⟨he1, he2⟩ := of_decide_eq_true h1.2
      have hs := hm T hT
      rw [hmq] at hs
      exact ⟨by rw [he1]; exact hs.1, by rw [he2]; exact hs.2⟩
    · simp only [hmq, ↓reduceIte] at h1
      have hs := rpowPointCheck_sound h1.2
      rwa [← Rat.cast_def] at hs
  have hlog : ∀ T ∈ terms, Real.log (T.base : ℝ) ∈
      Set.Icc ((logOf logs T.base).lo : ℝ) ((logOf logs T.base).hi : ℝ) :=
    fun T hT => logCheck_sound (hlg T hT)
  obtain ⟨hp0, hpq⟩ := of_decide_eq_true hshape1
  refine ⟨hm, hq, hlog, ⟨hp0, hpq⟩, ?_, ?_⟩
  · intro T hT
    have h1 : (1 : ℚ) < T.base := of_decide_eq_true (hshape2 T hT)
    have h2 : ((1 : ℚ) : ℝ) < (T.base : ℝ) := Rat.cast_lt.mpr h1
    rwa [Rat.cast_one] at h2
  · intro T hT
    have h1 := henc T hT
    simp only [Bool.and_eq_true] at h1
    exact Rat.cast_nonneg.mpr (of_decide_eq_true h1.1).2.2.1

/-- `quadCheck` 通过时二次下界的系数与端点条件。 -/
theorem quadCheck_parts (logs : List LogEnclosure) (terms : List Term) (L : Leaf)
    (h : quadCheck logs terms L = true) :
    (0 : ℚ) < sumK terms L.enc logs L.q ∧
    (L.m = L.p ∨ L.m = L.q) ∧
    (L.m = L.p →
      (0 : ℚ) ≤ Qval (sumA terms L.enc L.m) (sumBLo terms L.enc logs L.m)
        (sumK terms L.enc logs L.q) L.m L.p ∧
      (0 : ℚ) < Qval (sumA terms L.enc L.m) (sumBLo terms L.enc logs L.m)
        (sumK terms L.enc logs L.q) L.m L.q) ∧
    (L.m ≠ L.p → L.m = L.q →
      (0 : ℚ) < Qval (sumA terms L.enc L.m) (sumBHi terms L.enc logs L.m)
        (sumK terms L.enc logs L.q) L.m L.p ∧
      (0 : ℚ) ≤ Qval (sumA terms L.enc L.m) (sumBHi terms L.enc logs L.m)
        (sumK terms L.enc logs L.q) L.m L.q) := by
  unfold quadCheck at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hK, hE0⟩, hE1⟩, hE2⟩ := h
  refine ⟨hK, hE0, ?_, ?_⟩
  · intro hmp
    obtain h1 | ⟨h1, h2⟩ := hE1
    · exact (h1 hmp).elim
    · exact ⟨h1, h2⟩
  · intro hnp hmq
    obtain h1 | ⟨h1, h2⟩ := hE2
    · exact (hnp h1).elim
    · exact ⟨h1, h2⟩

/-- 二次下界在叶区间上不超过 `claim`。 -/
theorem claim_ge_Qr (logs : List LogEnclosure) (terms : List Term) (L : Leaf)
    (h : leafCheck logs terms L = true) {A K : ℝ} (B : ℝ)
    (hA : A = (sumA terms L.enc L.m : ℝ))
    (hK : K = (sumK terms L.enc logs L.q : ℝ))
    (hB : (L.m = L.p → B = (sumBLo terms L.enc logs L.m : ℝ)) ∧
      (L.m ≠ L.p → L.m = L.q → B = (sumBHi terms L.enc logs L.m : ℝ))) :
    ∀ u ∈ Set.Icc (L.p : ℝ) (L.q : ℝ), Qr A B K (L.m : ℝ) u ≤ claim terms u := by
  obtain ⟨hm, hq, hlog, ⟨hp0, hpq⟩, hbase, hnn⟩ := leafCheck_bounds logs terms L h
  have hbpos : ∀ T ∈ terms, 0 < (T.base : ℝ) :=
    fun T hT => lt_trans zero_lt_one (hbase T hT)
  set pR : ℝ := (L.p : ℝ)
  set qR : ℝ := (L.q : ℝ)
  set mR : ℝ := (L.m : ℝ)
  have hA_le : A ≤ claim terms mR := by rw [hA]; exact sumA_le terms L.enc L.m hm
  have hp0R : 0 ≤ pR := Rat.cast_nonneg.mpr hp0
  have hpqR : pR ≤ qR := Rat.cast_le.mpr hpq
  have hK_ge : ∀ u ∈ Set.Icc pR qR, |claimD2 terms u| ≤ K := by
    intro u hu
    rw [hK]
    exact sumK_ge terms L.enc logs L.p L.q u hp0R hu.1 hu.2 hbase hlog hq
  have hDmono : MonotoneOn (deriv (gfun terms A B K mR)) (Set.Icc pR qR) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc pR qR)
    · exact (continuous_deriv_gfun terms hbpos A B K mR).continuousOn
    · exact differentiableOn_deriv_gfun terms hbpos A B K mR _
    · intro x hx
      rw [interior_Icc] at hx
      have hxx : x ∈ Set.Icc pR qR := Set.Ioo_subset_Icc_self hx
      have hk := hK_ge x hxx
      rw [deriv_deriv_gfun terms hbpos A B K mR x]
      linarith [(abs_le.mp hk).1]
  intro u hu
  have hgu : 0 ≤ gfun terms A B K mR u := by
    by_cases hmp : L.m = L.p
    · have hB' : B = (sumBLo terms L.enc logs L.m : ℝ) := hB.1 hmp
      have hmp' : mR = pR := congrArg (fun x : ℚ => (x : ℝ)) hmp
      have hDlo : (sumBLo terms L.enc logs L.m : ℝ) ≤ claimD terms pR := by
        rw [← hmp']
        exact sumBLo_le terms L.enc logs L.m hm hlog hnn
      have hgm : 0 ≤ gfun terms A B K mR pR := by
        unfold gfun Qr
        rw [hmp'] at hA_le ⊢
        linarith
      have hmono : MonotoneOn (gfun terms A B K mR) (Set.Icc pR qR) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc pR qR)
        · exact (continuous_gfun terms hbpos A B K mR).continuousOn
        · exact differentiableOn_gfun terms hbpos A B K mR _
        · intro x hx
          rw [interior_Icc] at hx
          have hxx : x ∈ Set.Icc pR qR := Set.Ioo_subset_Icc_self hx
          have h1 : deriv (gfun terms A B K mR) pR ≤ deriv (gfun terms A B K mR) x :=
            hDmono (Set.left_mem_Icc.mpr hpqR) hxx hx.1.le
          have h2 : 0 ≤ deriv (gfun terms A B K mR) pR := by
            rw [deriv_gfun terms hbpos A B K mR pR, hmp']
            have h3 : B ≤ claimD terms pR := by rw [hB']; exact hDlo
            linarith
          linarith
      have h4 := hmono (Set.left_mem_Icc.mpr hpqR) hu hu.1
      linarith
    · have hmq : L.m = L.q := by
        have hquad : quadCheck logs terms L = true := by
          simp only [leafCheck, Bool.and_eq_true] at h
          exact h.2
        obtain ⟨_, hE0, _, _⟩ := quadCheck_parts logs terms L hquad
        obtain h1 | h1 := hE0
        · exact (hmp h1).elim
        · exact h1
      have hB' : B = (sumBHi terms L.enc logs L.m : ℝ) := hB.2 hmp hmq
      have hmq' : mR = qR := congrArg (fun x : ℚ => (x : ℝ)) hmq
      have hDhi : claimD terms qR ≤ (sumBHi terms L.enc logs L.m : ℝ) := by
        rw [← hmq']
        exact sumBHi_ge terms L.enc logs L.m hm hlog hnn
      have hgm : 0 ≤ gfun terms A B K mR qR := by
        unfold gfun Qr
        rw [hmq'] at hA_le ⊢
        linarith
      have hanti : AntitoneOn (gfun terms A B K mR) (Set.Icc pR qR) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc pR qR)
        · exact (continuous_gfun terms hbpos A B K mR).continuousOn
        · exact differentiableOn_gfun terms hbpos A B K mR _
        · intro x hx
          rw [interior_Icc] at hx
          have hxx : x ∈ Set.Icc pR qR := Set.Ioo_subset_Icc_self hx
          have h1 : deriv (gfun terms A B K mR) x ≤ deriv (gfun terms A B K mR) qR :=
            hDmono hxx (Set.right_mem_Icc.mpr hpqR) hx.2.le
          have h2 : deriv (gfun terms A B K mR) qR ≤ 0 := by
            rw [deriv_gfun terms hbpos A B K mR qR, hmq']
            have h3 : claimD terms qR ≤ B := by rw [hB']; exact hDhi
            linarith
          linarith
      have h4 := hanti hu (Set.right_mem_Icc.mpr hpqR) hu.2
      linarith
  unfold gfun at hgu
  linarith

/-- `leafCheck` 的可靠性：左端展开给出 `(p, q]` 上的正性，右端展开给出 `[p, q)` 上的正性。 -/
theorem leafCheck_sound (logs : List LogEnclosure) (terms : List Term) (L : Leaf)
    (h : leafCheck logs terms L = true) :
    (L.m = L.p → ∀ u ∈ Set.Ioc (L.p : ℝ) (L.q : ℝ), 0 < claim terms u) ∧
    (L.m = L.q → ∀ u ∈ Set.Ico (L.p : ℝ) (L.q : ℝ), 0 < claim terms u) := by
  have hquad : quadCheck logs terms L = true := by
    simp only [leafCheck, Bool.and_eq_true] at h
    exact h.2
  obtain ⟨hKq, _, hP, hQ⟩ := quadCheck_parts logs terms L hquad
  obtain ⟨hm, hq, hlog, ⟨hp0, hpq⟩, hbase, hnn⟩ := leafCheck_bounds logs terms L h
  have hbpos : ∀ T ∈ terms, 0 < (T.base : ℝ) :=
    fun T hT => lt_trans zero_lt_one (hbase T hT)
  set A : ℝ := (sumA terms L.enc L.m : ℝ)
  set BLo : ℝ := (sumBLo terms L.enc logs L.m : ℝ)
  set BHi : ℝ := (sumBHi terms L.enc logs L.m : ℝ)
  set K : ℝ := (sumK terms L.enc logs L.q : ℝ)
  set pR : ℝ := (L.p : ℝ)
  set qR : ℝ := (L.q : ℝ)
  set mR : ℝ := (L.m : ℝ)
  have hKpos : 0 < K := Rat.cast_pos.mpr hKq
  have hB : (L.m = L.p → (if L.m = L.p then BLo else BHi) = BLo) ∧
      (L.m ≠ L.p → L.m = L.q → (if L.m = L.p then BLo else BHi) = BHi) :=
    ⟨fun h1 => by simp only [h1, ↓reduceIte], fun h1 _ => by simp only [h1, ↓reduceIte]⟩
  have hpqR : pR ≤ qR := Rat.cast_le.mpr hpq
  have hQbound : ∀ u ∈ Set.Icc pR qR,
      Qr A (if L.m = L.p then BLo else BHi) K mR u ≤ claim terms u := by
    intro u hu
    exact claim_ge_Qr logs terms L h (if L.m = L.p then BLo else BHi)
      (rfl : A = (sumA terms L.enc L.m : ℝ))
      (rfl : K = (sumK terms L.enc logs L.q : ℝ)) hB u hu
  constructor
  · intro hmp u hu
    obtain ⟨h1, h2⟩ := hP hmp
    have hQp : 0 ≤ Qr A BLo K mR pR := by
      have h3 : Qr A BLo K mR pR = ((Qval (sumA terms L.enc L.m) (sumBLo terms L.enc logs L.m)
          (sumK terms L.enc logs L.q) L.m L.p : ℚ) : ℝ) := by rw [cast_Qval]
      rw [h3]; exact_mod_cast h1
    have hQq : 0 < Qr A BLo K mR qR := by
      have h3 : Qr A BLo K mR qR = ((Qval (sumA terms L.enc L.m) (sumBLo terms L.enc logs L.m)
          (sumK terms L.enc logs L.q) L.m L.q : ℚ) : ℝ) := by rw [cast_Qval]
      rw [h3]; exact_mod_cast h2
    have hmp' : mR = pR := congrArg (fun x : ℚ => (x : ℝ)) hmp
    have hpq' : pR < qR := by
      refine lt_of_le_of_ne hpqR ?_
      intro heq
      have hplq : L.p = L.q := Rat.cast_injective (α := ℝ) heq
      have hplq' : pR = qR := congrArg (fun x : ℚ => (x : ℝ)) hplq
      rw [hplq'] at hu
      simp at hu
    have hne : qR - pR ≠ 0 := sub_ne_zero.mpr (ne_of_gt hpq')
    set t : ℝ := (u - pR) / (qR - pR)
    have ht0 : 0 < t := div_pos (sub_pos.mpr hu.1) (sub_pos.mpr hpq')
    have ht1 : t ≤ 1 := by
      rw [div_le_one (sub_pos.mpr hpq')]; linarith [hu.2]
    have hu_eq : u = pR + t * (qR - pR) := by
      dsimp [t]; field_simp [hne]; ring
    have hQpos : 0 < Qr A BLo K mR u := by
      have hident := Qr_concave A BLo K mR pR qR t
      rw [← hu_eq] at hident
      rw [hmp'] at hQp hQq hident ⊢
      have hnn1 : 0 ≤ (1 - t) * Qr A BLo K pR pR := mul_nonneg (by linarith) hQp
      have hnn2 : 0 ≤ K / 2 * t * (1 - t) * (pR - qR) ^ 2 := by
        have h1 : 0 ≤ K / 2 := by linarith
        have h2 : 0 ≤ t := le_of_lt ht0
        have h3 : 0 ≤ 1 - t := by linarith
        exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) (sq_nonneg _)
      have hpos : 0 < t * Qr A BLo K pR qR := mul_pos ht0 hQq
      linarith
    have hge := hQbound u ⟨le_of_lt hu.1, hu.2⟩
    simp only [hmp, ↓reduceIte] at hge
    linarith
  · intro hmq u hu
    by_cases hmp : L.m = L.p
    · have hplq : L.p = L.q := by rw [← hmp, hmq]
      have hplq' : pR = qR := congrArg (fun x : ℚ => (x : ℝ)) hplq
      rw [hplq'] at hu
      simp at hu
    · obtain ⟨h1, h2⟩ := hQ hmp hmq
      have hQp : 0 < Qr A BHi K mR pR := by
        have h3 : Qr A BHi K mR pR = ((Qval (sumA terms L.enc L.m) (sumBHi terms L.enc logs L.m)
            (sumK terms L.enc logs L.q) L.m L.p : ℚ) : ℝ) := by rw [cast_Qval]
        rw [h3]; exact_mod_cast h1
      have hQq : 0 ≤ Qr A BHi K mR qR := by
        have h3 : Qr A BHi K mR qR = ((Qval (sumA terms L.enc L.m) (sumBHi terms L.enc logs L.m)
            (sumK terms L.enc logs L.q) L.m L.q : ℚ) : ℝ) := by rw [cast_Qval]
        rw [h3]; exact_mod_cast h2
      have hmq' : mR = qR := congrArg (fun x : ℚ => (x : ℝ)) hmq
      have hne_pq : L.p ≠ L.q := by
        intro heq
        apply hmp
        rw [heq]; exact hmq
      have hpq' : pR < qR := Rat.cast_lt.mpr (lt_of_le_of_ne hpq hne_pq)
      have hne : qR - pR ≠ 0 := sub_ne_zero.mpr (ne_of_gt hpq')
      set t : ℝ := (u - pR) / (qR - pR)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hu.1) (sub_pos.mpr hpq').le
      have ht1 : t < 1 := by
        rw [div_lt_one (sub_pos.mpr hpq')]; linarith [hu.2]
      have hu_eq : u = pR + t * (qR - pR) := by
        dsimp [t]; field_simp [hne]; ring
      have hQpos : 0 < Qr A BHi K mR u := by
        have hident := Qr_concave A BHi K mR pR qR t
        rw [← hu_eq] at hident
        rw [hmq'] at hQp hQq hident ⊢
        have hnn1 : 0 ≤ t * Qr A BHi K qR qR := mul_nonneg ht0 hQq
        have hnn2 : 0 ≤ K / 2 * t * (1 - t) * (pR - qR) ^ 2 := by
          have h1 : 0 ≤ K / 2 := by linarith
          have h2 : 0 ≤ t := ht0
          have h3 : 0 ≤ 1 - t := by linarith
          exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) (sq_nonneg _)
        have hpos : 0 < (1 - t) * Qr A BHi K qR pR := mul_pos (by linarith) hQp
        linarith
      have hge := hQbound u ⟨hu.1, le_of_lt hu.2⟩
      simp only [hmp, ↓reduceIte] at hge
      linarith

/-! ## 链式覆盖 -/

/-- 链上后续叶的判定：每个叶以右端点展开，左端点接上前一个叶的右端点。 -/
def chainAux (logs : List LogEnclosure) (terms : List Term) (prev : ℚ) : List Leaf → Bool
  | [] => decide (prev = 1)
  | L :: Ls => leafCheck logs terms L && decide (L.m = L.q) && decide (L.p = prev) &&
      chainAux logs terms L.q Ls

/-- 链的判定：首叶以左端点 `p = 0` 展开，末叶的右端点是 `1`。 -/
def chainCheck (logs : List LogEnclosure) (terms : List Term) : List Leaf → Bool
  | [] => false
  | L :: Ls => leafCheck logs terms L && decide (L.m = L.p) && decide (L.p = 0) &&
      chainAux logs terms L.q Ls

/-- 链上后续叶的形状：每个叶以右端点展开，左端点接上前一个叶的右端点。 -/
def chainShapeAux (prev : ℚ) : List Leaf → Bool
  | [] => decide (prev = 1)
  | L :: Ls => decide (L.m = L.q) && decide (L.p = prev) && chainShapeAux L.q Ls

/-- 链的形状：首叶以左端点 `p = 0` 展开，末叶的右端点是 `1`。 -/
def chainShape : List Leaf → Bool
  | [] => false
  | L :: Ls => decide (L.m = L.p) && decide (L.p = 0) && chainShapeAux L.q Ls

theorem chainAux_of (logs : List LogEnclosure) (terms : List Term) :
    ∀ (Ls : List Leaf) (prev : ℚ),
      chainShapeAux prev Ls = true → Ls.all (leafCheck logs terms) = true →
      chainAux logs terms prev Ls = true := by
  intro Ls
  induction Ls with
  | nil =>
    intro prev h1 h2
    simpa [chainAux, chainShapeAux] using h1
  | cons L rest ih =>
    intro prev h1 h2
    simp only [chainShapeAux, chainAux, Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢
    simp only [List.all_cons, Bool.and_eq_true] at h2
    exact And.intro (And.intro (And.intro h2.1 h1.1.1) h1.1.2) (ih L.q h1.2 h2.2)

theorem chainCheck_of (logs : List LogEnclosure) (terms : List Term) (Ls : List Leaf)
    (h1 : chainShape Ls = true) (h2 : Ls.all (leafCheck logs terms) = true) :
    chainCheck logs terms Ls = true := by
  cases Ls with
  | nil => cases h1
  | cons L rest =>
    simp only [chainShape, chainCheck, Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢
    simp only [List.all_cons, Bool.and_eq_true] at h2
    exact And.intro (And.intro (And.intro h2.1 h1.1.1) h1.1.2)
      (chainAux_of logs terms rest L.q h1.2 h2.2)

theorem chainAux_sound (logs : List LogEnclosure) (terms : List Term) :
    ∀ (Ls : List Leaf) (prev : ℚ) (u : ℝ),
      chainAux logs terms prev Ls = true → (prev : ℝ) ≤ u → u < 1 → 0 < claim terms u := by
  intro Ls
  induction Ls with
  | nil =>
    intro prev u h hlo hhi
    simp only [chainAux, decide_eq_true_eq] at h
    rw [h] at hlo
    simp only [Rat.cast_one] at hlo
    linarith
  | cons L rest ih =>
    intro prev u h hlo hhi
    simp only [chainAux, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hL, hmq⟩, hp⟩, hrest⟩ := h
    rw [← hp] at hlo
    by_cases hlt : u < (L.q : ℝ)
    · exact (leafCheck_sound logs terms L hL).2 hmq u ⟨hlo, hlt⟩
    · exact ih L.q u hrest (le_of_not_gt hlt) hhi

theorem chainCheck_sound (logs : List LogEnclosure) (terms : List Term) (Ls : List Leaf)
    (h : chainCheck logs terms Ls = true) :
    ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < claim terms u := by
  intro u hu
  cases Ls with
  | nil => cases h
  | cons L rest =>
    simp only [chainCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hL, hmp⟩, hp0⟩, hrest⟩ := h
    by_cases hlt : u < (L.q : ℝ)
    · have hmem : u ∈ Set.Ioc (L.p : ℝ) (L.q : ℝ) := by
        have h0 : (L.p : ℝ) = 0 := by rw [hp0]; exact Rat.cast_zero
        rw [h0]; exact ⟨hu.1, le_of_lt hlt⟩
      exact (leafCheck_sound logs terms L hL).1 hmp u hmem
    · exact chainAux_sound logs terms rest L.q u hrest (le_of_not_gt hlt) hu.2

end FivePointEnergy.Tasks.G1.Task_G1_N
