module

public import FivePointEnergy.Tasks.G4.Task_G4_1
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! C31 (Schwartz v4, Lemma 7.7). See issue #72. -/

@[expose] public section

noncomputable section

namespace FivePointEnergy.Tasks.G4.Task_G4_3.C31

open FivePointEnergy FivePointEnergy.Contracts
open FivePointEnergy.TaskStatements.G4
open Filter Set

def crossDx (x y : ℝ) : ℝ :=
  x * (y ^ 4 - 1) / (2 * (x ^ 2 + y ^ 2) ^ 2)

private def crossDxy (x y : ℝ) : ℝ :=
  2 * x * y * (1 + x ^ 2 * y ^ 2) / (x ^ 2 + y ^ 2) ^ 3

def crossDxx (x y : ℝ) : ℝ :=
  (1 - y ^ 4) * (3 * x ^ 2 - y ^ 2) / (2 * (x ^ 2 + y ^ 2) ^ 3)

def oppositeD (x : ℝ) : ℝ :=
  x / 8 - 1 / (8 * x ^ 3)

private theorem oppositeBase_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt oppositeBase (oppositeD x) x := by
  have hp := ((hasDerivAt_id x).pow 2).const_add 1
  have hq := ((hasDerivAt_id x).pow 2).const_mul 16
  have h := (hp.pow 2).div hq (by change 16 * x ^ 2 ≠ 0; positivity)
  convert h using 1
  · rfl
  · unfold oppositeD
    dsimp [id]
    field_simp [hx.ne']
    ring

private theorem oppositeD_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt oppositeD ((3 + x ^ 4) / (8 * x ^ 4)) x := by
  have hq := ((hasDerivAt_id x).pow 3).const_mul 8
  have hi := (hasDerivAt_const x (1 : ℝ)).div hq
    (by change 8 * x ^ 3 ≠ 0; positivity)
  have h := ((hasDerivAt_id x).div_const 8).sub hi
  convert h using 1
  · rfl
  · dsimp [id]
    field_simp [hx.ne']
    ring

private theorem poleBase_hasDerivAt (x : ℝ) : HasDerivAt poleBase (x / 2) x := by
  convert (((hasDerivAt_id x).pow 2).const_add 1).div_const 4 using 1
  · rfl
  · dsimp [id]
    ring

private theorem poleD_hasDerivAt (x : ℝ) :
    HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x :=
  (hasDerivAt_id x).div_const 2

private theorem crossBase_hasDerivAt_left {x y : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => crossBase t y) (crossDx x y) x := by
  have hr : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  have hn := (((hasDerivAt_id x).pow 2).const_add 1).mul_const (1 + y ^ 2)
  have hd := ((((hasDerivAt_id x).pow 2).add_const (y ^ 2)).const_mul 4)
  have h := hn.div hd (by change 4 * (x ^ 2 + y ^ 2) ≠ 0; positivity)
  convert h using 1
  · rfl
  · unfold crossDx
    dsimp [id]
    field_simp [hr]
    ring

private theorem crossDx_hasDerivAt_right {x y : ℝ} (hx : 0 < x) :
    HasDerivAt (crossDx x) (crossDxy x y) y := by
  have hr : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  have hn := (((hasDerivAt_id y).pow 4).sub_const 1).const_mul x
  have hd := ((((hasDerivAt_id y).pow 2).const_add (x ^ 2)).pow 2).const_mul 2
  have h := hn.div hd (by change 2 * (x ^ 2 + y ^ 2) ^ 2 ≠ 0; positivity)
  convert h using 1
  · rfl
  · unfold crossDxy
    dsimp [id]
    field_simp [hr]
    ring

private theorem crossDx_hasDerivAt_left {x y : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => crossDx t y) (crossDxx x y) x := by
  have hr : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  have hn := (hasDerivAt_id x).mul_const (y ^ 4 - 1)
  have hd := ((((hasDerivAt_id x).pow 2).add_const (y ^ 2)).pow 2).const_mul 2
  have h := hn.div hd (by change 2 * (x ^ 2 + y ^ 2) ^ 2 ≠ 0; positivity)
  convert h using 1
  · rfl
  · unfold crossDxx
    dsimp [id]
    field_simp [hr]
    ring

theorem crossDxx_nonneg {x y : ℝ} (hx : x ∈ broadInterval)
    (hy : y ∈ broadInterval) : 0 ≤ crossDxx x y := by
  have hx2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 43 / 64) hx.1 2
  have hyPos := Task_G4_1.broadInterval_pos hy
  have hy2 := pow_le_pow_left₀ hyPos.le hy.2 2
  have hy4 := pow_le_pow_left₀ hyPos.le hy.2 4
  unfold crossDxx
  exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)

private theorem theta_eq {s x y : ℝ} (hs : 0 < s) (hx : 0 < x) (hy : 0 < y) :
    theta s x y =
      (oppositeBase x ^ (s / 2) + 2 * poleBase x ^ (s / 2) +
        (oppositeBase y ^ (s / 2) + 2 * poleBase y ^ (s / 2) - energy (riesz s) tbp)) +
          4 * crossBase x y ^ (s / 2) := by
  rw [theta, Task_G4_1.proof.axis_formula x y s hx hy hs]
  unfold otherPairEnergy
  ring

/-- The closed-rectangle inequalities needed for the mixed chain rule. -/
private theorem crossSigns {x y : ℝ} (hx : x ∈ broadInterval) (hy : y ∈ broadInterval) :
    0 < crossBase x y ∧ 0 ≤ crossDx x y * crossDx y x ∧ 0 < crossDxy x y := by
  have hxPos := Task_G4_1.broadInterval_pos hx
  have hyPos := Task_G4_1.broadInterval_pos hy
  have nonpos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hb₁ : b ≤ 1) :
      crossDx a b ≤ 0 := by
    have hbPow : b ^ 4 ≤ (1 : ℝ) ^ 4 := pow_le_pow_left₀ hb hb₁ 4
    unfold crossDx
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos ha (by linarith)) (by positivity)
  refine ⟨Task_G4_1.crossBase_pos hxPos, ?_, ?_⟩
  · exact mul_nonneg_of_nonpos_of_nonpos (nonpos hxPos.le hyPos.le hy.2)
      (nonpos hyPos.le hxPos.le hx.2)
  · unfold crossDxy
    positivity

/-- The mixed derivative expression is positive, including at the edges of the box. -/
private theorem mixedExpression_pos {s x y : ℝ} (hs : s ∈ Set.Icc (13 : ℝ) 16)
    (hx : x ∈ broadInterval) (hy : y ∈ broadInterval) :
    0 < 4 * ((s / 2) * (s / 2 - 1) * crossBase x y ^ (s / 2 - 2) *
      (crossDx x y * crossDx y x) + (s / 2) * crossBase x y ^ (s / 2 - 1) *
      crossDxy x y) := by
  obtain ⟨hbase, hproduct, hcross⟩ := crossSigns hx hy
  have hs₀ : 0 < s / 2 := by linarith [hs.1]
  have hs₁ : 0 < s / 2 - 1 := by linarith [hs.1]
  have hterm : 0 ≤ (s / 2) * (s / 2 - 1) * crossBase x y ^ (s / 2 - 2) *
      (crossDx x y * crossDx y x) :=
    mul_nonneg (by positivity) hproduct
  exact mul_pos (by norm_num) (add_pos_of_nonneg_of_pos hterm (by positivity))

/-- The mixed spatial derivative is positive on the full C31 box. -/
theorem thetaXY_pos {s x y : ℝ} (hs : s ∈ Set.Icc (13 : ℝ) 16)
    (hx : x ∈ broadInterval) (hy : y ∈ broadInterval) : 0 < thetaXY s x y := by
  have hxPos := Task_G4_1.broadInterval_pos hx
  have hyPos := Task_G4_1.broadInterval_pos hy
  have hsPos : 0 < s := by linarith [hs.1]
  let p : ℝ := s / 2
  let oneVariable : ℝ → ℝ := fun t => oppositeBase t ^ p + 2 * poleBase t ^ p
  have hone (u : ℝ) (hu : 0 < u) :
      deriv (fun v => theta s v u) x =
        deriv oneVariable x + 4 * (p * crossBase x u ^ (p - 1) * crossDx x u) := by
    have hfun : (fun v => theta s v u) =ᶠ[nhds x]
        fun v => (oneVariable v + (oneVariable u - energy (riesz s) tbp)) +
          4 * crossBase v u ^ p := by
      filter_upwards [lt_mem_nhds hxPos] with v hv using theta_eq hsPos hv hu
    have hcross :=
      (crossBase_hasDerivAt_left (y := u) hxPos).rpow_const
        (p := p) (Or.inl (Task_G4_1.crossBase_pos (y := u) hxPos).ne')
    have hOne : DifferentiableAt ℝ oneVariable x := by
      unfold oneVariable
      exact ((oppositeBase_hasDerivAt hxPos).rpow_const
        (p := p) (Or.inl (Task_G4_1.oppositeBase_pos hxPos).ne')).differentiableAt.add
          (((poleBase_hasDerivAt x).rpow_const
            (p := p) (Or.inl (Task_G4_1.poleBase_pos x).ne')).const_mul 2).differentiableAt
    have hsum := (hOne.hasDerivAt.add_const (oneVariable u - energy (riesz s) tbp)).add
      (hcross.const_mul 4)
    convert (hsum.congr_of_eventuallyEq hfun).deriv using 1
    ring
  have hRight : HasDerivAt (fun u => crossBase x u) (crossDx y x) y := by
    convert crossBase_hasDerivAt_left (y := x) hyPos using 1
    funext u
    exact Task_G4_1.crossBase_comm x u
  have hPow := hRight.rpow_const (p := p - 1)
    (Or.inl (Task_G4_1.crossBase_pos (y := y) hxPos).ne')
  have hProduct := (hPow.const_mul p).mul (crossDx_hasDerivAt_right (y := y) hxPos)
  have hMixed := (hProduct.const_mul 4).const_add (deriv oneVariable x)
  have hfun : (fun u => deriv (fun v => theta s v u) x) =ᶠ[nhds y]
      fun u => deriv oneVariable x + 4 * (p * crossBase x u ^ (p - 1) * crossDx x u) := by
    filter_upwards [lt_mem_nhds hyPos] with u hu using hone u hu
  rw [thetaXY, (hMixed.congr_of_eventuallyEq hfun).deriv]
  rw [show p - 1 - 1 = p - 2 by ring]
  convert mixedExpression_pos hs hx hy using 1
  unfold p
  ring

/-- The second derivative of a real power at a positive base. -/
def rpowSecond (p a a' a'' : ℝ) : ℝ :=
  p * (p - 1) * a ^ (p - 2) * a' ^ 2 + p * a ^ (p - 1) * a''

private theorem rpowFirst_hasDerivAt {f f' : ℝ → ℝ} {x a'' p : ℝ}
    (h : HasDerivAt f (f' x) x) (h' : HasDerivAt f' a'' x) (hf : 0 < f x) :
    HasDerivAt (fun t => p * f t ^ (p - 1) * f' t)
      (rpowSecond p (f x) (f' x) a'') x := by
  have hpow := h.rpow_const (p := p - 1) (Or.inl hf.ne')
  convert (hpow.const_mul p).mul h' using 1
  unfold rpowSecond
  rw [show p - 1 - 1 = p - 2 by ring]
  ring

private theorem rpowSecond_nonneg {p a a' a'' : ℝ} (hp : 1 < p)
    (ha : 0 < a) (ha'' : 0 ≤ a'') : 0 ≤ rpowSecond p a a' a'' := by
  have hp₀ : 0 < p := by linarith
  have hp₁ : 0 < p - 1 := sub_pos.mpr hp
  unfold rpowSecond
  positivity

private theorem rpowSecond_pos {p a a' a'' : ℝ} (hp : 1 < p)
    (ha : 0 < a) (ha'' : 0 < a'') : 0 < rpowSecond p a a' a'' := by
  have hp₀ : 0 < p := by linarith
  have hp₁ : 0 < p - 1 := sub_pos.mpr hp
  unfold rpowSecond
  positivity

/-- The pure second derivative in the first coordinate on the positive domain. -/
theorem thetaXX_eq {s x y : ℝ} (hsPos : 0 < s) (hxPos : 0 < x) (hyPos : 0 < y) :
    thetaXX s x y =
      rpowSecond (s / 2) (oppositeBase x) (oppositeD x) ((3 + x ^ 4) / (8 * x ^ 4)) +
      2 * rpowSecond (s / 2) (poleBase x) (x / 2) (1 / 2) +
      4 * rpowSecond (s / 2) (crossBase x y) (crossDx x y) (crossDxx x y) := by
  let p : ℝ := s / 2
  let first (t : ℝ) : ℝ :=
    p * oppositeBase t ^ (p - 1) * oppositeD t +
      2 * (p * poleBase t ^ (p - 1) * (t / 2)) +
      4 * (p * crossBase t y ^ (p - 1) * crossDx t y)
  have hfirst : (fun t => deriv (fun v => theta s v y) t) =ᶠ[nhds x] first := by
    filter_upwards [lt_mem_nhds hxPos] with t ht
    have hEq : (fun v => theta s v y) =ᶠ[nhds t]
        fun v => (oppositeBase v ^ p + 2 * poleBase v ^ p +
          (oppositeBase y ^ p + 2 * poleBase y ^ p - energy (riesz s) tbp)) +
            4 * crossBase v y ^ p := by
      filter_upwards [lt_mem_nhds ht] with v hv using theta_eq hsPos hv hyPos
    have hOpp := (oppositeBase_hasDerivAt ht).rpow_const
      (p := p) (Or.inl (Task_G4_1.oppositeBase_pos ht).ne')
    have hPole := (poleBase_hasDerivAt t).rpow_const
      (p := p) (Or.inl (Task_G4_1.poleBase_pos t).ne')
    have hCross := (crossBase_hasDerivAt_left (y := y) ht).rpow_const
      (p := p) (Or.inl (Task_G4_1.crossBase_pos (y := y) ht).ne')
    have hSum := (hOpp.add (hPole.const_mul 2)).add_const
      (oppositeBase y ^ p + 2 * poleBase y ^ p - energy (riesz s) tbp)
    rw [((hSum.add (hCross.const_mul 4)).congr_of_eventuallyEq hEq).deriv]
    unfold first
    ring
  have ha := Task_G4_1.oppositeBase_pos hxPos
  have hb := Task_G4_1.poleBase_pos x
  have hc := Task_G4_1.crossBase_pos (y := y) hxPos
  have hOpp := rpowFirst_hasDerivAt (p := p)
    (oppositeBase_hasDerivAt hxPos) (oppositeD_hasDerivAt hxPos) ha
  have hPole := rpowFirst_hasDerivAt (p := p)
    (poleBase_hasDerivAt x) (poleD_hasDerivAt x) hb
  have hCross := rpowFirst_hasDerivAt (p := p) (f := fun t => crossBase t y)
    (f' := fun t => crossDx t y) (crossBase_hasDerivAt_left hxPos)
      (crossDx_hasDerivAt_left hxPos) hc
  have hSecond := (hOpp.add (hPole.const_mul 2)).add (hCross.const_mul 4)
  rw [thetaXX, (hSecond.congr_of_eventuallyEq hfirst).deriv]
/-- The pure second derivative in the first coordinate is positive on the C31 box. -/
theorem thetaXX_pos {s x y : ℝ} (hs : s ∈ Set.Icc (13 : ℝ) 16)
    (hx : x ∈ broadInterval) (hy : y ∈ broadInterval) : 0 < thetaXX s x y := by
  have hp : 1 < s / 2 := by linarith [hs.1]
  have hsPos : 0 < s := by linarith [hs.1]
  have hxPos := Task_G4_1.broadInterval_pos hx
  have ha := Task_G4_1.oppositeBase_pos hxPos
  have hb := Task_G4_1.poleBase_pos x
  have hc := Task_G4_1.crossBase_pos (y := y) hxPos
  rw [thetaXX_eq hsPos hxPos (Task_G4_1.broadInterval_pos hy)]
  have h₁ := rpowSecond_pos (a' := oppositeD x) hp ha
    (show 0 < (3 + x ^ 4) / (8 * x ^ 4) by positivity)
  have h₂ := rpowSecond_nonneg (a' := x / 2) hp hb (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have h₃ := rpowSecond_nonneg (a' := crossDx x y) hp hc (crossDxx_nonneg hx hy)
  linarith

/-- The pure derivatives exchange under the symmetry of the energy. -/
theorem thetaYY_eq_thetaXX {s x y : ℝ} (hsPos : 0 < s) (hxPos : 0 < x) (hyPos : 0 < y) :
    thetaYY s x y = thetaXX s y x := by
  have hSymm : (fun t => theta s x t) =ᶠ[nhds y] fun t => theta s t x := by
    filter_upwards [lt_mem_nhds hyPos] with t ht
    rw [theta_eq hsPos hxPos ht, theta_eq hsPos ht hxPos, Task_G4_1.crossBase_comm x t]
    ring
  rw [thetaYY, hSymm.deriv.deriv_eq, thetaXX]

/-- The pure second derivative in the other coordinate follows by symmetry. -/
theorem thetaYY_pos {s x y : ℝ} (hs : s ∈ Set.Icc (13 : ℝ) 16)
    (hx : x ∈ broadInterval) (hy : y ∈ broadInterval) : 0 < thetaYY s x y := by
  rw [thetaYY_eq_thetaXX (by linarith [hs.1]) (Task_G4_1.broadInterval_pos hx)
    (Task_G4_1.broadInterval_pos hy)]
  exact thetaXX_pos hs hy hx

/-- The three spatial positivity inequalities from C31 (Schwartz v4, Lemma 7.7). -/
theorem proof :
    ∀ s ∈ Set.Icc (13 : ℝ) 16, ∀ x ∈ broadInterval, ∀ y ∈ broadInterval,
      0 < thetaXX s x y ∧ 0 < thetaYY s x y ∧ 0 < thetaXY s x y := by
  intro s hs x hx y hy
  exact ⟨thetaXX_pos hs hx hy, thetaYY_pos hs hx hy, thetaXY_pos hs hx hy⟩

end FivePointEnergy.Tasks.G4.Task_G4_3.C31
