module

public import FivePointEnergy.TaskStatements.G1
public import FivePointEnergy.Tasks.G1.Task_G1_N.Terms
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# G1-N 恒等式

把 `TaskStatements/G1.lean` 中 `psi`、`negativeCoeff`、`negativeInterpolant` 的实数表达式
改写成 `Terms.lean` 的 `claim` 形式，代入点为 `u = -s / 2`。两个数值切片
`DeltaPositive` 与 `CoefficientsAndOrigin` 以这三条恒等式为桥接到 `TaylorCert.lean`
的符号证书。

计算路线分三步：`negativeCoeff_eq` 展开 `rhs` 的五项求和；`eval_psi_zero`、
`negInterp_eval_zero`、`negInterp_deriv_eval_zero`、`negInterp_eval_four` 给出
`ψₛ(Γₛ)` 在 0 处与 `Γₛ` 在 0、4 处对系数的线性表达式；余下的有理系数算术由 `ring` 收尾。
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Polynomial

namespace FivePointEnergy.Tasks.G1.Task_G1_N

open FivePointEnergy.TaskStatements.G1

/-- The five-term expansion of `negativeCoeff` against `rhs`. -/
private lemma negativeCoeff_eq (s : ℝ) (i : Fin 5) :
    negativeCoeff s i =
      ((negativeRows i 0 : ℝ) * (2 : ℝ) ^ (-s / 2) +
        (negativeRows i 1 : ℝ) * (3 : ℝ) ^ (-s / 2) +
        (negativeRows i 2 : ℝ) * (4 : ℝ) ^ (-s / 2) +
        (negativeRows i 3 : ℝ) * (s * (2 : ℝ) ^ (-s / 2)) +
        (negativeRows i 4 : ℝ) * (s * (3 : ℝ) ^ (-s / 2))) / 144 := by
  unfold negativeCoeff rhs
  simp [Fin.sum_univ_five]

/-- `ψₛ(P)` at the left endpoint is `s·P(0) − 8·P'(0)`. -/
private lemma eval_psi_zero (s : ℝ) (P : Polynomial ℝ) :
    (psi s P).eval 0 = s * P.eval 0 - 8 * P.derivative.eval 0 := by
  unfold psi
  rw [← Polynomial.C_ofNat 2, ← Polynomial.C_ofNat 4]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring

/-- The basis `![1, X, X^2, X^3, X^5]` is monic at the origin. -/
private lemma negInterp_eval_zero (s : ℝ) :
    (negativeInterpolant s).eval 0 = negativeCoeff s 0 := by
  simp [negativeInterpolant, Fin.sum_univ_five]

/-- Only the linear basis element has a nonzero derivative at the origin. -/
private lemma negInterp_deriv_eval_zero (s : ℝ) :
    (negativeInterpolant s).derivative.eval 0 = negativeCoeff s 1 := by
  simp [negativeInterpolant, Fin.sum_univ_five, Polynomial.derivative_mul,
    Polynomial.derivative_C, Polynomial.derivative_pow, Polynomial.derivative_X]

/-- The basis weights `1, 4, 16, 64, 1024` at `X = 4`. -/
private lemma negInterp_eval_four (s : ℝ) :
    (negativeInterpolant s).eval 4 =
      negativeCoeff s 0 + 4 * negativeCoeff s 1 + 16 * negativeCoeff s 2 +
        64 * negativeCoeff s 3 + 1024 * negativeCoeff s 4 := by
  simp [negativeInterpolant, Fin.sum_univ_five]
  ring

theorem delta_identity (s : ℝ) :
    (psi s (negativeInterpolant s)).eval 0 = claim deltaTerms (-s / 2) := by
  rw [eval_psi_zero, negInterp_eval_zero, negInterp_deriv_eval_zero,
    negativeCoeff_eq s 0, negativeCoeff_eq s 1]
  simp [claim, deltaTerms, Term.eval, negativeRows]
  ring

private lemma coeff_identity_one (s : ℝ) :
    negativeCoeff s 1 = claim coeffTerm1 (-s / 2) := by
  rw [negativeCoeff_eq]
  simp [claim, coeffTerm1, Term.eval, negativeRows]
  ring

private lemma coeff_identity_two (s : ℝ) :
    negativeCoeff s 2 = claim coeffTerm2 (-s / 2) := by
  rw [negativeCoeff_eq]
  simp [claim, coeffTerm2, Term.eval, negativeRows]
  ring

private lemma coeff_identity_three (s : ℝ) :
    negativeCoeff s 3 = claim coeffTerm3 (-s / 2) := by
  rw [negativeCoeff_eq]
  simp [claim, coeffTerm3, Term.eval, negativeRows]
  ring

private lemma coeff_identity_four (s : ℝ) :
    negativeCoeff s 4 = claim coeffTerm4 (-s / 2) := by
  rw [negativeCoeff_eq]
  simp [claim, coeffTerm4, Term.eval, negativeRows]
  ring

theorem coeff_identity (s : ℝ) (i : Fin 4) :
    negativeCoeff s i.succ = claim (coeffTerms i) (-s / 2) := by
  fin_cases i
  · exact coeff_identity_one s
  · exact coeff_identity_two s
  · exact coeff_identity_three s
  · exact coeff_identity_four s

theorem origin_identity (s : ℝ) :
    (negativeInterpolant s).eval 4 = - claim originTerms (-s / 2) := by
  rw [negInterp_eval_four, negativeCoeff_eq s 0, negativeCoeff_eq s 1, negativeCoeff_eq s 2,
    negativeCoeff_eq s 3, negativeCoeff_eq s 4]
  simp [claim, originTerms, Term.eval, negativeRows]
  ring

end FivePointEnergy.Tasks.G1.Task_G1_N
