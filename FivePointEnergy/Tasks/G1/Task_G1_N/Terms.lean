module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# G1-N 数值切片的公共项定义

两个数值切片 `DeltaPositive` 与 `CoefficientsAndOrigin` 的待证量都是

`claim terms u = Σ_j (alpha_j + beta_j * u) * base_j ^ u`

的形式，`base_j ∈ {2, 3, 4}`，`alpha_j, beta_j ∈ ℚ`。本模块登记这些项表，
证书检查器 `Bernstein.lean` 与恒等式模块 `Identities.lean` 都从这里导入。

记 `u = -s / 2`，于是 `s ∈ (-2, 0)` 等价于 `u ∈ (0, 1)`。
-/

namespace FivePointEnergy.Tasks.G1.Task_G1_N

/-- One term `(alpha + beta * u) * base ^ u` with rational data. -/
structure Term where
  base : ℚ
  alpha : ℚ
  beta : ℚ

/-- The real value of a term at `u`. -/
noncomputable def Term.eval (T : Term) (u : ℝ) : ℝ :=
  (T.alpha + T.beta * u) * (T.base : ℝ) ^ u

/-- The real value of a list of terms at `u`. -/
noncomputable def claim (terms : List Term) (u : ℝ) : ℝ :=
  (terms.map (fun T => T.eval u)).sum

/-- `δ(u) = (ψₛ(Γₛ)).eval 0 = 2u·4^u + (312·2^u + 96·3^u - 408·4^u + 48u·2^u + 160u·3^u)/18`. -/
def deltaTerms : List Term :=
  [⟨4, 0, 2⟩, ⟨2, 52 / 3, 8 / 3⟩, ⟨3, 16 / 3, 80 / 9⟩, ⟨4, -68 / 3, 0⟩]

/-- `c₁(u) = negativeCoeff s 1`. -/
def coeffTerm1 : List Term := [⟨2, -13 / 6, -1 / 3⟩, ⟨3, -2 / 3, -10 / 9⟩, ⟨4, 17 / 6, 0⟩]

/-- `c₂(u) = negativeCoeff s 2`. -/
def coeffTerm2 : List Term := [⟨2, 19 / 4, 3 / 4⟩, ⟨3, -2, 2⟩, ⟨4, -11 / 4, 0⟩]

/-- `c₃(u) = negativeCoeff s 3`. -/
def coeffTerm3 : List Term := [⟨2, -67 / 24, -11 / 24⟩, ⟨3, 11 / 6, -17 / 18⟩, ⟨4, 23 / 24, 0⟩]

/-- `c₄(u) = negativeCoeff s 4`. -/
def coeffTerm4 : List Term := [⟨2, 5 / 24, 1 / 24⟩, ⟨3, -1 / 6, 1 / 18⟩, ⟨4, -1 / 24, 0⟩]

/-- The four nonconstant coefficients, indexed by `i : Fin 4`. -/
def coeffTerms (i : Fin 4) : List Term :=
  match i with
  | ⟨0, _⟩ => coeffTerm1
  | ⟨1, _⟩ => coeffTerm2
  | ⟨2, _⟩ => coeffTerm3
  | ⟨3, _⟩ => coeffTerm4

/-- `-(Γₛ).eval 4 = -(c₀ + 4c₁ + 16c₂ + 64c₃ + 1024c₄)` with `c₀ = -4^u`. -/
def originTerms : List Term :=
  [⟨4, 1, 0⟩,
   ⟨2, 26 / 3, 4 / 3⟩, ⟨3, 8 / 3, 40 / 9⟩, ⟨4, -34 / 3, 0⟩,
   ⟨2, -76, -12⟩, ⟨3, 32, -32⟩, ⟨4, 44, 0⟩,
   ⟨2, 536 / 3, 88 / 3⟩, ⟨3, -352 / 3, 544 / 9⟩, ⟨4, -184 / 3, 0⟩,
   ⟨2, -640 / 3, -128 / 3⟩, ⟨3, 512 / 3, -512 / 9⟩, ⟨4, 128 / 3, 0⟩]

end FivePointEnergy.Tasks.G1.Task_G1_N
