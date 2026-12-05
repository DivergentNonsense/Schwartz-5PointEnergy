module

public import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FinCases

/-! A four-coordinate box form of the multivariate power series convolution. -/

public section

open scoped BigOperators

namespace FivePointEnergy.Tasks.G2.Task_G2_3

private abbrev Indices := ℕ × ℕ × ℕ × ℕ
private abbrev MultiIndex := Fin 4 →₀ ℕ

private def point (a : Indices) : Fin 4 → ℕ := ![a.1, a.2.1, a.2.2.1, a.2.2.2]

private def box (α : Fin 4 → ℕ) : Finset Indices :=
  Finset.range (α 0 + 1) ×ˢ (Finset.range (α 1 + 1) ×ˢ
    (Finset.range (α 2 + 1) ×ˢ Finset.range (α 3 + 1)))

private noncomputable def split (α : Fin 4 → ℕ) : Indices ↪ MultiIndex × MultiIndex where
  toFun a := (Finsupp.equivFunOnFinite.symm (point a),
    Finsupp.equivFunOnFinite.symm fun i => α i - point a i)
  inj' := by
    intro a b h
    have coord (i : Fin 4) := congrArg (fun z : MultiIndex × MultiIndex => z.1 i) h
    exact Prod.ext (coord 0) (Prod.ext (coord 1) (Prod.ext (coord 2) (coord 3)))

private theorem antidiagonal_box (α : Fin 4 → ℕ) :
    Finset.antidiagonal (Finsupp.equivFunOnFinite.symm α) = (box α).map (split α) := by
  classical
  ext p
  simp only [Finset.mem_antidiagonal, Finset.mem_map]
  constructor
  · intro hp
    have coord (i : Fin 4) : p.1 i + p.2 i = α i := by
      simpa only [Finsupp.add_apply, Finsupp.coe_equivFunOnFinite_symm] using
        congrArg (fun x : MultiIndex => x i) hp
    let a : Indices := ⟨p.1 0, p.1 1, p.1 2, p.1 3⟩
    have hpoint (i : Fin 4) : point a i = p.1 i := by fin_cases i <;> rfl
    refine ⟨a, ?_, ?_⟩
    · have hle (i : Fin 4) : p.1 i ≤ α i := by have := coord i; omega
      simpa only [box, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff, a] using
        And.intro (hle 0) (And.intro (hle 1) (And.intro (hle 2) (hle 3)))
    · apply Prod.ext
      · ext i
        exact hpoint i
      · ext i
        change α i - point a i = p.2 i
        rw [hpoint]
        have := coord i
        omega
  · rintro ⟨a, ha, rfl⟩
    ext i
    change point a i + (α i - point a i) = α i
    simp only [box, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] at ha
    have hle : point a i ≤ α i := by
      fin_cases i
      · exact ha.1
      · exact ha.2.1
      · exact ha.2.2.1
      · exact ha.2.2.2
    omega

/-- A coefficient of a product is a sum over the four bounded coordinate indices. -/
theorem coeff_mul_box {S : Type*} [Semiring S] (α : Fin 4 → ℕ)
    (p q : MvPowerSeries (Fin 4) S) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm α) (p * q) =
      ∑ a0 ∈ Finset.range (α 0 + 1), ∑ a1 ∈ Finset.range (α 1 + 1),
        ∑ a2 ∈ Finset.range (α 2 + 1), ∑ a3 ∈ Finset.range (α 3 + 1),
          MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![a0, a1, a2, a3]) p *
            MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm
              (fun i => α i - (![a0, a1, a2, a3] : Fin 4 → ℕ) i)) q := by
  classical
  rw [MvPowerSeries.coeff_mul, antidiagonal_box]
  simp only [Finset.sum_map, box, Finset.sum_product, split, Function.Embedding.coeFn_mk, point]

end FivePointEnergy.Tasks.G2.Task_G2_3
