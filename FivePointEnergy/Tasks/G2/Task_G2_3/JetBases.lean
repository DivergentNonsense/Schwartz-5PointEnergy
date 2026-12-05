module

public import FivePointEnergy.Tasks.G2.Task_G2_3.FormalBases
public import FivePointEnergy.Tasks.G2.Task_G2_3.JetBaseData
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The constant, linear and quadratic denominator coefficients, checked at the centre,
and the two rational point-pair bases. -/

@[expose] public section

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace FivePointEnergy.Tasks.G2.Task_G2_3

open FivePointEnergy.TaskStatements.G2
open FivePointEnergy.Tasks.G2.Task_G2_6.Energy
open MvPowerSeries

private def monomialJet (β : MultiIndex) (r : Quad) : Jet := fun α =>
  if α = β then r else 0

private theorem realizes_monomial (d : ℕ) (β : MultiIndex) (r : Quad) :
    Realizes d (monomialJet β r) (monomial (fIndex β) (realValue r)) := by
  intro α _
  simp only [monomialJet, coeff_monomial, fIndex_injective.eq_iff]
  split <;> simp_all

private theorem fIndex_add (α β : MultiIndex) : fIndex (α + β) = fIndex α + fIndex β := by
  ext i
  simp [fIndex]

private noncomputable def realCenter (q : Fin 4 → Quad) : Coord 4 :=
  WithLp.toLp 2 (fun i => realValue (q i))

private def prodCoordinateJet (q : Fin 4 → Quad) (i j : Fin 4) : Jet :=
  addJet (addJet (addJet (constantJet (q i * q j))
    (monomialJet (Pi.single j 1) (q i)))
    (monomialJet (Pi.single i 1) (q j)))
    (monomialJet (Pi.single i 1 + Pi.single j 1) 1)

private theorem realizes_prodCoordinate (d : ℕ) (q : Fin 4 → Quad) (i j : Fin 4) :
    Realizes d (prodCoordinateJet q i j) (formalVar (realCenter q) i * formalVar (realCenter q) j) := by
  unfold prodCoordinateJet
  convert realizes_add (realizes_add (realizes_add (realizes_constant d (q i * q j))
    (realizes_monomial d (Pi.single j 1) (q i))) (realizes_monomial d (Pi.single i 1) (q j)))
    (realizes_monomial d (Pi.single i 1 + Pi.single j 1) 1) using 1
  simp only [formalVar, realCenter, fIndex_single, fIndex_add, map_mul, map_one,
    add_mul, mul_add, X_def, ← monomial_zero_eq_C_apply, monomial_mul_monomial,
    one_mul, mul_one, zero_add, add_zero]
  ac_rfl

private def normSqJet (q : Fin 4 → Quad) (i j : Fin 4) : Jet :=
  addJet (prodCoordinateJet q i i) (prodCoordinateJet q j j)

private theorem realizes_normSq (d : ℕ) (q : Fin 4 → Quad) (i j : Fin 4) :
    Realizes d (normSqJet q i j) (formalVar (realCenter q) i ^ 2 + formalVar (realCenter q) j ^ 2) := by
  simpa [normSqJet, pow_two] using
    realizes_add (realizes_prodCoordinate d q i i) (realizes_prodCoordinate d q j j)

private def denominatorJet (q : Fin 4 → Quad) (i j : Fin 4) : Jet :=
  addJet (constantJet 1) (normSqJet q i j)

private theorem realizes_denominator (d : ℕ) (q : Fin 4 → Quad) (i j : Fin 4) :
    Realizes d (denominatorJet q i j) (formalDen (realCenter q) i j) := by
  simpa [denominatorJet, formalDen, add_assoc] using
    realizes_add (realizes_one d) (realizes_normSq d q i j)

private theorem constantCoeff_denominator_ne_zero (q : Coord 4) (i j : Fin 4) :
    constantCoeff (formalDen q i j) ≠ 0 := by
  rw [constantCoeff_formalDen]
  positivity

private def northCoordinates (i : Fin 4) : Fin 4 → Quad := selectedCenter (northSel4 i)

private def rightCoordinates (j : Fin 4) : Fin 4 → Quad := fun k =>
  ![0, 0, northCoordinates j 0, northCoordinates j 1] k

private def pairCoordinates (i j : Fin 4) : Fin 4 → Quad := selectedCenter (pairSel i j)

private theorem north_denominator_matches (i j : Fin 4) :
    formalDen (realCenter (northCoordinates i)) 0 1 =
      formalDen (realCenter (pairCoordinates i j)) 0 1 := by
  rfl

private theorem right_denominator_matches (i j : Fin 4) :
    formalDen (realCenter (rightCoordinates j)) 2 3 =
      formalDen (realCenter (pairCoordinates i j)) 2 3 := by
  rfl

private theorem north_inverse_checked (i : Fin 4) :
    checkJet 6
      (mulJet (denominatorJet (northCoordinates i) 0 1) (readJet (northInverseData i)))
      (constantJet 1) = true := by
  fin_cases i <;> decide +kernel

private theorem right_inverse_checked (j : Fin 4) :
    checkJet 6
      (mulJet (denominatorJet (rightCoordinates j) 2 3) (readJet (rightInverseData j)))
      (constantJet 1) = true := by
  fin_cases j <;> decide +kernel

private theorem realizes_northInverse (i : Fin 4) :
    Realizes 6 (readJet (northInverseData i)) (formalDen (realCenter (northCoordinates i)) 0 1)⁻¹ :=
  realizes_inv_of_check (realizes_denominator 6 _ _ _)
    (constantCoeff_denominator_ne_zero _ _ _) (north_inverse_checked i)

private theorem realizes_rightInverse (j : Fin 4) :
    Realizes 6 (readJet (rightInverseData j)) (formalDen (realCenter (rightCoordinates j)) 2 3)⁻¹ :=
  realizes_inv_of_check (realizes_denominator 6 _ _ _)
    (constantCoeff_denominator_ne_zero _ _ _) (right_inverse_checked j)

private def northBaseJet (i : Fin 4) : Jet :=
  mulJet (scaleJet 4 (normSqJet (northCoordinates i) 0 1)) (readJet (northInverseData i))

private def pairNumeratorJet (q : Fin 4 → Quad) : Jet :=
  scaleJet 4 (addJet (addJet (constantJet 1)
    (scaleJet 2 (addJet (prodCoordinateJet q 0 2) (prodCoordinateJet q 1 3))))
    (mulJet (normSqJet q 0 1) (normSqJet q 2 3)))

private def rightBaseJet (i j : Fin 4) : Jet :=
  mulJet (readJet (pairNumeratorData i j)) (readJet (rightInverseData j))

private def pairBaseJet (i j : Fin 4) : Jet :=
  mulJet (readJet (leftInverseData i)) (readJet (pairRightBaseData i j))

private theorem pair_center (i j : Fin 4) :
    realCenter (pairCoordinates i j) = selMap (pairSel i j) tbpCenter :=
  selectedCenter_real _

private theorem north_center (i : Fin 4) :
    realCenter (northCoordinates i) = selMap (northSel4 i) tbpCenter :=
  selectedCenter_real _

private theorem realizes_northBaseJet (i : Fin 4) :
    Realizes 6 (northBaseJet i) (formalNorthBase (selMap (northSel4 i) tbpCenter)) := by
  rw [← north_center]
  simpa [northBaseJet, formalNorthBase, map_ofNat] using
    realizes_mul (realizes_scale 4 (realizes_normSq 6 _ 0 1)) (realizes_northInverse i)

private noncomputable def formalPairNumerator (q : Coord 4) : Series4 :=
  4 * (1 + 2 * (formalVar q 0 * formalVar q 2 + formalVar q 1 * formalVar q 3) +
    (formalVar q 0 ^ 2 + formalVar q 1 ^ 2) * (formalVar q 2 ^ 2 + formalVar q 3 ^ 2))

private theorem realizes_pairNumeratorJet (i j : Fin 4) :
    Realizes 6 (pairNumeratorJet (pairCoordinates i j))
      (formalPairNumerator (realCenter (pairCoordinates i j))) := by
  simpa [pairNumeratorJet, formalPairNumerator, map_ofNat] using
    realizes_scale 4 (realizes_add
      (realizes_add (realizes_one 6) (realizes_scale 2
        (realizes_add (realizes_prodCoordinate 6 (pairCoordinates i j) 0 2)
          (realizes_prodCoordinate 6 (pairCoordinates i j) 1 3))))
      (realizes_mul (realizes_normSq 6 (pairCoordinates i j) 0 1)
        (realizes_normSq 6 (pairCoordinates i j) 2 3)))

private theorem realizes_pairNumerator (i j : Fin 4) (hij : i < j) :
    Realizes 6 (readJet (pairNumeratorData i j))
      (formalPairNumerator (realCenter (pairCoordinates i j))) := by
  apply checkJet_correct _ (realizes_pairNumeratorJet i j)
  fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij
  all_goals decide +kernel

private theorem realizes_rightBase (i j : Fin 4) (hij : i < j) :
    Realizes 6 (readJet (pairRightBaseData i j))
      (formalPairNumerator (realCenter (pairCoordinates i j)) *
        (formalDen (realCenter (pairCoordinates i j)) 2 3)⁻¹) := by
  have hr := realizes_rightInverse j
  rw [right_denominator_matches i j] at hr
  apply checkJet_correct (g := rightBaseJet i j) _ (realizes_mul (realizes_pairNumerator i j hij) hr)
  fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij
  all_goals decide +kernel

private theorem realizes_pairBaseJet (i j : Fin 4) (hij : i < j) :
    Realizes 6 (pairBaseJet i j) (formalPairBase (selMap (pairSel i j) tbpCenter)) := by
  rw [← pair_center]
  have hl := realizes_northInverse i
  rw [north_denominator_matches i j] at hl
  simpa [pairBaseJet, formalPairBase, formalPairNumerator, leftInverseData, mul_assoc,
    mul_left_comm, mul_comm] using realizes_mul hl (realizes_rightBase i j hij)

theorem realizesNorthBase (i : Fin 4) :
    Realizes 6 (readJet (northPowerData i 1)) (formalNorthBase (selMap (northSel4 i) tbpCenter)) := by
  apply checkJet_correct _ (realizes_northBaseJet i)
  fin_cases i <;> decide +kernel

theorem realizesPairBase (i j : Fin 4) (hij : i < j) :
    Realizes 6 (readJet (pairPowerData i j 1)) (formalPairBase (selMap (pairSel i j) tbpCenter)) := by
  apply checkJet_correct _ (realizes_pairBaseJet i j hij)
  fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij
  all_goals decide +kernel

end FivePointEnergy.Tasks.G2.Task_G2_3
