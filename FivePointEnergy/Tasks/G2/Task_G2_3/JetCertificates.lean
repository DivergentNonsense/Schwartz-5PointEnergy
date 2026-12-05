module

public import FivePointEnergy.Tasks.G2.Task_G2_3.JetBases
import FivePointEnergy.Tasks.G2.Task_G2_3.PowerChecks.North0
import FivePointEnergy.Tasks.G2.Task_G2_3.PowerChecks.North1
import FivePointEnergy.Tasks.G2.Task_G2_3.PowerChecks.North2
import FivePointEnergy.Tasks.G2.Task_G2_3.PowerChecks.North3
import FivePointEnergy.Tasks.G2.Task_G2_3.PowerChecks.Pair01
import FivePointEnergy.Tasks.G2.Task_G2_3.PowerChecks.Pair02
import FivePointEnergy.Tasks.G2.Task_G2_3.PowerChecks.Pair03
import FivePointEnergy.Tasks.G2.Task_G2_3.PowerChecks.Pair12
import FivePointEnergy.Tasks.G2.Task_G2_3.PowerChecks.Pair13
import FivePointEnergy.Tasks.G2.Task_G2_3.PowerChecks.Pair23
import Mathlib.Tactic.FinCases

/-! Assemble the checked truncated products to certify each power used in the local energy.
The replay modules form two import chains to bound concurrent memory use during a fresh build. -/

public section

namespace FivePointEnergy.Tasks.G2.Task_G2_3

open FivePointEnergy.TaskStatements.G2
open FivePointEnergy.Tasks.G2.Task_G2_6.Energy

private structure PowerChecks (data : ℕ → JetArray) : Prop where
  two : checkJet 6 (readJet (data 2)) (mulJet (readJet (data 1)) (readJet (data 1))) = true
  four : checkJet 6 (readJet (data 4)) (mulJet (readJet (data 2)) (readJet (data 2))) = true
  five : checkJet 6 (readJet (data 5)) (mulJet (readJet (data 4)) (readJet (data 1))) = true
  six : checkJet 6 (readJet (data 6)) (mulJet (readJet (data 4)) (readJet (data 2))) = true
  ten : checkJet 6 (readJet (data 10)) (mulJet (readJet (data 5)) (readJet (data 5))) = true

private theorem realizes_power {data : ℕ → JetArray} {F : Series4} (h : PowerChecks data)
    (base : Realizes 6 (readJet (data 1)) F) (k : ℕ) (hk : k ∈ usedExponents) (h3 : k ≠ 3) :
    Realizes 6 (readJet (data k)) (F ^ k) := by
  have r2 : Realizes 6 (readJet (data 2)) (F ^ 2) := by
    simpa only [pow_two] using checkJet_correct h.two (realizes_mul base base)
  have r4 : Realizes 6 (readJet (data 4)) (F ^ 4) := by
    have hr := checkJet_correct h.four (realizes_mul r2 r2)
    rw [← pow_add] at hr
    exact hr
  have r5 : Realizes 6 (readJet (data 5)) (F ^ 5) := by
    simpa only [← pow_succ] using checkJet_correct h.five (realizes_mul r4 base)
  have r6 : Realizes 6 (readJet (data 6)) (F ^ 6) := by
    have hr := checkJet_correct h.six (realizes_mul r4 r2)
    rw [← pow_add] at hr
    exact hr
  have r10 : Realizes 6 (readJet (data 10)) (F ^ 10) := by
    have hr := checkJet_correct h.ten (realizes_mul r5 r5)
    rw [← pow_add] at hr
    exact hr
  simp only [usedExponents, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [pow_one] using base
  · exact r2
  · exact (h3 rfl).elim
  · exact r4
  · exact r5
  · exact r6
  · exact r10

private theorem northChecks (i : Fin 4) : PowerChecks (northPowerData i) := by
  fin_cases i
  · exact ⟨PowerChecks.North0.check2, PowerChecks.North0.check4, PowerChecks.North0.check5,
      PowerChecks.North0.check6, PowerChecks.North0.check10⟩
  · exact ⟨PowerChecks.North1.check2, PowerChecks.North1.check4, PowerChecks.North1.check5,
      PowerChecks.North1.check6, PowerChecks.North1.check10⟩
  · exact ⟨PowerChecks.North2.check2, PowerChecks.North2.check4, PowerChecks.North2.check5,
      PowerChecks.North2.check6, PowerChecks.North2.check10⟩
  · exact ⟨PowerChecks.North3.check2, PowerChecks.North3.check4, PowerChecks.North3.check5,
      PowerChecks.North3.check6, PowerChecks.North3.check10⟩

private theorem pairChecks (i j : Fin 4) (hij : i < j) : PowerChecks (pairPowerData i j) := by
  fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij
  · exact ⟨PowerChecks.Pair01.check2, PowerChecks.Pair01.check4, PowerChecks.Pair01.check5,
      PowerChecks.Pair01.check6, PowerChecks.Pair01.check10⟩
  · exact ⟨PowerChecks.Pair02.check2, PowerChecks.Pair02.check4, PowerChecks.Pair02.check5,
      PowerChecks.Pair02.check6, PowerChecks.Pair02.check10⟩
  · exact ⟨PowerChecks.Pair03.check2, PowerChecks.Pair03.check4, PowerChecks.Pair03.check5,
      PowerChecks.Pair03.check6, PowerChecks.Pair03.check10⟩
  · exact ⟨PowerChecks.Pair12.check2, PowerChecks.Pair12.check4, PowerChecks.Pair12.check5,
      PowerChecks.Pair12.check6, PowerChecks.Pair12.check10⟩
  · exact ⟨PowerChecks.Pair13.check2, PowerChecks.Pair13.check4, PowerChecks.Pair13.check5,
      PowerChecks.Pair13.check6, PowerChecks.Pair13.check10⟩
  · exact ⟨PowerChecks.Pair23.check2, PowerChecks.Pair23.check4, PowerChecks.Pair23.check5,
      PowerChecks.Pair23.check6, PowerChecks.Pair23.check10⟩

theorem realizesNorthPower (i : Fin 4) (k : ℕ) (hk : k ∈ usedExponents) (h3 : k ≠ 3) :
    Realizes 6 (readJet (northPowerData i k))
      (formalNorthBase (selMap (northSel4 i) tbpCenter) ^ k) :=
  realizes_power (northChecks i) (realizesNorthBase i) k hk h3

theorem realizesPairPower (i j : Fin 4) (hij : i < j) (k : ℕ)
    (hk : k ∈ usedExponents) (h3 : k ≠ 3) :
    Realizes 6 (readJet (pairPowerData i j k))
      (formalPairBase (selMap (pairSel i j) tbpCenter) ^ k) :=
  realizes_power (pairChecks i j hij) (realizesPairBase i j hij) k hk h3

end FivePointEnergy.Tasks.G2.Task_G2_3
