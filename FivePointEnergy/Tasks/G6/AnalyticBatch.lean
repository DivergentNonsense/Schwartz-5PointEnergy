module

public import FivePointEnergy.Tasks.G6.Batch
public import FivePointEnergy.Tasks.G6.CubicTail
public import FivePointEnergy.Tasks.G6.Regional
public import FivePointEnergy.Tasks.G6.PairTangent
public import FivePointEnergy.Tasks.G6.Task_G6_3
import FivePointEnergy.Tasks.G5.Task_G5_3
import FivePointEnergy.Tasks.G6.Task_G6_2

/-! Packed G6 certificates with an analytic first-coordinate test on energy instructions. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.AnalyticBatch

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

/-- Left endpoints at or above these values certify the entire closed box. -/
def cutoff? : PotentialId → Option ℚ
  | .g3 => some (19 / 10)
  | .g4 => some (13 / 8)
  | .g5Flat => some (3 / 2)
  | .g6 => some (23 / 16)
  | .g10Sharp => some (5 / 4)
  | .g10SharpSharp => none

/-- Exact comparison against the registered lower endpoint. -/
def tailCheck (p : PotentialId) (b : Block) : Bool :=
  match cutoff? p with
  | some c => decide (c ≤ (b 0).xlo)
  | none => false

private theorem cast_ratio_le (a d : ℕ) {x : ℚ} (h : (a : ℚ) / d ≤ x) :
    (a : ℝ) / d ≤ (x : ℝ) := by
  simpa only [Rat.cast_div, Rat.cast_natCast] using
    (Rat.cast_le.mpr h : (((a : ℚ) / d : ℚ) : ℝ) ≤ (x : ℝ))

private theorem tailCheck_sound {p : PotentialId} {b : Block} (h : tailCheck p b = true) :
    StrictOnBlock p b := by
  cases p with
  | g3 => exact CubicTail.strictOnBlock_g3_of_x (cast_ratio_le 19 10 (of_decide_eq_true h))
  | g4 => exact PairTangent.strictOnBlock_g4_of_x (cast_ratio_le 13 8 (of_decide_eq_true h))
  | g5Flat => exact PairTangent.strictOnBlock_g5Flat_of_x (cast_ratio_le 3 2 (of_decide_eq_true h))
  | g6 => exact PairTangent.strictOnBlock_g6_of_x (cast_ratio_le 23 16 (of_decide_eq_true h))
  | g10Sharp => exact PairTangent.strictOnBlock_g10Sharp_of_x (cast_ratio_le 5 4 (of_decide_eq_true h))
  | g10SharpSharp => exact absurd h Bool.false_ne_true

def regionalOpcode (p : PotentialId) (opcode : ℕ) : Bool :=
  match p with
  | .g10SharpSharp => false
  | _ => opcode == 10

/-- In this checker, opcode 10 on ordinary potentials calls the regional proof.
Opcode 10 on the double-sharp potential retains the outside-competition test. -/
def analyticLeafCheck (p : PotentialId) (opcode : ℕ) (b : Block) : Bool :=
  if regionalOpcode p opcode then Regional.check p b
  else if opcode == 11 && tailCheck p b then true
  else packedLeafCheck Task_G6_3.energyLeafImplementation.check p opcode b

private theorem analyticLeafCheck_sound {p : PotentialId} {k : ℕ} {b : Block}
    (h : analyticLeafCheck p k b = true) : StrictOnBlock p b := by
  unfold analyticLeafCheck at h
  split at h
  · exact Regional.sound p h
  · split at h
    · rename_i ht
      simp only [Bool.and_eq_true] at ht
      exact tailCheck_sound ht.2
    · exact Task_G6_4.packedLeafCheck_sound Task_G6_2.proof G5.Task_G5_3.proof
        Task_G6_3.energyLeafImplementation.sound h

/-- Replay the usual packed format, trying the analytic comparison before energy arithmetic. -/
def checkPacked (p : PotentialId) (b : Block) (n : ℕ) (words : List ℕ) : Bool :=
  checkPackedWith (analyticLeafCheck p) b n words

/-- Single-root correctness, including the decoded shape and the full closed root box. -/
theorem checkPacked_sound : PackedReplaySound checkPacked := by
  intro p b n words h
  exact Task_G6_4.replayPacked_sound (acceptLeaf := analyticLeafCheck p)
    (fun _ _ hk => analyticLeafCheck_sound hk) n [b] { rest := words }
    h b (List.mem_singleton_self b)

/-- Check each instruction stream at its own decoded leaf of the fixed mother tree. -/
theorem comparison_of_packed {p root} {rows : List (List (Fin 4) × (ℕ × List ℕ))}
    (accepted : checkBatch (fun data b => checkPacked p b data.1 data.2) root rows = true) :
    BatchComparison p root (rows.map Prod.fst) :=
  batchComparison_of_check (fun data b h => checkPacked_sound p b data.1 data.2 h) accepted

end FivePointEnergy.Tasks.G6.AnalyticBatch
