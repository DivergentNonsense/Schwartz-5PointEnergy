module

public import FivePointEnergy.Tasks.G6.PairBatches.PairReplay
import all FivePointEnergy.Tasks.G6.PairBatches.PairReplay
import all FivePointEnergy.Tasks.G6.PairTangent
public import FivePointEnergy.Tasks.G6.SecondMomentTail
public import FivePointEnergy.Tasks.G6.Regional
import FivePointEnergy.Tasks.G6.Task_G6_4

/-! Packed regional and pair checks with the quadratic two-north-pair rule. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.PairBatches.SecondMomentReplay

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

/-- The closed clipping operation exposed to the packed checker. -/
def checkedRoot (root : Block) (cutoff : ℚ) : Block :=
  replace root 0 { root 0 with xhi := min (root 0).xhi cutoff }

/-- Glue the checked closed interval to the analytic tail at their common face. -/
theorem full_root_sound {p : PotentialId} {root : Block} {cutoff : ℚ}
    (tail : ∀ q : Parameters, (cutoff : ℝ) ≤ q 0 0 →
      energy p.potential tbp < energy p.potential (avatar q))
    (lower : StrictOnBlock p (checkedRoot root cutoff)) : StrictOnBlock p root :=
  PairTangent.strictOnBlock_of_below tail lower

/-- Opcodes 10 and 11 check the geometric regions and the two north-pole pairs. -/
def acceptLeaf (p : PotentialId) (k : ℕ) (b : Block) : Bool :=
  if k = 10 then Regional.check p b
  else if k = 11 then SecondMomentTail.checkTwoNorth p b
  else PairReplay.acceptLeaf [p] k b

private theorem acceptLeaf_sound {p : PotentialId} {k : ℕ} {b : Block}
    (h : acceptLeaf p k b = true) : StrictOnBlock p b := by
  unfold acceptLeaf at h
  split at h
  · exact Regional.sound p h
  · split at h
    · exact SecondMomentTail.soundTwoNorth h
    · exact PairReplay.acceptLeaf_sound h p (List.mem_singleton_self p)

theorem replay_sound (p : PotentialId) (b : Block) (n : ℕ) (words : List ℕ)
    (h : checkPackedWith (acceptLeaf p) b n words = true) : StrictOnBlock p b :=
  Task_G6_4.replayPacked_sound (fun _ _ h => acceptLeaf_sound h)
    n [b] { rest := words } h b (List.mem_singleton_self b)

end FivePointEnergy.Tasks.G6.PairBatches.SecondMomentReplay
