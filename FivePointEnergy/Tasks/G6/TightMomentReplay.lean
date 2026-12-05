module

public import FivePointEnergy.Tasks.G6.TightPairMoments
public import FivePointEnergy.Tasks.G6.PairBatches.PairReplay
public import FivePointEnergy.Tasks.G6.Regional
import all FivePointEnergy.Tasks.G6.PairBatches.PairReplay

/-! Packed replay with two explicit supporting-line witnesses per chunk. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.TightMomentReplay

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open FivePointEnergy.Tasks.G6.PairBatches
open TightPairMoments

abbrev Witness := Moment × ℚ

def acceptLeaf (p : PotentialId) (w₉ w₁₁ : Witness) (k : ℕ) (b : Block) : Bool :=
  if k = 9 then checkAt w₉.1 p b w₉.2
  else if k = 11 then checkAt w₁₁.1 p b w₁₁.2
  else if k = 10 then Regional.check p b
  else PairReplay.acceptLeaf [p] k b

private theorem acceptLeaf_sound {p : PotentialId} {w₉ w₁₁ : Witness} {k : ℕ} {b : Block}
    (h : acceptLeaf p w₉ w₁₁ k b = true) : StrictOnBlock p b := by
  unfold acceptLeaf at h
  split at h
  · exact soundAt _ p h
  split at h
  · exact soundAt _ p h
  split at h
  · exact Regional.sound p h
  · exact PairReplay.acceptLeaf_sound h p (by simp)

theorem replay_sound (p : PotentialId) (w₉ w₁₁ : Witness) (b : Block) (n : ℕ) (words : List ℕ)
    (h : checkPackedWith (acceptLeaf p w₉ w₁₁) b n words = true) : StrictOnBlock p b :=
  Task_G6_4.replayPacked_sound (fun _ _ hk => acceptLeaf_sound hk)
    n [b] { rest := words } h b (List.mem_singleton_self b)

end FivePointEnergy.Tasks.G6.TightMomentReplay
