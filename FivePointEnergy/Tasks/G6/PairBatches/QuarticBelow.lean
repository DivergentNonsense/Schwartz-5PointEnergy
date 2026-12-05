module

public import FivePointEnergy.Tasks.G6.Batch
public import FivePointEnergy.Tasks.G6.Regional
public import FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.PairInterval
import FivePointEnergy.Tasks.G6.Task_G6_2
import FivePointEnergy.Tasks.G5.Task_G5_3

/-! Packed quartic comparison certificates below the analytic cutoff. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.PairBatches.QuarticBelow

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

def checkedRoot (root : Block) : Block :=
  replace root 0 { root 0 with xhi := min (root 0).xhi (13 / 8) }

private theorem full_root_sound {root : Block} (h : StrictOnBlock .g4 (checkedRoot root)) :
    StrictOnBlock .g4 root := by
  intro x hx hd
  by_cases ht : (13 / 8 : ℝ) ≤ (x 0).1
  · exact PairTangent.energy_g4_gt_of_x (parametersOf x) ht
  · apply h x _ hd
    apply in_replace hx
    have h₀ := hx 0
    refine ⟨h₀.1, ?_, h₀.2.2⟩
    change (x 0).1 ≤ (↑(min (root 0).xhi (13 / 8 : ℚ)) : ℝ)
    rw [Rat.cast_min]
    push_cast
    exact le_min h₀.2.1 (le_of_not_ge ht)

def subBox (root : Block) (path : List (Fin 4 × Fin 4)) : Block :=
  path.foldl (fun b step =>
    if step.1 = 0 then xChild b (step.2 == 1) else
      xyChild b step.1 (step.2 == 1 || step.2 == 2) (step.2 == 2 || step.2 == 3)) (checkedRoot root)

/-- Instructions 9 and 10 use the verified pair interval and regional bounds. -/
def acceptLeaf (k : ℕ) (b : Block) : Bool :=
  if k = 9 then Batches.g4_root0_0022020.PairInterval.check b
  else if k = 10 then Regional.check .g4 b
  else packedLeafCheck (fun _ _ => false) .g4 k b

private theorem acceptLeaf_sound (k : ℕ) (b : Block) (h : acceptLeaf k b = true) :
    StrictOnBlock .g4 b := by
  unfold acceptLeaf at h
  split at h
  · exact Batches.g4_root0_0022020.PairInterval.sound b h
  · split at h
    · exact Regional.sound .g4 h
    · exact Task_G6_4.packedLeafCheck_sound Task_G6_2.proof G5.Task_G5_3.proof
        (fun _ _ hk => Bool.false_ne_true hk |>.elim) h

theorem replay_sound (b : Block) (n : ℕ) (words : List ℕ)
    (h : checkPackedWith acceptLeaf b n words = true) : StrictOnBlock .g4 b :=
  Task_G6_4.replayPacked_sound acceptLeaf_sound n [b] { rest := words }
    h b (List.mem_singleton_self b)

theorem comparison {path : List (Fin 4)} {root : Block}
    (decoded : preliminaryPartition.leafBlock initial path = some root)
    (h : StrictOnBlock .g4 (checkedRoot root)) : BatchComparison .g4 initial [path] := by
  intro p hp
  have hp' : p = path := List.mem_singleton.mp hp
  subst p
  exact ⟨root, decoded, full_root_sound h⟩

end FivePointEnergy.Tasks.G6.PairBatches.QuarticBelow
