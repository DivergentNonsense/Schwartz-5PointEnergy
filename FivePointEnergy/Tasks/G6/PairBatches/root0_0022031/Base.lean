module

public import FivePointEnergy.Tasks.G6.TightMomentReplay
import all FivePointEnergy.Tasks.G6.PairBatches.PairReplay
import Mathlib.Tactic.Ring

/-! Shared support-line replay for the sextic and sharp energies on retained root 0022031. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.PairBatches.root0_0022031

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.PairInterval (Interval valueQ tbpQ)
open FivePointEnergy.Tasks.G6.TightPairMoments
open FivePointEnergy.Tasks.G6.TightMomentReplay (Witness)
open FivePointEnergy.Tasks.G6.PairBatches.PairReplay

def potentials : List PotentialId := [.g6, .g10Sharp]

def rootPath : List (Fin 4) := [0, 0, 2, 2, 0, 3, 1]

def shardRoot : Block := (preliminaryPartition.leafBlock initial rootPath).getD initial

theorem leaf_decoded : preliminaryPartition.leafBlock initial rootPath = some shardRoot := rfl

def boxAt := subBox shardRoot

def clampedBase (t : ℚ) (d : Interval) : ℚ := max d.1 (min d.2 t)

private theorem sum_residual (m : Moment) (p : PotentialId) (t s : ℚ) (ds : List Interval) :
    (ds.map (TightPairMoments.residual m p t s)).sum =
      (ds.map fun d => valueQ p (clampedBase t d)).sum -
        s * (ds.map fun d => clampedBase t d ^ exponent m).sum := by
  induction ds with
  | nil => simp
  | cons head tail ih =>
    simp only [List.map_cons, List.sum_cons, ih, TightPairMoments.residual, clampedBase]
    ring

/-- The two potential checks use the same ten clamped bases and moment deficit. -/
def checkAtBoth (w : Witness) (b : Block) : Bool :=
  let contacts := (TightPairBounds.intervals b).map (clampedBase w.2)
  let deficit := lowerMoment w.1 b - (contacts.map fun u => u ^ exponent w.1).sum
  potentials.all fun p =>
    let s := slopeQ w.1 p w.2
    supported w.1 p && decide (0 ≤ w.2 ∧ 0 ≤ s ∧
      tbpQ p < (contacts.map (valueQ p)).sum + s * deficit)

private theorem checkAtBoth_sound {b : Block} {w : Witness}
    (h : checkAtBoth w b = true) : SharedComparison potentials b := by
  intro p hp
  unfold checkAtBoth at h
  have h := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hsup, ht, hs, hgt⟩ := h
  apply TightPairMoments.soundAt w.1 p
  simp only [TightPairMoments.checkAt, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hsup, ht, hs, ?_⟩
  rw [sum_residual]
  simp only [List.map_map, Function.comp_def] at hgt
  convert hgt using 1
  ring

def acceptLeaf (w₉ w₁₁ : Witness) (k : ℕ) (b : Block) : Bool :=
  if k = 9 then checkAtBoth w₉ b
  else if k = 11 then checkAtBoth w₁₁ b
  else if k = 10 then potentials.all fun p => Regional.check p b
  else PairReplay.acceptLeaf potentials k b

private theorem acceptLeaf_sound {w₉ w₁₁ : Witness} {k : ℕ} {b : Block}
    (h : acceptLeaf w₉ w₁₁ k b = true) : SharedComparison potentials b := by
  unfold acceptLeaf at h
  split at h
  · exact checkAtBoth_sound h
  split at h
  · exact checkAtBoth_sound h
  split at h
  · intro p hp
    exact Regional.sound p (List.all_eq_true.mp h p hp)
  · exact PairReplay.acceptLeaf_sound h

theorem replay_sound (w₉ w₁₁ : Witness) (b : Block) (n : ℕ) (words : List ℕ)
    (h : checkPackedWith (acceptLeaf w₉ w₁₁) b n words = true) : SharedComparison potentials b :=
  fun p hp => Task_G6_4.replayPacked_sound (fun _ _ hk => acceptLeaf_sound hk p hp)
    n [b] { rest := words } h b (List.mem_singleton_self b)

end FivePointEnergy.Tasks.G6.PairBatches.root0_0022031
