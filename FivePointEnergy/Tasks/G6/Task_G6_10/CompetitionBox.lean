module

public import FivePointEnergy.Tasks.G6.Task_G6_10.Coverage
public import FivePointEnergy.Tasks.G6.Batch
public import FivePointEnergy.Tasks.G6.Task_G6_3
import FivePointEnergy.Tasks.G6.Task_G6_2.Upsilon
import FivePointEnergy.Tasks.G6.Task_G6_4.Closure

/-! Restrict a competition shard to the coordinate bounds of the actual domain
before starting its packed replay. The resulting comparison still has the
registered preliminary leaf as its root. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Task_G6_10.CompetitionBox

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

def strip (r : Rect) (south : ℤ) : Rect :=
  if 0 ≤ r.xlo then rect 512 0 115 south (south + 115)
  else if r.xhi ≤ 0 then rect 512 (-115) 0 south (south + 115)
  else rect 512 (-16) 99 south (south + 115)

def box (b : Block) : Block :=
  ![rect 512 433 498 0 0, strip (b 1) (-464),
    rect 512 (-498) (-400) 0 98, strip (b 3) 349]

private theorem strip_contains {r : Rect} {z : ℝ × ℝ} (s : ℤ)
    (hr : r.Contains z) (hs : (rect 512 (-16) 16 s (s+115)).Contains z) :
    (strip r s).Contains z := by
  unfold strip
  split_ifs with hp hn
  · have h : (0 : ℝ) ≤ r.xlo := by exact_mod_cast hp
    norm_num [Rect.Contains, rect] at hs ⊢
    exact ⟨h.trans hr.1, by linarith [hs.2.1], hs.2.2⟩
  · have h : (r.xhi : ℝ) ≤ 0 := by exact_mod_cast hn
    norm_num [Rect.Contains, rect] at hs ⊢
    exact ⟨by linarith [hs.1], hr.2.1.trans h, hs.2.2⟩
  · norm_num [Rect.Contains, rect] at hs ⊢
    exact ⟨hs.1, by linarith [hs.2.1], hs.2.2⟩

theorem contains {b : Block} {x : Configuration} (hb : Contains b x)
    (hd : parametersOf x ∈ FivePointEnergy.upsilon) : Contains (box b) x := by
  have hs := Task_G6_2.Upsilon.contains_of_mem_upsilon x hd
  have hy : (0 : ℝ) ≤ 512 * (x 2).2 := hd.2.2.2.2.2.2.2.2.2.2.1
  intro i
  fin_cases i
  · exact hs 0
  · exact strip_contains (-464) (hb 1) (hs 1)
  · have h := hs 2
    norm_num [Rect.Contains, FivePointEnergy.G6.upsilon, box, rect] at h ⊢
    exact ⟨h.1, h.2.1, by linarith, by linarith [h.2.2.2]⟩
  · exact strip_contains 349 (hb 3) (hs 3)

theorem strictOnBlock_of_box {b : Block} (h : StrictOnBlock .g10SharpSharp (box b)) :
    StrictOnBlock .g10SharpSharp b := fun x hb hd => h x (contains hb hd) hd

theorem comparison_of_packed {root : Block} {rows : List (List (Fin 4) × (ℕ × List ℕ))}
    (h : checkBatch (fun data b => checkPacked Task_G6_3.energyLeafImplementation.check
      .g10SharpSharp (box b) data.1 data.2) root rows = true) :
    BatchComparison .g10SharpSharp root (rows.map Prod.fst) :=
  batchComparison_of_check (fun data _ hc => strictOnBlock_of_box
    (Task_G6_4.replaySound Task_G6_3.energyLeafImplementation .g10SharpSharp _ data.1 data.2 hc)) h

end FivePointEnergy.Tasks.G6.Task_G6_10.CompetitionBox
