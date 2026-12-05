module

public import FivePointEnergy.Tasks.G6.Task_G6_4
import FivePointEnergy.Tasks.G6.Task_G6_2
import FivePointEnergy.Tasks.G6.Task_G6_4.Closure

@[expose] public section

namespace FivePointEnergy.Tasks.G6

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

/-- Every listed path decodes in the same fixed mother tree and satisfies the comparison. -/
def BatchComparison (p : PotentialId) (root : Block) (paths : List (List (Fin 4))) : Prop :=
  ∀ path ∈ paths, ∃ b, preliminaryPartition.leafBlock root path = some b ∧ StrictOnBlock p b

theorem BatchComparison.at_path {p root paths} (h : BatchComparison p root paths)
    {path b} (hm : path ∈ paths) (hd : preliminaryPartition.leafBlock root path = some b) :
    StrictOnBlock p b := by
  obtain ⟨child, hc, hs⟩ := h path hm
  rw [hd] at hc
  cases Option.some.inj hc
  exact hs

/-- Decode each root box and check one row of data for it. A failed decode rejects the batch. -/
def checkBatch {α : Type} (check : α → Block → Bool) (root : Block)
    (rows : List (List (Fin 4) × α)) : Bool :=
  rows.all fun (path, data) =>
    match preliminaryPartition.leafBlock root path with
    | some b => check data b
    | none => false

/-- Soundness is proved once for all lists of certificate rows. -/
theorem batchComparison_of_check {α : Type} {p root} {check : α → Block → Bool}
    {rows : List (List (Fin 4) × α)}
    (sound : ∀ data b, check data b = true → StrictOnBlock p b)
    (accepted : checkBatch check root rows = true) :
    BatchComparison p root (rows.map Prod.fst) := by
  intro path hm
  obtain ⟨⟨q, data⟩, hd, heq⟩ := List.mem_map.mp hm
  change q = path at heq
  subst q
  have ha := List.all_eq_true.mp accepted _ hd
  cases he : preliminaryPartition.leafBlock root path with
  | none => simp [he] at ha
  | some b => exact ⟨b, rfl, sound data b (by simpa [he] using ha)⟩

/-- Mixed or energy batches carry the instruction count and packed words for each root. -/
theorem batchComparison_of_packed (leaf : EnergyLeafImplementation) {p root}
    {rows : List (List (Fin 4) × (ℕ × List ℕ))}
    (accepted : checkBatch (fun data b => checkPacked leaf.check p b data.1 data.2)
      root rows = true) :
    BatchComparison p root (rows.map Prod.fst) :=
  batchComparison_of_check (fun data b h => Task_G6_4.replaySound leaf p b data.1 data.2 h) accepted

/-- A fixed opcode is shared by the entire batch. The numerical checker is unused by C2-B. -/
theorem batchComparison_of_c2b {root : Block} {paths : List (List (Fin 4))}
    (accepted : checkBatch (fun (_ : Unit) b =>
      packedLeafCheck (fun _ _ => false) .g4 6 b) root (paths.map fun path => (path, ())) = true) :
    ∀ p, BatchComparison p root paths := by
  intro p
  have sound (data : Unit) (b : Block)
      (h : packedLeafCheck (fun _ _ => false) .g4 6 b = true) : StrictOnBlock p b := by
    obtain ⟨ha, hb⟩ : AlmostAcceptable b ∧ ∃ j : Fin 3,
        maxNormSq (b 0) < minNormSq (b j.succ) := of_decide_eq_true h
    intro x hx hdom
    exact (Task_G6_2.proof.2.1 b x ha (.inr (.inl hb)) hx
      (Task_G6_4.domain_subset_omegaStar p hdom)).elim
  simpa [List.map_map, Function.comp_def] using batchComparison_of_check sound accepted

end FivePointEnergy.Tasks.G6
