module

public import FivePointEnergy.TaskStatements.G6
import Mathlib.Tactic.NormNum

/-! # G6-4: packed preorder replay and shard assembly (Schwartz v4, §§10.2–10.4)

Delivery for `FivePointEnergy.Tasks.G6.Task_G6_4.proof`, target path
`FivePointEnergy/Tasks/G6/Task_G6_4.lean`.

The registered conditional type quantifies over every G6-3 implementation `leaf`.
`PackedReplayImplementation.of_sound` already supplies the sample acceptances and rejections,
so the remaining field is `sound`: under the region rules and the Energy Theorem, every root
box accepted by `checkPacked leaf.check` satisfies `StrictOnBlock`.

* Leaf opcodes. C1 (`4`) places the box in `Ω₀`, which every target domain avoids. Tests A–D
  of C2 (`5`–`8`) place it outside `Ω*`, which contains every target domain. C3♯ (`9`, only
  for `G₁₀♯`) and C3♯♯ (`10`, only for `G₁₀♯♯`) use the competing region `Υ`. Energy
  leaves (`11`) use `strictOnBlock_of_margin`.
* Preorder replay. Induction on the remaining instruction count shows that every pending box
  of an accepted replay satisfies `StrictOnBlock`. Splits are closed by `bisect_covers` and
  `quarter_covers`, so points on a shared face enter through either child.
* Shard assembly. `strictOnBlock_of_shardReplay` turns a `PackedShardReplay` into the
  comparison on its root box, joining shallow splits above separately replayed subtrees.
-/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Task_G6_4

open FivePointEnergy.G6
open FivePointEnergy.TaskStatements.G6

/-! ### Target domains -/

theorem omega_subset_omegaStar : omega ⊆ omegaStar := by
  rintro q ⟨he, hn, h12, h23, h2, h0, h0', hy⟩
  exact ⟨he, hn, h12, h23, h2, h0, h0'.trans (by norm_num), hy⟩

/-- Every target domain lies in `Ω*`. -/
theorem domain_subset_omegaStar (p : PotentialId) : p.domain ⊆ omegaStar := by
  intro q hq
  cases p with
  | g3 => exact hq.1
  | g4 | g5Flat | g6 | g10Sharp => exact omega_subset_omegaStar hq.1
  | g10SharpSharp => exact omega_subset_omegaStar (upsilon_subset_omega hq)

/-- Every target domain avoids the local cube `Ω₀`. -/
theorem notMem_omega0_of_mem_domain {p : PotentialId} {q : Parameters} (hq : q ∈ p.domain) :
    q ∉ omega0 := by
  cases p with
  | g3 | g4 | g5Flat | g6 => exact hq.2
  | g10Sharp => exact fun h => hq.2 (.inl h)
  | g10SharpSharp => exact Set.disjoint_left.mp upsilon_disjoint_omega0 hq

/-! ### Closed splits -/

theorem strictOnBlock_of_bisect {p : PotentialId} {b : Block}
    (hl : StrictOnBlock p (xChild b false)) (hr : StrictOnBlock p (xChild b true)) :
    StrictOnBlock p b := by
  intro x hx hdom
  rcases bisect_covers hx with h | h
  · exact hl x h hdom
  · exact hr x h hdom

theorem strictOnBlock_of_quarter {p : PotentialId} {b : Block} (i : Fin 4)
    (hsw : StrictOnBlock p (xyChild b i false false))
    (hse : StrictOnBlock p (xyChild b i true false))
    (hne : StrictOnBlock p (xyChild b i true true))
    (hnw : StrictOnBlock p (xyChild b i false true)) : StrictOnBlock p b := by
  intro x hx hdom
  rcases quarter_covers i hx with h | h | h | h
  · exact hsw x h hdom
  · exact hse x h hdom
  · exact hne x h hdom
  · exact hnw x h hdom

/-! ### Leaf instructions -/

/-- Each accepted leaf instruction gives the strict comparison on its box. -/
theorem packedLeafCheck_sound (hR : RegionLeafRules) (hG5 : Contracts.EnergyBlockLowerBound)
    {accept : PotentialId → Block → Bool} (hacc : EnergyLeafArithmetic accept)
    {p : PotentialId} {k : ℕ} {b : Block} (h : packedLeafCheck accept p k b = true) :
    StrictOnBlock p b := by
  obtain ⟨hC1, hC2, hC3, hC3'⟩ := hR
  unfold packedLeafCheck at h
  split at h
  · -- C1: the box lies in `Ω₀`.
    intro x hx hdom
    exact (notMem_omega0_of_mem_domain hdom (hC1 b x (of_decide_eq_true h) hx)).elim
  · -- C2, test A.
    obtain ⟨ha, hA⟩ := of_decide_eq_true h
    intro x hx hdom
    exact (hC2 b x ha (.inl hA) hx (domain_subset_omegaStar p hdom)).elim
  · -- C2, test B.
    obtain ⟨ha, hB⟩ := of_decide_eq_true h
    intro x hx hdom
    exact (hC2 b x ha (.inr (.inl hB)) hx (domain_subset_omegaStar p hdom)).elim
  · -- C2, test C.
    obtain ⟨ha, hC⟩ := of_decide_eq_true h
    intro x hx hdom
    exact (hC2 b x ha (.inr (.inr (.inl hC))) hx (domain_subset_omegaStar p hdom)).elim
  · -- C2, test D.
    obtain ⟨ha, hD⟩ := of_decide_eq_true h
    intro x hx hdom
    exact (hC2 b x ha (.inr (.inr (.inr hD))) hx (domain_subset_omegaStar p hdom)).elim
  · -- C3♯, only for `G₁₀♯`: on `Ω` the box lies in `Υ`, which this domain excludes.
    cases p
    case g10Sharp =>
      intro x hx hdom
      exact (hdom.2 (.inr (hC3 b x h hx hdom.1))).elim
    all_goals exact absurd h Bool.false_ne_true
  · -- C3♯♯, only for `G₁₀♯♯`: the box misses `Υ`, which is this domain.
    cases p
    case g10SharpSharp =>
      intro x hx hdom
      exact (hC3' b x (of_decide_eq_true h) hx hdom).elim
    all_goals exact absurd h Bool.false_ne_true
  · -- Energy leaf, through (158) and the Energy Theorem.
    exact strictOnBlock_of_margin hG5 (hacc p b h)
  · exact absurd h Bool.false_ne_true

/-! ### Preorder replay -/

private theorem quarter_step {p : PotentialId} {c : Block} {rest : List Block} (i : Fin 4)
    (hall : ∀ b ∈ pushQuarter c i rest, StrictOnBlock p b) :
    ∀ b ∈ c :: rest, StrictOnBlock p b := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact strictOnBlock_of_quarter i (hall _ (by simp [pushQuarter]))
      (hall _ (by simp [pushQuarter])) (hall _ (by simp [pushQuarter]))
      (hall _ (by simp [pushQuarter]))
  · exact hall b (by simp [pushQuarter, hb])

/-- Every pending box of an accepted replay satisfies the strict comparison. -/
theorem replayPacked_sound {p : PotentialId} {acceptLeaf : ℕ → Block → Bool}
    (hleaf : ∀ k b, acceptLeaf k b = true → StrictOnBlock p b) (n : ℕ) :
    ∀ (pending : List Block) (cursor : PackedCursor),
      replayPacked acceptLeaf pending cursor n = true → ∀ b ∈ pending, StrictOnBlock p b := by
  induction n with
  | zero =>
    intro pending cursor h
    cases pending with
    | nil => simp
    | cons c rest => simp [replayPacked] at h
  | succ n ih =>
    intro pending cursor h
    cases pending with
    | nil => simp
    | cons c rest =>
      cases hnext : cursor.next with
      | none => simp [replayPacked, hnext] at h
      | some step =>
        obtain ⟨opcode, next⟩ := step
        simp only [replayPacked, hnext] at h
        split at h
        · -- Bisect the segment.
          have hall := ih _ _ h
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact strictOnBlock_of_bisect (hall _ (by simp)) (hall _ (by simp))
          · exact hall b (by simp [hb])
        · exact quarter_step 1 (ih _ _ h)
        · exact quarter_step 2 (ih _ _ h)
        · exact quarter_step 3 (ih _ _ h)
        · -- A leaf instruction closes the box on top of the stack.
          simp only [Bool.and_eq_true] at h
          obtain ⟨⟨-, hk⟩, hrest⟩ := h
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact hleaf _ _ hk
          · exact ih _ _ hrest b hb

/-- The fixed packed replay is sound for every arithmetic leaf check that meets (158). -/
theorem checkPacked_sound (hR : RegionLeafRules) (hG5 : Contracts.EnergyBlockLowerBound)
    {accept : PotentialId → Block → Bool} (hacc : EnergyLeafArithmetic accept) :
    PackedReplaySound (checkPacked accept) := by
  intro p b n words h
  unfold checkPacked checkPackedWith at h
  exact replayPacked_sound (fun _ _ hk => packedLeafCheck_sound hR hG5 hacc hk) n _ _ h b
    (List.mem_singleton_self b)

/-! ### Shard assembly -/

/-- A shard replay gives the strict comparison on its root box. Shallow splits above
separately replayed subtrees are closed by the same coverings. -/
theorem strictOnBlock_of_shardReplay (hR : RegionLeafRules)
    (hG5 : Contracts.EnergyBlockLowerBound) {p : PotentialId} {b : Block}
    (h : PackedShardReplay p b) : StrictOnBlock p b := by
  induction h with
  | packed sound checked => exact checkPacked_sound hR hG5 sound _ _ _ _ checked
  | bisect _ _ ihl ihr => exact strictOnBlock_of_bisect ihl ihr
  | quarter i _ _ _ _ ihsw ihse ihne ihnw =>
    exact strictOnBlock_of_quarter i.succ ihsw ihse ihne ihnw

/-! ### Assembly -/

/-- G6-4: the packed preorder replay is sound for every G6-3 energy-leaf implementation. -/
theorem proof : ∀ leaf : EnergyLeafImplementation, PackedReplayImplementation leaf :=
  fun leaf => PackedReplayImplementation.of_sound leaf fun hR hG5 =>
    checkPacked_sound hR hG5 leaf.sound

end FivePointEnergy.Tasks.G6.Task_G6_4
