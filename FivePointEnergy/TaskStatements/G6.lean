module

public import FivePointEnergy.Geometry.ExtendedRegion
public import FivePointEnergy.Geometry.RegionFacts
public import FivePointEnergy.Geometry.TBP
public import FivePointEnergy.G6.Coordinates
public import FivePointEnergy.G6.PackedReplay
public import FivePointEnergy.G6.Partition
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace FivePointEnergy.TaskStatements.G6

open FivePointEnergy.G6

/-- The production cases of v4 §10.5, including the two-root cubic case. -/
inductive PotentialId where
  | g3 | g4 | g5Flat | g6 | g10Sharp | g10SharpSharp

noncomputable def PotentialId.potential : PotentialId → ℝ → ℝ
  | .g3 => G 3
  | .g4 => Contracts.Auxiliary.g4.potential
  | .g5Flat => Contracts.Auxiliary.g5Flat.potential
  | .g6 => Contracts.Auxiliary.g6.potential
  | .g10Sharp => Contracts.Auxiliary.g10Sharp.potential
  | .g10SharpSharp => Contracts.Auxiliary.g10SharpSharp.potential

noncomputable def PotentialId.domain : PotentialId → Set Parameters
  | .g3 => omegaStar \ omega0
  | .g4 => Contracts.CalculationDomain .g4
  | .g5Flat => Contracts.CalculationDomain .g5Flat
  | .g6 => Contracts.CalculationDomain .g6
  | .g10Sharp => Contracts.CalculationDomain .g10Sharp
  | .g10SharpSharp => Contracts.CalculationDomain .g10SharpSharp

def PotentialId.coeff (p : PotentialId) (k : ℕ) : ℕ :=
  match p with
  | .g3 => if k = 3 then 1 else 0
  | .g4 => if k = 4 then 1 else 0
  | .g5Flat => if k = 1 then 25 else if k = 5 then 1 else 0
  | .g6 => if k = 6 then 1 else 0
  | .g10Sharp => if k = 2 then 68 else if k = 5 then 13 else if k = 10 then 1 else 0
  | .g10SharpSharp => if k = 2 then 102 else if k = 5 then 28 else if k = 10 then 1 else 0

/-- The negative coefficient in the flat quintic is carried by the signed linear term. -/
theorem PotentialId.mixedPotential_eq (p : PotentialId) :
    Contracts.mixedPotential 10 p.coeff = p.potential := by
  funext u
  cases p <;> norm_num [Contracts.mixedPotential, PotentialId.coeff, PotentialId.potential,
    Contracts.Auxiliary.potential, Finset.sum_filter, Finset.sum_range_succ] <;> ring

/-- The seven runs in v4 §10.5 use these six TBP calibration values. -/
theorem PotentialId.tbpEnergy_eq (p : PotentialId) :
    energy p.potential tbp =
      match p with
      | .g3 => 51
      | .g4 => 99
      | .g5Flat => -180
      | .g6 => 387
      | .g10Sharp => 10518
      | .g10SharpSharp => 14361 := by
  cases p <;> norm_num [energy_tbp, PotentialId.potential, Contracts.Auxiliary.potential, G]

/-- v4 §§8.2, 10.1 and 10.3: closed, axis-aligned components after predivision. -/
def AlmostAcceptable (b : Block) : Prop :=
  (b 0).ylo = 0 ∧ (b 0).yhi = 0 ∧ 0 ≤ (b 0).xlo ∧
  (b 0).xlo ≤ (b 0).xhi ∧ (b 0).xhi - (b 0).xlo ≤ 1 ∧
  ∀ j : Fin 3,
    let r := b j.succ
    (-2 : ℚ) ≤ r.xlo ∧ r.xlo ≤ r.xhi ∧ r.xhi ≤ 2 ∧
    -2 ≤ r.ylo ∧ r.ylo ≤ r.yhi ∧ r.yhi ≤ 2 ∧
    r.xhi - r.xlo = r.yhi - r.ylo ∧ r.xhi - r.xlo ≤ 1 ∧
    0 ≤ r.xlo * r.xhi ∧ 0 ≤ r.ylo * r.yhi

def minNormSq (r : Rect) : ℚ :=
  min (r.xlo ^ 2) (r.xhi ^ 2) + min (r.ylo ^ 2) (r.yhi ^ 2)

def maxNormSq (r : Rect) : ℚ :=
  max (r.xlo ^ 2) (r.xhi ^ 2) + max (r.ylo ^ 2) (r.yhi ^ 2)

/-- G6-1. Split coverage is already given by Partition.covers and Coverage. -/
def PredivisionAndNormBounds : Prop :=
  (∀ x, parametersOf x ∈ omega → Contains initial x) ∧
  (∀ x, parametersOf x ∈ omegaStar → Contains initial x ∨ Contains extendedInitial x) ∧
  (∀ root, (root = initial ∨ root = extendedInitial) →
    ∀ path child, preliminaryPartition.leafBlock root path = some child →
      AlmostAcceptable child) ∧
  ∀ b, AlmostAcceptable b → ∀ x, Contains b x → ∀ j : Fin 4,
    (minNormSq (b j) : ℝ) ≤ ‖parametersOf x j‖ ^ 2 ∧
      ‖parametersOf x j‖ ^ 2 ≤ (maxNormSq (b j) : ℝ)

def boxWithin (b r : Block) : Prop := ∀ i, subrect (b i) (r i) = true

/-- The rational box in v4 §10.2, equations (156)–(157). -/
def omega00 : Block :=
  ![rect (2^30) 1073733632 1073750016 0 0,
    rect (2^30) (-8192) 8192 (-619933323) (-619916940),
    rect (2^30) (-1073750016) (-1073733632) (-8192) 8192,
    rect (2^30) (-8192) 8192 619916940 619933323]

def parityFails (b : Block) : Prop := by
  exact
    let inside := Finset.univ.filter (fun i : Fin 4 => maxNormSq (b i) < 1/4)
    let outside := Finset.univ.filter (fun i : Fin 4 => 1/4 < minNormSq (b i))
    inside.card % 2 = 1 ∧ inside.card + outside.card = 4

def outsideOmega (b : Block) : Prop :=
  parityFails b ∨
  (∃ j : Fin 3, maxNormSq (b 0) < minNormSq (b j.succ)) ∨
  (∃ j : Fin 3, 9/4 ≤ minNormSq (b j.succ)) ∨
  (b 2).yhi < 0 ∨ (b 3).yhi < (b 2).ylo ∨
  (b 2).yhi < (b 1).ylo ∨ (b 3).yhi < (b 1).ylo

def outsideSpecialBox (b : Block) : Prop :=
  ∃ j, let r := b j
       let s := FivePointEnergy.G6.upsilon j
       r.xhi < s.xlo ∨ s.xhi < r.xlo ∨ r.yhi < s.ylo ∨ s.yhi < r.ylo

instance (b : Block) : Decidable (AlmostAcceptable b) := by
  unfold AlmostAcceptable
  infer_instance

instance (b r : Block) : Decidable (boxWithin b r) := by
  unfold boxWithin
  infer_instance

instance (b : Block) : Decidable (parityFails b) := by
  unfold parityFails
  infer_instance

instance (b : Block) : Decidable (outsideSpecialBox b) := by
  unfold outsideSpecialBox
  infer_instance

/-- G6-2. C1, C2, C3-sharp, and C3-sharp-sharp with the closed-boundary rules. -/
def RegionLeafRules : Prop :=
  (∀ b x, boxWithin b omega00 → Contains b x → parametersOf x ∈ omega0) ∧
  (∀ b x, AlmostAcceptable b → outsideOmega b → Contains b x →
    parametersOf x ∉ omegaStar) ∧
  (∀ b x, inUpsilon b = true → Contains b x → parametersOf x ∈ omega →
    parametersOf x ∈ FivePointEnergy.upsilon) ∧
  (∀ b x, outsideSpecialBox b → Contains b x → parametersOf x ∉ FivePointEnergy.upsilon)

/-- Exact target of the integer interval calculation in v4 §10.2, equation (158). -/
def EnergyLeafMargin (p : PotentialId) (b : Block) : Prop :=
  let B := contractBlock b
  B.admissible ∧
    energy p.potential tbp + (cushion : ℝ) ≤
      B.minVertexEnergy p.potential - B.energyError 10 p.coeff

/-- G6-3. Connect each accepted arithmetic leaf of the production checker to (158). -/
def EnergyLeafArithmetic (accept : PotentialId → Block → Bool) : Prop :=
  ∀ p b, accept p b = true → EnergyLeafMargin p b

/-- This rational guard is the coordinate form of `Contracts.Block.admissible`. -/
def energyBoxCheck (b : Block) : Bool := decide (
  (∀ i : Fin 4, (b i).xlo ≤ (b i).xhi ∧ (b i).ylo ≤ (b i).yhi) ∧
  0 ≤ (b 0).xlo ∧ (b 0).ylo = 0 ∧ (b 0).yhi = 0 ∧
  ∀ j : Fin 3,
    let r := b j.succ
    r.xhi - r.xlo = r.yhi - r.ylo ∧
    (-3 : ℚ) / 2 ≤ r.xlo ∧ r.xhi ≤ 3 / 2 ∧ 0 ≤ r.xlo * r.xhi ∧
    (-3 : ℚ) / 2 ≤ r.ylo ∧ r.yhi ≤ 3 / 2 ∧ 0 ≤ r.ylo * r.yhi)

def positiveTerms (p : PotentialId) : List (ℕ × ℕ) :=
  (List.range' 2 9).filterMap fun k =>
    if p.coeff k = 0 then none else some (k, p.coeff k)

def referencePairEnergy (p : PotentialId) (terms : List (ℕ × ℕ)) (t : ℚ) : ℚ :=
  ((terms.map fun (k, c) => (c : ℚ) * t^k).sum) - (p.coeff 1 : ℚ) * t

def referenceLocalError (p : PotentialId) (terms : List (ℕ × ℕ))
    (di dj : ℚ × ℚ) (northLast : Bool) (high : ℚ) : ℚ :=
  let u := if northLast then high else high + 2 * (di.2 + dj.2 + di.2 * dj.2)
  (terms.map fun (k, c) => (c : ℚ) *
    (((k * (k - 1) / 2 : ℕ) : ℚ) * u^(k-2) * di.1 +
      ((2 * k : ℕ) : ℚ) * u^(k-1) * di.2)).sum + 2 * (p.coeff 1 : ℚ) * di.2

def referenceTarget : PotentialId → ℚ
  | .g3 => 51
  | .g4 => 99
  | .g5Flat => -180
  | .g6 => 387
  | .g10Sharp => 10518
  | .g10SharpSharp => 14361

/-- Rounded pair tables and the exact total error for the rational reference. -/
def referenceLeafData (p : PotentialId) (b : Block) :
    List (Fin 5 × Fin 5 × Array (Array ℤ)) × ℚ :=
  let ts := positiveTerms p
  let data := pairs.map fun (i, j) =>
    let matrix := (points b i).map fun v => (points b j).map (pairBase v)
    let high := matrix.flatten.foldl max 0
    let di := measures b i
    let dj := measures b j
    let err := referenceLocalError p ts di dj (j == 4) high +
      if j = 4 then 0 else referenceLocalError p ts dj di false high
    let table := (matrix.map fun row =>
      (row.map (roundDown ∘ referencePairEnergy p ts)).toArray).toArray
    ((i, j, table), err)
  (data.map Prod.fst, (data.map Prod.snd).sum)

/-- The rational reference at a specified threshold above the TBP energy. -/
def referenceLeafCheckWithCushion (p : PotentialId) (b : Block) (safety : ℚ) : Bool :=
  energyBoxCheck b &&
  let (tables, error) := referenceLeafData p b
  let threshold := roundUp (referenceTarget p + safety + error)
  vertexChoices.all fun choice => decide (threshold ≤ vertexLower tables choice)

/-- Executable rational reference with outward rounding to the existing 64-bit grid.
    `EnergyLeafArithmetic` is the separate real-valued specification. -/
def referenceLeafCheck (p : PotentialId) (b : Block) : Bool :=
  referenceLeafCheckWithCushion p b cushion

theorem referenceLeafCheck_of_cushion_le {p : PotentialId} {b : Block} {safety : ℚ}
    (hle : cushion ≤ safety) (h : referenceLeafCheckWithCushion p b safety = true) :
    referenceLeafCheck p b = true := by
  have hmono : Monotone roundUp := by
    intro x y hxy
    unfold roundUp roundDown
    apply neg_le_neg
    exact Int.floor_le_floor (mul_le_mul_of_nonneg_right (neg_le_neg hxy) (by positivity))
  rw [referenceLeafCheck]
  unfold referenceLeafCheckWithCushion at h ⊢
  generalize referenceLeafData p b = data at h ⊢
  rcases data with ⟨tables, error⟩
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, List.all_eq_true.mpr ?_⟩
  intro choice hchoice
  apply decide_eq_true
  have hs : referenceTarget p + cushion + error ≤ referenceTarget p + safety + error :=
    add_le_add_left (add_le_add_right hle _) _
  exact (hmono hs).trans
    (of_decide_eq_true (List.all_eq_true.mp h.2 choice hchoice))

/-- A valid energy leaf in the southwest child of each of the first two sample splits. -/
def representativeEnergyBlock : Block := xyChild (xyChild root4 3 false false) 2 false false

/-- Exact dyadic fixture for the v4 §10.5 extension run on `Ω* \ Ω`. -/
def sampleG3EnergyBox : Block :=
  ![rect 64 152 153 0 0, rect 64 11 12 (-43) (-42),
    rect 64 (-59) (-58) 10 11, rect 64 18 19 43 44]

/-- Exact dyadic fixture in `Ω \ Ω₀` for the signed quintic and sextic in §10.5. -/
def sampleG5FlatG6EnergyBox : Block :=
  ![rect 64 81 82 0 0, rect 64 10 11 (-46) (-45),
    rect 64 (-46) (-45) 10 11, rect 64 10 11 50 51]

/-- Exact dyadic fixture in `Υ` for the final comparison in v4 §10.5. -/
def sampleG10SharpSharpEnergyBox : Block :=
  ![rect 512 492 493 0 0, rect 512 8 9 (-455) (-454),
    rect 512 (-439) (-438) 10 11, rect 512 8 9 455 456]

/-- A singleton near the TBP with energy below the strict cushion. -/
def nearTbpEnergyBlock : Block :=
  ![rect (2^30) (2^30) (2^30) 0 0,
    rect (2^30) 0 0 (-619925131) (-619925131),
    rect (2^30) (-(2^30)) (-(2^30)) 0 0,
    rect (2^30) 0 0 619925131 619925131]

/-- Extract the actual energy blocks from the sample tree in certificate order. -/
def energyLeafBlocks (b : Block) : Certificate → List Block
  | .energy => [b]
  | .special => []
  | .bisect l r => energyLeafBlocks (xChild b false) l ++ energyLeafBlocks (xChild b true) r
  | .quarter i sw se ne nw =>
    energyLeafBlocks (xyChild b i false false) sw ++
    energyLeafBlocks (xyChild b i true false) se ++
    energyLeafBlocks (xyChild b i true true) ne ++
    energyLeafBlocks (xyChild b i false true) nw

/-- One closed energy leaf for each potential outside the two original sample trees. -/
def SupplementaryEnergyLeavesAccepted (accept : PotentialId → Block → Bool) : Prop :=
  accept .g3 sampleG3EnergyBox = true ∧
  accept .g5Flat sampleG5FlatG6EnergyBox = true ∧
  accept .g6 sampleG5FlatG6EnergyBox = true ∧
  accept .g10SharpSharp sampleG10SharpSharpEnergyBox = true

/-- Every energy leaf in the two unchanged trees and all four supplementary leaves. -/
def SampleEnergyLeavesAccepted (accept : PotentialId → Block → Bool) : Prop :=
  (energyLeafBlocks root4 tree4).all (accept .g4) = true ∧
  (energyLeafBlocks root10 tree10).all (accept .g10Sharp) = true ∧
  SupplementaryEnergyLeavesAccepted accept

/-- G6-3 deliverable. The closed energy tests consume the submitted checker itself. -/
structure EnergyLeafImplementation where
  check : PotentialId → Block → Bool
  sound : EnergyLeafArithmetic check
  acceptsSampleLeaves : SampleEnergyLeavesAccepted check
  rejectsSubcushion : check .g4 nearTbpEnergyBlock = false
  rejectsNonadmissible : check .g4 initial = false

def StrictOnBlock (p : PotentialId) (b : Block) : Prop :=
  ∀ x, Contains b x → parametersOf x ∈ p.domain →
    energy p.potential tbp < Contracts.avatarEnergy p.potential (parametersOf x)

/-- The real-valued step of G6-3, conditional on the geometric Energy Theorem. -/
theorem strictOnBlock_of_margin (hG5 : Contracts.EnergyBlockLowerBound)
    {p : PotentialId} {b : Block}
    (hm : EnergyLeafMargin p b) : StrictOnBlock p b := by
  intro x hx _
  have hbound := hG5 (contractBlock b) 10 p.coeff (parametersOf x) hm.1
    ((contract_contains_iff b x).2 hx)
  rw [p.mixedPotential_eq] at hbound
  exact (lt_add_of_pos_right _ (Rat.cast_pos.mpr (by norm_num [cushion] : 0 < cushion))).trans_le
    (hm.2.trans hbound)

/-- G6-4. The packed input carries the instruction count and low-nibble-first words. -/
def PackedReplaySound (checkPacked : PotentialId → Block → ℕ → List ℕ → Bool) : Prop :=
  ∀ p b n words, checkPacked p b n words = true → StrictOnBlock p b

/-- Bind the verified arithmetic and region checks to the packed instruction set. -/
def packedLeafCheck (accept : PotentialId → Block → Bool) (p : PotentialId)
    (opcode : ℕ) (b : Block) : Bool :=
  match opcode with
  | 4 => decide (boxWithin b omega00)
  | 5 => decide (AlmostAcceptable b ∧ parityFails b)
  | 6 => decide (AlmostAcceptable b ∧ ∃ j : Fin 3,
      maxNormSq (b 0) < minNormSq (b j.succ))
  | 7 => decide (AlmostAcceptable b ∧ ∃ j : Fin 3, 9/4 ≤ minNormSq (b j.succ))
  | 8 => decide (AlmostAcceptable b ∧ ((b 2).yhi < 0 ∨ (b 3).yhi < (b 2).ylo ∨
      (b 2).yhi < (b 1).ylo ∨ (b 3).yhi < (b 1).ylo))
  | 9 => match p with
    | .g10Sharp => inUpsilon b
    | _ => false
  | 10 => match p with
    | .g10SharpSharp => decide (outsideSpecialBox b)
    | _ => false
  | 11 => accept p b
  | _ => false

/-- The fixed packed replay callable by the certificate producers. -/
def checkPacked (accept : PotentialId → Block → Bool) (p : PotentialId)
    (b : Block) (n : ℕ) (words : List ℕ) : Bool :=
  checkPackedWith (packedLeafCheck accept p) b n words

/-- Closed packed checks for one registered shard. A costly interior may be split
into smaller replay theorems, joined at the original shard root. -/
inductive PackedShardReplay (p : PotentialId) : Block → Prop where
  | packed {b : Block} {accept : PotentialId → Block → Bool} {n : ℕ} {words : List ℕ}
      (sound : EnergyLeafArithmetic accept) (checked : checkPacked accept p b n words = true) :
      PackedShardReplay p b
  | bisect {b : Block}
      (left : PackedShardReplay p (xChild b false))
      (right : PackedShardReplay p (xChild b true)) : PackedShardReplay p b
  | quarter {b : Block} (i : Fin 3)
      (sw : PackedShardReplay p (xyChild b i.succ false false))
      (se : PackedShardReplay p (xyChild b i.succ true false))
      (ne : PackedShardReplay p (xyChild b i.succ true true))
      (nw : PackedShardReplay p (xyChild b i.succ false true)) : PackedShardReplay p b

theorem packed_samples_of_accepted_leaves (accept : PotentialId → Block → Bool)
    (h : SampleEnergyLeavesAccepted accept) :
    checkPacked accept .g4 root4 9 packedSampleG4 = true ∧
    checkPacked accept .g10Sharp root10 13 packedSampleG10Sharp = true := by
  constructor
  · exact h.1
  · have hsw : inUpsilon (xyChild root10 2 false false) = true := by decide +kernel
    have hse : inUpsilon (xyChild root10 2 true false) = true := by decide +kernel
    change (inUpsilon (xyChild root10 2 false false) &&
      (inUpsilon (xyChild root10 2 true false) &&
        (energyLeafBlocks root10 tree10).all (accept .g10Sharp))) = true
    rw [hsw, hse, h.2.1]
    rfl

/-- G6-4 deliverable, using the submitted G6-3 implementation and the fixed packed replay. -/
structure PackedReplayImplementation (leaf : EnergyLeafImplementation) : Prop where
  sound : RegionLeafRules → Contracts.EnergyBlockLowerBound →
    PackedReplaySound (checkPacked leaf.check)
  acceptsG4 : checkPacked leaf.check .g4 root4 9 packedSampleG4 = true
  acceptsG10Sharp : checkPacked leaf.check .g10Sharp root10 13 packedSampleG10Sharp = true
  rejectsWrongPotential : checkPacked leaf.check .g4
    (xyChild root10 2 false false) 1 [9] = false
  rejectsMissingSubtree : checkPacked leaf.check .g4 root4 1 [3] = false
  rejectsUnknown : checkPacked leaf.check .g4 root4 1 [12] = false
  rejectsTrailingInstructions : checkPacked leaf.check .g10Sharp
    (xyChild root10 2 false false) 2 [0x99] = false
  rejectsTrailingWord : checkPacked leaf.check .g10Sharp
    (xyChild root10 2 false false) 1 [9, 0] = false
  rejectsNonzeroPadding : checkPacked leaf.check .g10Sharp
    (xyChild root10 2 false false) 1 [0x99] = false

/-- In the packed format a special leaf uses one actual child of the sharp sample. -/
theorem packed_special_sample (accept : PotentialId → Block → Bool) :
    checkPacked accept .g10Sharp (xyChild root10 2 false false) 1 [9] = true := by
  have h : inUpsilon (xyChild root10 2 false false) = true := by decide +kernel
  change (inUpsilon (xyChild root10 2 false false) && true) = true
  rw [h]
  rfl

/-- Reject malformed packed streams and special opcodes paired with a different potential. -/
theorem packed_rejections (accept : PotentialId → Block → Bool) :
    checkPacked accept .g4 (xyChild root10 2 false false) 1 [9] = false ∧
    checkPacked accept .g4 root4 1 [3] = false ∧
    checkPacked accept .g4 root4 1 [12] = false ∧
    checkPacked accept .g10Sharp (xyChild root10 2 false false) 2 [0x99] = false ∧
    checkPacked accept .g10Sharp (xyChild root10 2 false false) 1 [9, 0] = false ∧
    checkPacked accept .g10Sharp (xyChild root10 2 false false) 1 [0x99] = false := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩ <;>
    change (inUpsilon (xyChild root10 2 false false) && false) = false <;> simp

theorem PackedReplayImplementation.of_sound (leaf : EnergyLeafImplementation)
    (sound : RegionLeafRules → Contracts.EnergyBlockLowerBound →
      PackedReplaySound (checkPacked leaf.check)) : PackedReplayImplementation leaf := by
  have hp := packed_samples_of_accepted_leaves leaf.check leaf.acceptsSampleLeaves
  have hr := packed_rejections leaf.check
  exact ⟨sound, hp.1, hp.2, hr.1, hr.2.1, hr.2.2.1,
    hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2⟩

/-- G6-6 through G6-10 and G6-N, one real strict comparison per potential. -/
def FullDomainComparison (p : PotentialId) : Prop :=
  ∀ x ∈ p.domain, energy p.potential tbp < Contracts.avatarEnergy p.potential x

/-- G6-5. The five input comparisons give exactly the public calculation theorem. -/
theorem calculation_of_comparisons
    (h4 : FullDomainComparison .g4) (h5 : FullDomainComparison .g5Flat)
    (h6 : FullDomainComparison .g6) (h10 : FullDomainComparison .g10Sharp)
    (h10' : FullDomainComparison .g10SharpSharp) : Contracts.Calculation := by
  intro p x hx
  cases p with
  | g4 => exact h4 x hx
  | g5Flat => exact h5 x hx
  | g5 => exact hx.elim
  | g6 => exact h6 x hx
  | g10Sharp => exact h10 x hx
  | g10SharpSharp => exact h10' x hx

end FivePointEnergy.TaskStatements.G6
