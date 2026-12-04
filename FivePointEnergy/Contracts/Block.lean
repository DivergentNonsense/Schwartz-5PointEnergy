module

public import FivePointEnergy.Geometry.Regions
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

noncomputable section

open scoped InnerProductSpace BigOperators

namespace FivePointEnergy
namespace Contracts

/-- One segment on the positive x-axis and three closed axis-aligned squares. -/
structure Block where
  lower : Parameters
  upper : Parameters

def Block.contains (B : Block) (p : Parameters) : Prop :=
  ∀ i d, B.lower i d ≤ p i d ∧ p i d ≤ B.upper i d

def Block.admissible (B : Block) : Prop :=
  (∀ i d, B.lower i d ≤ B.upper i d) ∧
  0 ≤ B.lower 0 0 ∧ B.lower 0 1 = 0 ∧ B.upper 0 1 = 0 ∧
  (∀ j : Fin 3, B.upper j.succ 0 - B.lower j.succ 0 =
    B.upper j.succ 1 - B.lower j.succ 1) ∧
  ∀ (j : Fin 3) d, -(3 : ℝ) / 2 ≤ B.lower j.succ d ∧
    B.upper j.succ d ≤ (3 : ℝ) / 2 ∧ 0 ≤ B.lower j.succ d * B.upper j.succ d

abbrev Corner := Fin 2 → Bool

def Block.corner (B : Block) (i : Fin 4) (a : Corner) : Plane :=
  WithLp.toLp 2 fun d => if a d then B.upper i d else B.lower i d

def Block.vertex (B : Block) (a : Fin 4 → Corner) : Parameters :=
  fun i => B.corner i (a i)

def Block.sphereCorner (B : Block) (i : Fin 5) (a : Corner) : UnitSphere :=
  Fin.lastCases northPole (fun j => inverseStereo (B.corner j a)) i

def maxOver {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty f

def Block.diameterSq (B : Block) (i : Fin 5) : ℝ :=
  maxOver fun a : Corner × Corner =>
    chordSq (B.sphereCorner i a.1) (B.sphereCorner i a.2)

/-- Error term written in terms of the squared chord length. -/
def chiSq (D dSq : ℝ) : ℝ := dSq / (4 * D) + dSq ^ 2 / (4 * D ^ 3)

def Block.delta (B : Block) (i : Fin 5) : ℝ :=
  if i = Fin.last 4 then 0
  else if i = 0 then chiSq 2 (B.diameterSq i)
  else
    let d : Bool → Bool → Bool → ℝ := fun axis side endp =>
      chordSq
        (B.sphereCorner i ![if axis then side else endp, if axis then endp else side])
        (B.sphereCorner i ![if axis then side else !endp, if axis then !endp else side])
    max (chiSq 1 (d false false false)) (chiSq 1 (d false true false)) +
      max (chiSq 1 (d true false false)) (chiSq 1 (d true true false))

def Block.dotBound (B : Block) (i j : Fin 5) : ℝ :=
  maxOver (fun a : Corner × Corner =>
    ⟪(B.sphereCorner i a.1 : E3), (B.sphereCorner j a.2 : E3)⟫_ℝ) +
    if i = Fin.last 4 ∨ j = Fin.last 4 then 0
    else B.delta i + B.delta j + B.delta i * B.delta j

def Block.directedError (B : Block) (k : ℕ) (i j : Fin 5) : ℝ :=
  if i = Fin.last 4 ∨ i = j then 0
  else if k = 1 then 2 * B.delta i
  else
    let T := 2 + 2 * B.dotBound i j
    (k : ℝ) * (k - 1 : ℕ) / 2 * T ^ (k - 2) * B.diameterSq i +
      2 * k * T ^ (k - 1) * B.delta i

def mixedPotential (m : ℕ) (c : ℕ → ℕ) (u : ℝ) : ℝ :=
  -(c 1 : ℝ) * G 1 u +
    ∑ k ∈ (Finset.range (m + 1)).filter (fun k => 2 ≤ k), (c k : ℝ) * G k u

def Block.energyError (B : Block) (m : ℕ) (c : ℕ → ℕ) : ℝ :=
  let total (k : ℕ) := ∑ i : Fin 5, ∑ j : Fin 5, B.directedError k i j
  (c 1 : ℝ) * total 1 +
    ∑ k ∈ (Finset.range (m + 1)).filter (fun k => 2 ≤ k), (c k : ℝ) * total k

def Block.minVertexEnergy (B : Block) (F : ℝ → ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty (α := Fin 4 → Corner))
    (fun a => energy F (avatar (B.vertex a)))

/-- The pointwise form of Schwartz's Energy Theorem, consumed by the leaf verifier. -/
def EnergyBlockLowerBound : Prop :=
  ∀ (B : Block) (m : ℕ) (c : ℕ → ℕ) (p : Parameters),
    B.admissible → B.contains p →
      B.minVertexEnergy (mixedPotential m c) - B.energyError m c ≤
        energy (mixedPotential m c) (avatar p)

end Contracts
end FivePointEnergy
