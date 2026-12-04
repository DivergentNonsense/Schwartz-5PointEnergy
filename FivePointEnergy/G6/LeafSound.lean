module

public import FivePointEnergy.G6.Coverage
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

public section

namespace FivePointEnergy.G6

def vertexEnergy (p : Potential) (b : Block) (choices : Fin 5 → ℕ) : ℚ :=
  (pairs.map fun (i,j) => pairEnergy p (getVertex b choices i) (getVertex b choices j)).sum

private theorem validChoice (b : Block) {choices : Fin 5 → ℕ}
    (h : choices ∈ vertexChoices) (i : Fin 5) :
    choices i < (points b i).length := by
  simp only [vertexChoices, List.mem_flatMap, List.mem_map] at h
  rcases h with ⟨a, ha, b', hb, c, hc, d, hd, rfl⟩
  fin_cases i <;> simp [points, segment, square] <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc hd <;> omega

private theorem tableLookup (p : Potential) (b : Block) (choices : Fin 5 → ℕ)
    (h : choices ∈ vertexChoices) (i j : Fin 5) :
    (let rows := ((points b i).map fun v =>
        ((points b j).map fun w => roundDown (pairEnergy p v w)).toArray).toArray
     let row := (rows[choices i]?).getD #[]
     (row[choices j]?).getD 0) =
      roundDown (pairEnergy p (getVertex b choices i) (getVertex b choices j)) := by
  simp only [List.getElem?_toArray, List.getElem?_map,
    List.getElem?_eq_getElem (validChoice b h i), List.getElem?_eq_getElem (validChoice b h j),
    Option.map_some, Option.getD_some, getVertex]

private theorem roundDown_sum (xs : List ℚ) :
    (((xs.map roundDown).sum : ℤ) : ℚ) ≤ xs.sum * (2^64 : ℕ) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul]
    exact add_le_add (Rat.floor_le _) ih

private theorem scaled_le_roundUp (q : ℚ) :
    q * (2^64 : ℕ) ≤ (roundUp q : ℚ) := by
  have h := Rat.floor_le (-q * (2^64 : ℕ))
  simp only [roundUp, roundDown, Int.cast_neg, neg_mul] at h ⊢
  exact le_neg_of_le_neg h

/-- Clearing the fixed positive scale preserves the checked inequality and accounts for
outward rounding of every pair and of the target plus error. -/
theorem vertex_margin_of_check {p : Potential} {b : Block}
    (h : leafCheck p b = true) {choices : Fin 5 → ℕ} (hc : choices ∈ vertexChoices) :
    target p + cushion + totalError p b ≤ vertexEnergy p b choices := by
  have hh := of_decide_eq_true (List.all_eq_true.mp h choices hc)
  change roundUp (target p + cushion + totalError p b) ≤
    vertexLower (pairTables p b) choices at hh
  have htable : vertexLower (pairTables p b) choices =
      ((pairs.map fun (i,j) => pairEnergy p (getVertex b choices i) (getVertex b choices j)).map roundDown).sum := by
    simp only [vertexLower, pairTables, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    rcases a with ⟨i,j⟩
    exact tableLookup p b choices hc i j
  rw [htable] at hh
  have hpositive : (0 : ℚ) < ((2^64 : ℕ) : ℚ) := by norm_num
  apply le_of_mul_le_mul_right _ hpositive
  exact (scaled_le_roundUp _).trans ((Int.cast_le.mpr hh).trans (roundDown_sum _))

/-- Pointwise G5 estimate with a minimizing vertex as witness. Its geometric proof pertains
to the admissible closed blocks. The rational comparison and strict margin are proved here. -/
def BlockEstimate (p : Potential) (b : Block) : Prop :=
  ∀ x, Contains b x → ∃ choices ∈ vertexChoices,
    (↑(vertexEnergy p b choices) : ℝ) - ↑(totalError p b) ≤ realEnergy p x

theorem energyLeaf_sound {p : Potential} {b : Block}
    (h : leafCheck p b = true) (estimate : BlockEstimate p b) : EnergyConclusion p b := by
  unfold EnergyConclusion
  intro x hx _
  obtain ⟨choices, hc, hestimate⟩ := estimate x hx
  have hmargin : (↑(target p + cushion + totalError p b) : ℝ) ≤ ↑(vertexEnergy p b choices) :=
    Rat.cast_le.mpr (vertex_margin_of_check h hc)
  have hpositive : (0 : ℝ) < ↑cushion := by apply Rat.cast_pos.mpr; norm_num [cushion]
  push_cast at hmargin
  linarith only [hmargin, hpositive, hestimate]

/-- A G5 estimate is required precisely at the energy leaves of the certificate. -/
def EnergyLeafEstimates (p : Potential) (b : Block) : Certificate → Prop
  | .energy => BlockEstimate p b
  | .special => True
  | .bisect l r =>
    EnergyLeafEstimates p (xChild b false) l ∧ EnergyLeafEstimates p (xChild b true) r
  | .quarter i sw se ne nw =>
    EnergyLeafEstimates p (xyChild b i false false) sw ∧
    EnergyLeafEstimates p (xyChild b i true false) se ∧
    EnergyLeafEstimates p (xyChild b i true true) ne ∧
    EnergyLeafEstimates p (xyChild b i false true) nw

theorem covers_of_estimates (p : Potential) (b : Block) (t : Certificate)
    (ht : check p b t = true) (he : EnergyLeafEstimates p b t) : EnergyConclusion p b := by
  induction t generalizing b with
  | energy =>
    exact energyLeaf_sound ht he
  | special =>
    cases p with
    | g4 => simp [check] at ht
    | g10sharp =>
      intro x hb hs
      exact (hs (special_sound ht hb)).elim
  | bisect left right ihl ihr =>
    simp only [check, Bool.and_eq_true] at ht
    intro x hb hs
    rcases bisect_covers hb with hl | hr
    · exact ihl _ ht.1 he.1 x hl hs
    · exact ihr _ ht.2 he.2 x hr hs
  | quarter i sw se ne nw ihsw ihse ihne ihnw =>
    simp only [check, Bool.and_eq_true] at ht
    intro x hb hs
    rcases quarter_covers i hb with hsw | hse | hne | hnw
    · exact ihsw _ ht.1.1.1 he.1 x hsw hs
    · exact ihse _ ht.1.1.2 he.2.1 x hse hs
    · exact ihne _ ht.1.2 he.2.2.1 x hne hs
    · exact ihnw _ ht.2 he.2.2.2 x hnw hs


end FivePointEnergy.G6


