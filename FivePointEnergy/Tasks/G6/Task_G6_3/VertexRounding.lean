module

public import FivePointEnergy.TaskStatements.G6
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

namespace FivePointEnergy.Tasks.G6.Task_G6_3.VertexRounding

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

/-- The polynomial used by the production reference includes the signed linear term. -/
theorem referencePairEnergy_cast (p : PotentialId) (t : ℚ) :
    (referencePairEnergy p (positiveTerms p) t : ℝ) = p.potential (4 - (t : ℝ)) := by
  have h3 : positiveTerms .g3 = [(3,1)] := by decide
  have h4 : positiveTerms .g4 = [(4,1)] := by decide
  have h5 : positiveTerms .g5Flat = [(5,1)] := by decide
  have h6 : positiveTerms .g6 = [(6,1)] := by decide
  have h10a : positiveTerms .g10Sharp = [(2,68),(5,13),(10,1)] := by decide
  have h10b : positiveTerms .g10SharpSharp = [(2,102),(5,28),(10,1)] := by decide
  cases p <;> norm_num [referencePairEnergy, h3, h4, h5, h6, h10a, h10b,
    PotentialId.coeff, PotentialId.potential, Contracts.Auxiliary.potential, G] <;> ring

/-- The accepted threshold uses the same TBP calibration as the real statement. -/
theorem referenceTarget_cast (p : PotentialId) :
    (referenceTarget p : ℝ) = energy p.potential tbp := by
  rw [PotentialId.tbpEnergy_eq]
  cases p <;> norm_num [referenceTarget]

/-- Unrounded sum of the production reference's pair energies at a single vertex choice. -/
@[expose] def referenceVertexEnergy (p : PotentialId) (b : Block) (choices : Fin 5 → ℕ) : ℚ :=
  (pairs.map fun (i, j) =>
    referencePairEnergy p (positiveTerms p)
      (pairBase (getVertex b choices i) (getVertex b choices j))).sum

private theorem validChoice (b : Block) {choices : Fin 5 → ℕ}
    (h : choices ∈ vertexChoices) (i : Fin 5) : choices i < (points b i).length := by
  simp only [vertexChoices, List.mem_flatMap, List.mem_map] at h
  rcases h with ⟨a, ha, b', hb, c, hc, d, hd, rfl⟩
  fin_cases i <;> simp [points, FivePointEnergy.G6.segment, square] <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc hd <;> omega

private theorem referenceTableLookup (p : PotentialId) (b : Block) (choices : Fin 5 → ℕ)
    (h : choices ∈ vertexChoices) (i j : Fin 5) :
    (let rows := ((points b i).map fun v =>
        ((points b j).map fun w =>
          roundDown (referencePairEnergy p (positiveTerms p) (pairBase v w))).toArray).toArray
     let row := (rows[choices i]?).getD #[]
     (row[choices j]?).getD 0) =
      roundDown (referencePairEnergy p (positiveTerms p)
        (pairBase (getVertex b choices i) (getVertex b choices j))) := by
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

/-- The checker proves an exact unrounded rational lower bound at every enumerated vertex.
The up-rounded target and each down-rounded pair use the same positive scale. -/
theorem referenceVertex_margin_of_check {p : PotentialId} {b : Block} {safety : ℚ}
    (h : referenceLeafCheckWithCushion p b safety = true) {choices : Fin 5 → ℕ}
    (hc : choices ∈ vertexChoices) :
    referenceTarget p + safety + (referenceLeafData p b).2 ≤
      referenceVertexEnergy p b choices := by
  simp only [referenceLeafCheckWithCushion, Bool.and_eq_true] at h
  have hh := of_decide_eq_true (List.all_eq_true.mp h.2 choices hc)
  change roundUp (referenceTarget p + safety + (referenceLeafData p b).2) ≤
    vertexLower (referenceLeafData p b).1 choices at hh
  have htable : vertexLower (referenceLeafData p b).1 choices =
      ((pairs.map fun (i,j) => referencePairEnergy p (positiveTerms p)
        (pairBase (getVertex b choices i) (getVertex b choices j))).map roundDown).sum := by
    simp only [vertexLower, referenceLeafData, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    rcases a with ⟨i,j⟩
    simpa only [Function.comp_def, List.map_map] using
      referenceTableLookup p b choices hc i j
  rw [htable] at hh
  have hpositive : (0 : ℚ) < ((2^64 : ℕ) : ℚ) := by norm_num
  apply le_of_mul_le_mul_right _ hpositive
  exact (scaled_le_roundUp _).trans ((Int.cast_le.mpr hh).trans (roundDown_sum _))

end FivePointEnergy.Tasks.G6.Task_G6_3.VertexRounding
