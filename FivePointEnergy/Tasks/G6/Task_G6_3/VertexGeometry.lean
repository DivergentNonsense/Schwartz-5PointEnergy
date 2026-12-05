module

public import FivePointEnergy.G6.Coordinates
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

namespace FivePointEnergy.Tasks.G6.Task_G6_3.VertexGeometry

open scoped BigOperators
open FivePointEnergy.G6

/-- Corner order in the rational checker: southwest, southeast, northeast, northwest. -/
private def squareIndex (x y : Bool) : ℕ :=
  if y then (if x then 2 else 3) else (if x then 1 else 0)

/-- Encode a contract vertex as one of the rational checker's vertex choices. -/
def encodeVertex (a : Fin 4 → Contracts.Corner) : Fin 5 → ℕ :=
  ![if a 0 0 then 1 else 0, squareIndex (a 1 0) (a 1 1),
    squareIndex (a 2 0) (a 2 1), squareIndex (a 3 0) (a 3 1), 0]

theorem encodeVertex_mem (a : Fin 4 → Contracts.Corner) : encodeVertex a ∈ vertexChoices := by
  simp only [encodeVertex, vertexChoices, List.mem_flatMap, List.mem_map]
  have hs (x y : Bool) : squareIndex x y ∈ ([0, 1, 2, 3] : List ℕ) := by
    cases x <;> cases y <;> decide
  refine ⟨_, ?_, _, hs _ _, _, hs _ _, _, hs _ _, rfl⟩
  cases a 0 0 <;> decide

private def toE3 (v : Vec) : E3 :=
  SphericalGeometry.vec3 v.1 v.2.1 v.2.2

private theorem toE3_stereo (x y : ℚ) :
    toE3 (stereo (x,y)) = (inverseStereo (plane x y) : E3) := by
  rw [inverseStereo_val, plane_norm_sq]
  simp only [toE3, stereo, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat,
    Rat.cast_sub, Rat.cast_one, Rat.cast_add, Rat.cast_pow]
  simp [add_assoc]

private theorem corner_eq_plane (b : Block) (i : Fin 4) (a : Contracts.Corner) :
    (contractBlock b).corner i a =
      plane (if a 0 then (b i).xhi else (b i).xlo) (if a 1 then (b i).yhi else (b i).ylo) := by
  ext d
  fin_cases d <;> simp [Contracts.Block.corner, contractBlock]

private theorem segment_lookup (r : Rect) (a : Contracts.Corner) (hy : r.yhi = r.ylo) :
    ((FivePointEnergy.G6.segment r)[if a 0 then 1 else 0]?).getD north =
      stereo (if a 0 then r.xhi else r.xlo, if a 1 then r.yhi else r.ylo) := by
  cases a 0 <;> cases a 1 <;> simp_all [FivePointEnergy.G6.segment]

private theorem square_lookup (r : Rect) (a : Contracts.Corner) :
    ((square r)[squareIndex (a 0) (a 1)]?).getD north =
      stereo (if a 0 then r.xhi else r.xlo, if a 1 then r.yhi else r.ylo) := by
  cases a 0 <;> cases a 1 <;> simp_all [square, squareIndex, corners]

private theorem getVertex_castSucc (b : Block) (a : Fin 4 → Contracts.Corner)
    (hy : (b 0).yhi = (b 0).ylo) (k : Fin 4) :
    getVertex b (encodeVertex a) k.castSucc =
      stereo (if a k 0 then (b k).xhi else (b k).xlo,
        if a k 1 then (b k).yhi else (b k).ylo) := by
  fin_cases k
  · exact segment_lookup (b 0) (a 0) hy
  · exact square_lookup (b 1) (a 1)
  · exact square_lookup (b 2) (a 2)
  · exact square_lookup (b 3) (a 3)

private theorem toE3_getVertex (b : Block) (a : Fin 4 → Contracts.Corner)
    (hy : (b 0).yhi = (b 0).ylo) (i : Fin 5) :
    toE3 (getVertex b (encodeVertex a) i) =
      (avatar ((contractBlock b).vertex a) i : E3) := by
  induction i using Fin.lastCases with
  | last =>
    rw [avatar_last]
    norm_num [toE3, getVertex, encodeVertex, points, north, Fin.last]
  | cast k =>
    rw [getVertex_castSucc b a hy, toE3_stereo, avatar_castSucc]
    change _ = (inverseStereo ((contractBlock b).corner k (a k)) : E3)
    rw [corner_eq_plane]
    cases a k 0 <;> cases a k 1 <;> rfl

/-- Rational chord length equals the real chord length at the encoded contract vertex. -/
theorem chordSq_encodeVertex_cast (b : Block) (a : Fin 4 → Contracts.Corner)
    (hy : (b 0).yhi = (b 0).ylo) (i j : Fin 5) :
    (FivePointEnergy.G6.chordSq (getVertex b (encodeVertex a) i)
      (getVertex b (encodeVertex a) j) : ℝ) =
      FivePointEnergy.chordSq (avatar ((contractBlock b).vertex a) i)
        (avatar ((contractBlock b).vertex a) j) := by
  unfold FivePointEnergy.chordSq
  rw [dist_eq_norm, ← toE3_getVertex b a hy, ← toE3_getVertex b a hy,
    SphericalGeometry.norm_sq_coordinates]
  simp [FivePointEnergy.G6.chordSq, toE3, PiLp.sub_apply, add_assoc]

/-- The checker's ten rational pair distances give the entire real vertex energy. -/
theorem energy_vertex_eq_pair_sum (b : Block) (a : Fin 4 → Contracts.Corner)
    (hy : (b 0).yhi = (b 0).ylo) (F : ℝ → ℝ) :
    energy F (avatar ((contractBlock b).vertex a)) =
      (pairs.map fun (i,j) => F (FivePointEnergy.G6.chordSq
        (getVertex b (encodeVertex a) i) (getVertex b (encodeVertex a) j))).sum := by
  simp only [chordSq_encodeVertex_cast b a hy, energy]
  simp only [pairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.sum_univ_succ]
  norm_num [Fin.lt_def]
  abel

/-- Any uniform rational-table bound transfers to the real minimum used by G6-3. -/
theorem le_minVertexEnergy_of_pair_bounds (b : Block) (hy : (b 0).yhi = (b 0).ylo)
    (F : ℝ → ℝ) (lower : ℝ)
    (h : ∀ choices ∈ vertexChoices,
      lower ≤ (pairs.map fun (i,j) => F (FivePointEnergy.G6.chordSq
        (getVertex b choices i) (getVertex b choices j))).sum) :
    lower ≤ (contractBlock b).minVertexEnergy F := by
  unfold Contracts.Block.minVertexEnergy
  apply Finset.le_inf'
  intro a _
  rw [energy_vertex_eq_pair_sum b a hy F]
  exact h _ (encodeVertex_mem a)

end FivePointEnergy.Tasks.G6.Task_G6_3.VertexGeometry
