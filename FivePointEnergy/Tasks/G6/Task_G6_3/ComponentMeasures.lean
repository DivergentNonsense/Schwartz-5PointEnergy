module

public import FivePointEnergy.G6.Coordinates
public import FivePointEnergy.Tasks.G6.Task_G6_3.ErrorAggregation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

namespace FivePointEnergy.Tasks.G6.Task_G6_3.ComponentMeasures

open scoped BigOperators InnerProductSpace
open FivePointEnergy.G6

def cornerVec (b : Block) (i : Fin 5) (a : Contracts.Corner) : Vec :=
  Fin.lastCases north (fun k => stereo
    (if a 0 then (b k).xhi else (b k).xlo, if a 1 then (b k).yhi else (b k).ylo)) i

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


private theorem toE3_cornerVec (b : Block) (i : Fin 5) (a : Contracts.Corner) :
    toE3 (cornerVec b i a) = ((contractBlock b).sphereCorner i a : E3) := by
  induction i using Fin.lastCases with
  | last =>
    unfold cornerVec Contracts.Block.sphereCorner
    rw [Fin.lastCases_last, Fin.lastCases_last]
    norm_num [toE3, north, northPole]
  | cast k =>
    simp only [cornerVec, Contracts.Block.sphereCorner, Fin.lastCases_castSucc]
    rw [corner_eq_plane]
    cases a 0 <;> cases a 1 <;> exact toE3_stereo _ _

/-- The two corners are chosen independently, even when both lie in the same component. -/
theorem chordSq_cornerVec_cast (b : Block) (i j : Fin 5) (a d : Contracts.Corner) :
    (FivePointEnergy.G6.chordSq (cornerVec b i a) (cornerVec b j d) : ℝ) =
      FivePointEnergy.chordSq ((contractBlock b).sphereCorner i a)
        ((contractBlock b).sphereCorner j d) := by
  unfold FivePointEnergy.chordSq
  rw [dist_eq_norm, ← toE3_cornerVec, ← toE3_cornerVec,
    SphericalGeometry.norm_sq_coordinates]
  simp [FivePointEnergy.G6.chordSq, toE3, PiLp.sub_apply, add_assoc]

private theorem corner_eq (a : Contracts.Corner) : a = ![a 0, a 1] := by
  ext i
  fin_cases i <;> rfl

private theorem square_diameter (s : Contracts.Corner → UnitSphere) :
    Contracts.maxOver (fun p : Contracts.Corner × Contracts.Corner => chordSq (s p.1) (s p.2)) =
      max (max (chordSq (s ![false,false]) (s ![true,false])) (chordSq (s ![true,false]) (s ![true,true])))
        (max (max (chordSq (s ![true,true]) (s ![false,true])) (chordSq (s ![false,true]) (s ![false,false])))
          (max (chordSq (s ![false,false]) (s ![true,true])) (chordSq (s ![true,false]) (s ![false,true])))) := by
  unfold Contracts.maxOver
  apply le_antisymm
  · apply Finset.sup'_le
    rintro ⟨a, d⟩ _
    conv_lhs => rw [corner_eq a, corner_eq d]
    have h0 : 0 ≤ chordSq (s ![false,false]) (s ![true,false]) := by
      unfold chordSq
      positivity
    cases a 0 <;> cases a 1 <;> cases d 0 <;> cases d 1 <;>
      simp only [chordSq_self, le_max_iff] <;>
      grind [chordSq_comm]
  · simp only [max_le_iff]
    have h (a d : Contracts.Corner) :
        chordSq (s a) (s d) ≤ Finset.univ.sup' Finset.univ_nonempty
          (fun p : Contracts.Corner × Contracts.Corner => chordSq (s p.1) (s p.2)) :=
      Finset.le_sup' (fun p : Contracts.Corner × Contracts.Corner => chordSq (s p.1) (s p.2))
        (Finset.mem_univ (a, d))
    exact ⟨⟨h ![false,false] ![true,false], h ![true,false] ![true,true]⟩,
      ⟨⟨h ![true,true] ![false,true], h ![false,true] ![false,false]⟩,
      ⟨h ![false,false] ![true,true], h ![true,false] ![false,true]⟩⟩⟩


private theorem segment_diameter (B : Contracts.Block)
    (h : ∀ a : Contracts.Corner, B.sphereCorner 0 a = B.sphereCorner 0 ![a 0, a 0]) :
    B.diameterSq 0 = chordSq (B.sphereCorner 0 ![false,false]) (B.sphereCorner 0 ![true,true]) := by
  unfold Contracts.Block.diameterSq Contracts.maxOver
  apply le_antisymm
  · apply Finset.sup'_le
    rintro ⟨a, d⟩ _
    change chordSq (B.sphereCorner 0 a) (B.sphereCorner 0 d) ≤ _
    rw [h a, h d]
    cases a 0 <;> cases d 0
    · simp only [chordSq_self]; unfold chordSq; positivity
    · rfl
    · rw [chordSq_comm (B.sphereCorner 0 ![true,true])]
    · simp only [chordSq_self]; unfold chordSq; positivity
  · exact Finset.le_sup' (fun p : Contracts.Corner × Contracts.Corner =>
      chordSq (B.sphereCorner 0 p.1) (B.sphereCorner 0 p.2))
      (Finset.mem_univ (![false,false], ![true,true]))

private theorem chord_sq_at (b : Block) (k : Fin 4) (x y u v : Bool) :
    chordSq ((contractBlock b).sphereCorner k.castSucc ![x,y])
      ((contractBlock b).sphereCorner k.castSucc ![u,v]) =
      (FivePointEnergy.G6.chordSq
        (stereo (if x then (b k).xhi else (b k).xlo, if y then (b k).yhi else (b k).ylo))
        (stereo (if u then (b k).xhi else (b k).xlo, if v then (b k).yhi else (b k).ylo)) : ℝ) := by
  rw [← chordSq_cornerVec_cast]
  simp only [cornerVec, Fin.lastCases_castSucc, Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

theorem diameter_cast (b : Block) (hy : (b 0).yhi = (b 0).ylo) (i : Fin 5) :
    ((measures b i).1 : ℝ) = (contractBlock b).diameterSq i := by
  have hs (k : Fin 4) :
      ((measSquare (b k)).1 : ℝ) = (contractBlock b).diameterSq k.castSucc := by
    unfold Contracts.Block.diameterSq
    rw [square_diameter]
    simp only [chord_sq_at, Bool.false_eq_true, ↓reduceIte, measSquare, corners, Rat.cast_max]
  have hz : ((measSegment (b 0)).1 : ℝ) = (contractBlock b).diameterSq 0 := by
    rw [segment_diameter]
    · change _ = chordSq ((contractBlock b).sphereCorner (0 : Fin 4).castSucc ![false,false])
        ((contractBlock b).sphereCorner (0 : Fin 4).castSucc ![true,true])
      rw [chord_sq_at]
      rfl
    · intro a
      have hc : (contractBlock b).corner 0 a =
          (contractBlock b).corner 0 ![a 0, a 0] := by
        rw [corner_eq_plane, corner_eq_plane]
        cases a 0 <;> cases a 1 <;> simp [hy]
      change inverseStereo ((contractBlock b).corner 0 a) =
        inverseStereo ((contractBlock b).corner 0 ![a 0, a 0])
      rw [hc]
  fin_cases i
  · exact hz
  · exact hs 1
  · exact hs 2
  · exact hs 3
  · change ((0 : ℚ) : ℝ) = (contractBlock b).diameterSq (Fin.last 4)
    unfold Contracts.Block.diameterSq Contracts.maxOver Contracts.Block.sphereCorner
    simp only [Fin.lastCases_last, chordSq_self, Finset.sup'_const, Rat.cast_zero]

theorem delta_cast (b : Block) (hy : (b 0).yhi = (b 0).ylo) (i : Fin 5) :
    ((measures b i).2 : ℝ) = (contractBlock b).delta i := by
  have hs (k : Fin 4) (h : k ≠ 0) :
      ((measSquare (b k)).2 : ℝ) = (contractBlock b).delta k.castSucc := by
    have h0 : k.castSucc ≠ (0 : Fin 5) := fun he => h (Fin.ext (congrArg (fun j : Fin 5 => j.val) he))
    let A := (contractBlock b).sphereCorner k.castSucc ![false,false]
    let B := (contractBlock b).sphereCorner k.castSucc ![true,false]
    let C := (contractBlock b).sphereCorner k.castSucc ![true,true]
    let D := (contractBlock b).sphereCorner k.castSucc ![false,true]
    have hc (d : ℚ) :
        (((d + d^2) / 4 : ℚ) : ℝ) = Contracts.chiSq 1 (d : ℝ) := by
      push_cast
      unfold Contracts.chiSq
      ring
    simp only [measSquare, corners, Rat.cast_add, Rat.cast_max, hc]
    rw [Contracts.Block.delta, ite_eq_right (Fin.castSucc_ne_last k), ite_eq_right h0]
    change _ =
      max (Contracts.chiSq 1 (chordSq A B)) (Contracts.chiSq 1 (chordSq D C)) +
      max (Contracts.chiSq 1 (chordSq A D)) (Contracts.chiSq 1 (chordSq B C))
    rw [← chordSq_comm C D, ← chordSq_comm D A, max_comm (Contracts.chiSq 1 (chordSq D A))]
    simp only [A, B, C, D, chord_sq_at, Bool.false_eq_true, ↓reduceIte]
  fin_cases i
  · change ((measures b (0 : Fin 5)).2 : ℝ) = (contractBlock b).delta 0
    have hd := diameter_cast b hy (0 : Fin 5)
    rw [Contracts.Block.delta, ite_eq_right (show (0 : Fin 5) ≠ Fin.last 4 by decide), ite_eq_left rfl, ← hd]
    simp only [measures, Matrix.cons_val_zero, measSegment, Rat.cast_add, Rat.cast_div,
      Rat.cast_pow, Rat.cast_ofNat, Contracts.chiSq]
    ring
  · exact hs 1 (by decide)
  · exact hs 2 (by decide)
  · exact hs 3 (by decide)
  · change ((0 : ℚ) : ℝ) = (contractBlock b).delta (Fin.last 4)
    simp [Contracts.Block.delta]


/-- Every real component corner is represented in the corresponding checker list. -/
theorem cornerVec_mem (b : Block) (hy : (b 0).yhi = (b 0).ylo)
    (i : Fin 5) (a : Contracts.Corner) : cornerVec b i a ∈ points b i := by
  induction i using Fin.lastCases with
  | last => rw [cornerVec, Fin.lastCases_last]; exact List.mem_singleton.mpr rfl
  | cast k =>
    rw [cornerVec, Fin.lastCases_castSucc]
    fin_cases k <;> cases a 0 <;> cases a 1 <;>
      simp [hy, points, FivePointEnergy.G6.segment, square, corners]

private theorem le_foldl_max (l : List ℚ) (q : ℚ) (c : ℚ) :
    q ≤ c ∨ q ∈ l → q ≤ l.foldl max c := by
  induction l generalizing c with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rintro (hc | rfl | hm)
    · exact ih _ (Or.inl (hc.trans (le_max_left _ _)))
    · exact ih _ (Or.inl (le_max_right _ _))
    · exact ih _ (Or.inr hm)

private theorem pairBase_le_tableHigh (b : Block) (i j : Fin 5)
    (v w : Vec) (hv : v ∈ points b i) (hw : w ∈ points b j) :
    pairBase v w ≤ ErrorAggregation.tableHigh b i j := by
  unfold ErrorAggregation.tableHigh
  apply le_foldl_max
  right
  apply List.mem_flatten.mpr
  exact ⟨_, List.mem_map.mpr ⟨v, hv, rfl⟩, List.mem_map.mpr ⟨w, hw, rfl⟩⟩

private theorem pairBase_cast (b : Block) (i j : Fin 5) (a d : Contracts.Corner) :
    (pairBase (cornerVec b i a) (cornerVec b j d) : ℝ) =
      2 + 2 * ⟪((contractBlock b).sphereCorner i a : E3),
        ((contractBlock b).sphereCorner j d : E3)⟫_ℝ := by
  simp only [pairBase, Rat.cast_sub, Rat.cast_ofNat, chordSq_cornerVec_cast]
  unfold chordSq
  rw [dist_eq_norm, norm_sub_sq_real, SphericalGeometry.sphere_norm, SphericalGeometry.sphere_norm]
  ring

theorem delta_nonneg (B : Contracts.Block) (i : Fin 5) : 0 ≤ B.delta i := by
  have hc (D : ℝ) (hD : 0 < D) (d : ℝ) (hd : 0 ≤ d) : 0 ≤ Contracts.chiSq D d := by
    unfold Contracts.chiSq
    positivity
  unfold Contracts.Block.delta
  split
  · exact le_rfl
  split
  · apply hc 2 (by norm_num)
    unfold Contracts.Block.diameterSq Contracts.maxOver
    let a : Contracts.Corner := fun _ => false
    have h := Finset.le_sup' (fun p : Contracts.Corner × Contracts.Corner =>
      chordSq (B.sphereCorner i p.1) (B.sphereCorner i p.2)) (Finset.mem_univ (a,a))
    exact (chordSq_nonneg _ _).trans h
  · exact add_nonneg ((hc 1 (by norm_num) _ (chordSq_nonneg _ _)).trans (le_max_left _ _))
      ((hc 1 (by norm_num) _ (chordSq_nonneg _ _)).trans (le_max_left _ _))

theorem base_bounds (b : Block) (hy : (b 0).yhi = (b 0).ylo) (i j : Fin 5) (hi : i ≠ 4) :
    let high : ℝ := if i < j then ErrorAggregation.tableHigh b i j else ErrorAggregation.tableHigh b j i
    0 ≤ 2 + 2 * (contractBlock b).dotBound i j ∧
      2 + 2 * (contractBlock b).dotBound i j ≤ if j = 4 then high else
        high + 2 * (((measures b i).2 : ℝ) + (measures b j).2 +
          (measures b i).2 * (measures b j).2) := by
  dsimp only
  let B := contractBlock b
  let f (a : Contracts.Corner × Contracts.Corner) : ℝ :=
    ⟪(B.sphereCorner i a.1 : E3), (B.sphereCorner j a.2 : E3)⟫_ℝ
  let high : ℝ := if i < j then ErrorAggregation.tableHigh b i j else ErrorAggregation.tableHigh b j i
  have hup : 2 + 2 * Contracts.maxOver f ≤ high := by
    have h (a : Contracts.Corner × Contracts.Corner) : 2 + 2 * f a ≤ high := by
      dsimp [f, high, B]
      split
      · rw [← pairBase_cast]
        exact_mod_cast pairBase_le_tableHigh b i j _ _ (cornerVec_mem b hy i a.1) (cornerVec_mem b hy j a.2)
      · rw [real_inner_comm, ← pairBase_cast]
        exact_mod_cast pairBase_le_tableHigh b j i _ _ (cornerVec_mem b hy j a.2) (cornerVec_mem b hy i a.1)
    suffices hsup : Contracts.maxOver f ≤ (high - 2) / 2 by linarith
    unfold Contracts.maxOver
    exact Finset.sup'_le _ _ (fun a _ => by linarith [h a])
  have hlo : 0 ≤ 2 + 2 * Contracts.maxOver f := by
    let a : Contracts.Corner := fun _ => false
    have hsup : f (a,a) ≤ Contracts.maxOver f := Finset.le_sup' f (Finset.mem_univ (a,a))
    have hb : 0 ≤ 2 + 2 * f (a,a) := by
      dsimp [f, B]
      rw [← pairBase_cast, pairBase, Rat.cast_sub, Rat.cast_ofNat, chordSq_cornerVec_cast]
      exact sub_nonneg.mpr (chordSq_le_four _ _)
    linarith
  have hi' : i ≠ Fin.last 4 := hi
  have hn : 0 ≤ B.delta i + B.delta j + B.delta i * B.delta j :=
    add_nonneg (add_nonneg (delta_nonneg B i) (delta_nonneg B j))
      (mul_nonneg (delta_nonneg B i) (delta_nonneg B j))
  change _ ≤ 2 + 2 * (Contracts.maxOver f +
    (if i = Fin.last 4 ∨ j = Fin.last 4 then 0 else B.delta i + B.delta j + B.delta i * B.delta j)) ∧ _
  unfold Contracts.Block.dotBound
  rw [delta_cast b hy i, delta_cast b hy j]
  by_cases hj : j = 4
  · have hj' : j = Fin.last 4 := hj
    simp only [hj', show Fin.last 4 = (4 : Fin 5) by decide, or_true, ite_true, add_zero]
    exact ⟨hlo, by simpa only [high, f, B, hj, apply_ite] using hup⟩
  · have hj' : j ≠ Fin.last 4 := hj
    simp only [hi', hj', hj, or_self, ite_false]
    change 0 ≤ 2 + 2 * (Contracts.maxOver f + _) ∧
      2 + 2 * (Contracts.maxOver f + _) ≤ high + 2 * _
    constructor <;> linarith

end FivePointEnergy.Tasks.G6.Task_G6_3.ComponentMeasures
