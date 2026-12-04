module

public import FivePointEnergy.TaskStatements.G5
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The energy estimate assembled from the hull weights and single replacement. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FivePointEnergy.TaskStatements.G5

open FivePointEnergy.Contracts

theorem avatar_inComponent (B : Block) {p : Parameters} (hp : B.contains p) (i : Fin 5) :
    InComponent B i (avatar p i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [InComponent, Fin.lastCases_last, avatar_last]
  · rw [InComponent, Fin.lastCases_castSucc, avatar_castSucc]
    exact ⟨p j, hp j, rfl⟩

theorem sphereCorner_inComponent (B : Block) (hB : B.admissible)
    (i : Fin 5) (a : Corner) : InComponent B i (B.sphereCorner i a) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [InComponent, Block.sphereCorner, Fin.lastCases_last]
  · rw [InComponent, Block.sphereCorner, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
    refine ⟨B.corner j a, fun d => ?_, rfl⟩
    change B.lower j d ≤ (if a d then B.upper j d else B.lower j d) ∧
      (if a d then B.upper j d else B.lower j d) ≤ B.upper j d
    cases h : a d <;> simp [hB.1 j d]

/-- Replacing both points costs the sum of the directed errors. -/
theorem twoPointAverage_le (replaceOne : G5_2) (B : Block) (hB : B.admissible)
    {i j : Fin 5} (hij : i ≠ j) {v z : UnitSphere}
    (hv : InComponent B i v) (hz : InComponent B j z)
    {w w' : Corner → ℝ} (hw : HullWeights B i v w) (hw' : HullWeights B j z w')
    (k : ℕ) (hk : 1 ≤ k) :
    (∑ a, w a * ∑ b, w' b * directedPotential k
        (chordSq (B.sphereCorner i a) (B.sphereCorner j b))) ≤
      directedPotential k (chordSq v z) + B.directedError k i j + B.directedError k j i := by
  let f := directedPotential k
  have hfirst := sub_le_iff_le_add.mp (replaceOne B hB i v hv w hw j z hij hz k hk)
  have hsecond (a : Corner) :
      (∑ b, w' b * f (chordSq (B.sphereCorner i a) (B.sphereCorner j b))) ≤
        f (chordSq (B.sphereCorner i a) z) + B.directedError k j i := by
    have h : (∑ b, w' b * f (chordSq (B.sphereCorner i a) (B.sphereCorner j b))) -
        f (chordSq (B.sphereCorner i a) z) ≤ B.directedError k j i := by
      simpa only [f, chordSq_comm] using
        replaceOne B hB j z hz w' hw' i (B.sphereCorner i a) hij.symm
          (sphereCorner_inComponent B hB i a) k hk
    linarith only [h]
  change (∑ a, w a * ∑ b, w' b * f
      (chordSq (B.sphereCorner i a) (B.sphereCorner j b))) ≤
        f (chordSq v z) + B.directedError k i j + B.directedError k j i
  calc
    _ ≤ ∑ a, w a * (f (chordSq (B.sphereCorner i a) z) + B.directedError k j i) :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hsecond a) (hw.1.1 a)
    _ = (∑ a, w a * f (chordSq (B.sphereCorner i a) z)) + B.directedError k j i := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw.1.2, one_mul]
    _ ≤ _ := by
      dsimp [f]
      linarith only [hfirst]

/-- Product weights on the labels. The north-pole label has repeated identical corners. -/
def productWeight (w : Fin 5 → Corner → ℝ) (v : Fin 5 → Corner) : ℝ :=
  ∏ i, w i (v i)

private theorem sum_weights (w : Fin 5 → Corner → ℝ) (hw : ∀ i, ConvexWeights (w i)) :
    ∑ v : Fin 5 → Corner, productWeight w v = 1 := by
  classical
  unfold productWeight
  simpa only [Fintype.piFinset_univ, (fun i => (hw i).2), Finset.prod_const_one] using
    (Finset.prod_univ_sum (fun _ : Fin 5 => (Finset.univ : Finset Corner)) w).symm

private theorem sum_weights_on_pair (w : Fin 5 → Corner → ℝ)
    (hw : ∀ i, ConvexWeights (w i)) {i j : Fin 5} (hij : i ≠ j) (a b : Corner) :
    (∑ v : Fin 5 → Corner, if v i = a ∧ v j = b then productWeight w v else 0) =
      w i a * w j b := by
  classical
  let keeps (l : Fin 5) (u : Corner) := (l = i → u = a) ∧ (l = j → u = b)
  let g (l : Fin 5) (u : Corner) := if keeps l u then w l u else 0
  have hkeep (v : Fin 5 → Corner) : (∀ l, keeps l (v l)) ↔ v i = a ∧ v j = b := by
    constructor
    · intro h
      exact ⟨(h i).1 rfl, (h j).2 rfl⟩
    · rintro ⟨hi, hj⟩ l
      exact ⟨fun h => h ▸ hi, fun h => h ▸ hj⟩
  have hg (l : Fin 5) :
      (∑ u, g l u) = (if l = i then w i a else 1) * (if l = j then w j b else 1) := by
    rcases eq_or_ne l i with rfl | hli
    · simp [g, keeps, hij, Finset.sum_ite_eq']
    rcases eq_or_ne l j with rfl | hlj
    · simp [g, keeps, hij.symm, Finset.sum_ite_eq']
    · simp [g, keeps, hli, hlj, (hw l).2]
  calc
    _ = ∑ v : Fin 5 → Corner, ∏ l, g l (v l) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [g, Finset.prod_ite_zero, Finset.mem_univ, true_implies, hkeep, productWeight]
    _ = ∏ l, ∑ u, g l u := by
      simpa only [Fintype.piFinset_univ] using
        (Finset.prod_univ_sum (fun _ : Fin 5 => (Finset.univ : Finset Corner)) g).symm
    _ = _ := by
      simp only [hg, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

/-- The two-coordinate marginal of product weights is the product of the two label weights. -/
theorem productWeight_pairAverage (w : Fin 5 → Corner → ℝ)
    (hw : ∀ i, ConvexWeights (w i)) {i j : Fin 5} (hij : i ≠ j)
    (f : Corner → Corner → ℝ) :
    (∑ v : Fin 5 → Corner, productWeight w v * f (v i) (v j)) =
      ∑ a, w i a * ∑ b, w j b * f a b := by
  classical
  calc
    _ = ∑ v : Fin 5 → Corner, ∑ a : Corner, ∑ b : Corner,
        if v i = a ∧ v j = b then productWeight w v * f a b else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      simp [ite_and, Finset.sum_ite_eq]
    _ = ∑ a : Corner, ∑ b : Corner,
        (∑ v : Fin 5 → Corner, if v i = a ∧ v j = b then productWeight w v else 0) *
          f a b := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      split <;> simp_all
    _ = _ := by
      simp_rw [sum_weights_on_pair w hw hij, Finset.mul_sum, mul_assoc]

private def fullVertex (v : Fin 5 → Corner) : Fin 4 → Corner := fun i => v i.castSucc

private theorem avatar_fullVertex (B : Block) (v : Fin 5 → Corner) (i : Fin 5) :
    avatar (B.vertex (fullVertex v)) i = B.sphereCorner i (v i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [avatar_last, Block.sphereCorner, Fin.lastCases_last]
  · rw [avatar_castSucc, Block.sphereCorner, Fin.lastCases_castSucc]
    rfl

private def totalError (B : Block) (k : ℕ) : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 5, B.directedError k i j

private theorem sum_directedErrors (B : Block) (k : ℕ) :
    (∑ i : Fin 5, ∑ j : Fin 5,
      if i < j then B.directedError k i j + B.directedError k j i else 0) = totalError B k := by
  let e := B.directedError k
  have hzero (i : Fin 5) : e i i = 0 := by simp [e, Block.directedError]
  change (∑ i : Fin 5, ∑ j : Fin 5, if i < j then e i j + e j i else 0) =
    ∑ i : Fin 5, ∑ j : Fin 5, e i j
  have hsplit (i j : Fin 5) :
      (if i < j then e i j + e j i else 0) =
        (if i < j then e i j else 0) + (if i < j then e j i else 0) := by
    split <;> simp_all
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j : Fin 5 => if i < j then e j i else 0)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, not_lt_of_ge h.le]
  · simp [hzero]
  · simp [h, not_lt_of_ge h.le]

/-- The weighted vertex average for a single signed basis potential. -/
private theorem basisVertexAverage_le (replaceOne : G5_2) (B : Block) (hB : B.admissible)
    {p : Parameters} (hp : B.contains p) (w : Fin 5 → Corner → ℝ)
    (hw : ∀ i, HullWeights B i (avatar p i) (w i)) (k : ℕ) (hk : 1 ≤ k) :
    (∑ v : Fin 5 → Corner, productWeight w v *
        energy (directedPotential k) (avatar (B.vertex (fullVertex v)))) ≤
      energy (directedPotential k) (avatar p) + totalError B k := by
  let f := directedPotential k
  let c (i j : Fin 5) (a b : Corner) := f (chordSq (B.sphereCorner i a) (B.sphereCorner j b))
  let old (i j : Fin 5) := f (chordSq (avatar p i) (avatar p j))
  let e := B.directedError k
  have hmarg (i j : Fin 5) (hij : i < j) :
      (∑ v : Fin 5 → Corner, productWeight w v * c i j (v i) (v j)) ≤
        old i j + (e i j + e j i) := by
    rw [productWeight_pairAverage w (fun l => (hw l).1) (ne_of_lt hij)]
    simpa only [c, old, e, f, add_assoc] using twoPointAverage_le replaceOne B hB
      (ne_of_lt hij) (avatar_inComponent B hp i) (avatar_inComponent B hp j)
      (hw i) (hw j) k hk
  calc
    _ = ∑ v : Fin 5 → Corner, ∑ i : Fin 5, ∑ j : Fin 5,
        if i < j then productWeight w v * c i j (v i) (v j) else 0 := by
      simp_rw [energy, avatar_fullVertex, Finset.mul_sum, mul_ite, mul_zero, c, f]
    _ = ∑ i : Fin 5, ∑ j : Fin 5,
        if i < j then ∑ v : Fin 5 → Corner, productWeight w v * c i j (v i) (v j) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i < j <;> simp [h]
    _ ≤ ∑ i : Fin 5, ∑ j : Fin 5,
        if i < j then old i j + (e i j + e j i) else 0 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases h : i < j
      · simpa only [h, ite_true] using hmarg i j h
      · simp [h]
    _ = _ := by
      have hsplit (i j : Fin 5) :
          (if i < j then old i j + (e i j + e j i) else 0) =
            (if i < j then old i j else 0) + (if i < j then e i j + e j i else 0) := by
        split <;> simp_all
      simp_rw [hsplit, Finset.sum_add_distrib, energy, old, f, e, sum_directedErrors]

private def powerIndices (m : ℕ) : Finset ℕ :=
  insert 1 ((Finset.range (m + 1)).filter (fun k => 2 ≤ k))

private theorem powerIndices_pos {m k : ℕ} (hk : k ∈ powerIndices m) : 1 ≤ k := by
  rcases Finset.mem_insert.mp hk with rfl | hk
  · exact le_rfl
  · exact le_trans (by decide) (Finset.mem_filter.mp hk).2

private theorem mixedPotential_as_sum (m : ℕ) (c : ℕ → ℕ) (u : ℝ) :
    mixedPotential m c u = ∑ k ∈ powerIndices m, (c k : ℝ) * directedPotential k u := by
  rw [powerIndices, Finset.sum_insert (by simp)]
  unfold mixedPotential
  congr 1
  · simp [directedPotential]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hn : k ≠ 1 := by
      have := (Finset.mem_filter.mp hk).2
      omega
    simp [directedPotential, hn]

private theorem energyError_as_sum (B : Block) (m : ℕ) (c : ℕ → ℕ) :
    B.energyError m c = ∑ k ∈ powerIndices m, (c k : ℝ) * totalError B k := by
  rw [powerIndices, Finset.sum_insert (by simp)]
  rfl

private theorem mixedEnergy_as_sum (m : ℕ) (c : ℕ → ℕ) (X : Config 5) :
    energy (mixedPotential m c) X =
      ∑ k ∈ powerIndices m, (c k : ℝ) * energy (directedPotential k) X := by
  let e (i j : Fin 5) (k : ℕ) :=
    if i < j then directedPotential k (chordSq (X i) (X j)) else 0
  calc
    _ = ∑ i : Fin 5, ∑ j : Fin 5, ∑ k ∈ powerIndices m, (c k : ℝ) * e i j k := by
      unfold energy
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i < j <;> simp [h, e, mixedPotential_as_sum]
    _ = ∑ i : Fin 5, ∑ k ∈ powerIndices m, ∑ j : Fin 5, (c k : ℝ) * e i j k := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k ∈ powerIndices m, ∑ i : Fin 5, ∑ j : Fin 5, (c k : ℝ) * e i j k :=
      Finset.sum_comm
    _ = _ := by simp_rw [energy, Finset.mul_sum, e]

/-- Theorem 8.1 follows from a hull approximation and the signed one-point estimate. -/
theorem energyBlockLowerBound_of_hull_and_replacement (hull : G5_1) (replaceOne : G5_2) :
    EnergyBlockLowerBound := by
  classical
  intro B m c p hB hp
  let F := mixedPotential m c
  have hex (i : Fin 5) := hull B hB i (avatar p i) (avatar_inComponent B hp i)
  let w (i : Fin 5) : Corner → ℝ := Classical.choose (hex i)
  have hw (i : Fin 5) : HullWeights B i (avatar p i) (w i) := Classical.choose_spec (hex i)
  have hnonneg (v : Fin 5 → Corner) : 0 ≤ productWeight w v :=
    Finset.prod_nonneg fun i _ => (hw i).1.1 (v i)
  have hmin (v : Fin 5 → Corner) :
      B.minVertexEnergy F ≤ energy F (avatar (B.vertex (fullVertex v))) := by
    unfold Block.minVertexEnergy
    exact Finset.inf'_le _ (Finset.mem_univ (fullVertex v))
  have havMin : B.minVertexEnergy F ≤
      ∑ v : Fin 5 → Corner, productWeight w v * energy F (avatar (B.vertex (fullVertex v))) := by
    calc
      _ = (∑ v : Fin 5 → Corner, productWeight w v) * B.minVertexEnergy F := by
        rw [sum_weights w (fun i => (hw i).1), one_mul]
      _ = ∑ v : Fin 5 → Corner, productWeight w v * B.minVertexEnergy F := by rw [Finset.sum_mul]
      _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hmin v) (hnonneg v)
  have havEnergy :
      (∑ v : Fin 5 → Corner, productWeight w v * energy F (avatar (B.vertex (fullVertex v)))) ≤
        energy F (avatar p) + B.energyError m c := by
    calc
      _ = ∑ v : Fin 5 → Corner, ∑ k ∈ powerIndices m,
          productWeight w v * ((c k : ℝ) * energy (directedPotential k)
            (avatar (B.vertex (fullVertex v)))) := by simp_rw [F, mixedEnergy_as_sum, Finset.mul_sum]
      _ = ∑ k ∈ powerIndices m, (c k : ℝ) *
          ∑ v : Fin 5 → Corner, productWeight w v *
            energy (directedPotential k) (avatar (B.vertex (fullVertex v))) := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum, mul_left_comm]
      _ ≤ ∑ k ∈ powerIndices m, (c k : ℝ) *
          (energy (directedPotential k) (avatar p) + totalError B k) :=
        Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
          (basisVertexAverage_le replaceOne B hB hp w hw k (powerIndices_pos hk)) (Nat.cast_nonneg _)
      _ = _ := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← mixedEnergy_as_sum, ← energyError_as_sum, F]
  exact sub_le_iff_le_add.mpr (havMin.trans havEnergy)


end FivePointEnergy.TaskStatements.G5

