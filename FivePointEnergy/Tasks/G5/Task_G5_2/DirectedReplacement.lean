module

public import FivePointEnergy.TaskStatements.G5
public import FivePointEnergy.Tasks.G5.Task_G5_2.JensenGap

/-! The one-sided energy replacement estimate, conditional on the two geometric inputs. -/

@[expose] public section

noncomputable section

open scoped BigOperators InnerProductSpace

namespace FivePointEnergy.Tasks.G5.Task_G5_2.DirectedReplacement

open FivePointEnergy FivePointEnergy.Contracts FivePointEnergy.TaskStatements.G5

private theorem corner_mem (B : Block) (hB : B.admissible) (i : Fin 5) (a : Corner) :
    InComponent B i (B.sphereCorner i a) := by
  induction i using Fin.lastCases with
  | last => simp only [InComponent, Block.sphereCorner, Fin.lastCases_last]
  | cast j =>
    simp only [InComponent, Block.sphereCorner, Fin.lastCases_castSucc]
    refine ⟨B.corner j a, ?_, rfl⟩
    intro d
    change B.lower j d ≤ (if a d then B.upper j d else B.lower j d) ∧
      (if a d then B.upper j d else B.lower j d) ≤ B.upper j d
    cases a d <;> simp [hB.1 j d]

private theorem pointmass (B : Block) (i : Fin 5) (a : Corner) (hn : 0 ≤ B.delta i) :
    HullWeights B i (B.sphereCorner i a) (fun b => if b = a then 1 else 0) := by
  classical
  have hpoint : weightedCorner B i (fun b => if b = a then 1 else 0) =
      (B.sphereCorner i a : E3) := by
    simp [weightedCorner]
  refine ⟨⟨fun b => ?_, by simp⟩, ?_⟩
  · change 0 ≤ (if b = a then (1 : ℝ) else 0)
    split <;> norm_num
  · simpa [hpoint]

private def base (x : E3) (z : UnitSphere) : ℝ := 2 + 2 * ⟪x, (z : E3)⟫_ℝ

private theorem base_eq (v z : UnitSphere) :
    base (v : E3) z = 4 - chordSq v z := by
  simp only [base, chordSq, dist_eq_norm, norm_sub_sq_real, SphericalGeometry.sphere_norm]
  ring

private theorem base_nonneg (v z : UnitSphere) : 0 ≤ base (v : E3) z := by
  rw [base_eq]
  exact sub_nonneg.mpr (chordSq_le_four v z)

private theorem abs_base_sub_le (x y : E3) (z : UnitSphere) :
    |base x z - base y z| ≤ 2 * ‖x - y‖ := by
  have e : base x z - base y z = 2 * ⟪x - y, (z : E3)⟫_ℝ := by
    simp only [base, inner_sub_left]
    ring
  rw [e, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  gcongr
  simpa only [SphericalGeometry.sphere_norm, mul_one] using
    abs_real_inner_le_norm (x - y) (z : E3)

private theorem chord_le_diameter (B : Block) (i : Fin 5) (a b : Corner) :
    chordSq (B.sphereCorner i a) (B.sphereCorner i b) ≤ B.diameterSq i := by
  unfold Block.diameterSq maxOver
  exact Finset.le_sup' (fun p : Corner × Corner =>
    chordSq (B.sphereCorner i p.1) (B.sphereCorner i p.2)) (Finset.mem_univ (a, b))

/-- Given the geometric statements, the scalar Jensen and displacement bounds
compose into the exact directed-error statement of the blueprint. -/
theorem proof (h1 : G5_1) (h4 : G5_4) : G5_2 := by
  classical
  intro B hB i v hv w hw j z hij hz k hk
  rcases hw with ⟨⟨hw0, hw1⟩, hwδ⟩
  by_cases hi : i = Fin.last 4
  · subst i
    have hv' : v = northPole := by simpa only [InComponent, Fin.lastCases_last] using hv
    subst v
    simp only [Block.directedError, true_or, ite_true, Block.sphereCorner,
      Fin.lastCases_last, ← Finset.sum_mul, hw1, one_mul, sub_self, le_refl]
  let x : Corner → ℝ := fun a => base (B.sphereCorner i a : E3) z
  let u : ℝ := ∑ a, w a * x a
  let y : ℝ := base (v : E3) z
  let T : ℝ := 2 + 2 * B.dotBound i j
  have hmean : base (weightedCorner B i w) z = u := by
    dsimp only [u, x, base, weightedCorner]
    rw [sum_inner]
    simp only [real_inner_smul_left]
    calc
      2 + 2 * (∑ a, w a * ⟪(B.sphereCorner i a : E3), (z : E3)⟫_ℝ) =
          (∑ a, w a * 2) + 2 * (∑ a, w a * ⟪(B.sphereCorner i a : E3), (z : E3)⟫_ℝ) := by
        rw [← Finset.sum_mul, hw1, one_mul]
      _ = _ := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro a _
        ring
  have hmove : |u - y| ≤ 2 * B.delta i := by
    rw [← hmean]
    have h := abs_base_sub_le (weightedCorner B i w) (v : E3) z
    rw [norm_sub_rev] at h
    exact h.trans (mul_le_mul_of_nonneg_left hwδ (by norm_num))
  have hx0 : ∀ a, 0 ≤ x a := fun a => base_nonneg _ _
  have hy0 : 0 ≤ y := base_nonneg _ _
  obtain ⟨wz, hwz⟩ := h1 B hB j z hz
  have hdot (p : UnitSphere) (hp : InComponent B i p) (wp : Corner → ℝ)
      (hwp : HullWeights B i p wp) : base (p : E3) z ≤ T := by
    have h := h4.dot_le B hB i j p z wp wz hp hz hwp hwz 1 1
      (by norm_num) (by norm_num)
    simp only [one_smul, add_sub_cancel] at h
    unfold T base
    linarith
  have hxT : ∀ a, x a ≤ T := fun a =>
    hdot _ (corner_mem B hB i a) _ (pointmass B i a ((norm_nonneg _).trans hwδ))
  have hyT : y ≤ T := hdot v hv w ⟨⟨hw0, hw1⟩, hwδ⟩
  have hu0 : 0 ≤ u := Finset.sum_nonneg fun a _ => mul_nonneg (hw0 a) (hx0 a)
  have huT : u ≤ T := calc
    _ ≤ ∑ a, w a * T := Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hxT a) (hw0 a)
    _ = T := by rw [← Finset.sum_mul, hw1, one_mul]
  have hT0 : 0 ≤ T := hy0.trans hyT
  by_cases hk1 : k = 1
  · subst k
    simp only [Block.directedError, hi, hij, or_self, ite_false, ite_true,
      directedPotential, G, pow_one, ← base_eq]
    change (∑ a, w a * -x a) - -y ≤ 2 * B.delta i
    simp only [mul_neg, Finset.sum_neg_distrib]
    change -u - -y ≤ 2 * B.delta i
    calc
      -u - -y = -(u - y) := by ring
      _ ≤ _ := (neg_le_abs (u - y)).trans hmove
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 2 := ⟨k - 2, by omega⟩
  have hk' : n + 2 ≠ 1 := by omega
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
  obtain ⟨b, _, hb⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  have hl (c : Corner) : x a ≤ x c := ha c (Finset.mem_univ _)
  have hh (c : Corner) : x c ≤ x b := hb c (Finset.mem_univ _)
  have hspan : (x b - x a) ^ 2 ≤ 4 * B.diameterSq i := by
    have h := abs_base_sub_le (B.sphereCorner i b : E3) (B.sphereCorner i a : E3) z
    change |x b - x a| ≤ 2 * ‖(B.sphereCorner i b : E3) - (B.sphereCorner i a : E3)‖ at h
    rw [abs_of_nonneg (sub_nonneg.mpr (hl b))] at h
    have hsq := pow_le_pow_left₀ (sub_nonneg.mpr (hl b)) h 2
    have hd := chord_le_diameter B i b a
    rw [chordSq, dist_eq_norm] at hd
    nlinarith only [hsq, hd]
  have hgap := (JensenGap.jensenGap_bounds w x (x a) (x b) n (hx0 a) (hl b)
    hw0 hw1 (fun c => ⟨hl c, hh c⟩)).2
  change (∑ a, w a * x a ^ (n + 2)) - u ^ (n + 2) ≤
    ((n + 2 : ℝ) * (n + 1) / 8) * x b ^ n * (x b - x a) ^ 2 at hgap
  have hd0 : 0 ≤ B.diameterSq i := (chordSq_nonneg _ _).trans (chord_le_diameter B i a b)
  have hgap' : (∑ a, w a * x a ^ (n + 2)) - u ^ (n + 2) ≤
      ((n + 2 : ℝ) * (n + 1) / 2) * T ^ n * B.diameterSq i := by
    refine hgap.trans ?_
    calc
      _ ≤ ((n + 2 : ℝ) * (n + 1) / 8) * T ^ n * (4 * B.diameterSq i) := by
        have hb0 := hx0 b
        have hbT := hxT b
        gcongr
      _ = _ := by ring
  have hdispl : u ^ (n + 2) - y ^ (n + 2) ≤ 2 * (n + 2 : ℝ) * T ^ (n + 1) * B.delta i := by
    have h := abs_pow_sub_pow_le (a := u) (b := y) (n := n + 2)
    rw [abs_of_nonneg hu0, abs_of_nonneg hy0,
      show n + 2 - 1 = n + 1 by omega] at h
    calc
      _ ≤ |u ^ (n + 2) - y ^ (n + 2)| := le_abs_self _
      _ ≤ _ := h
      _ ≤ (2 * B.delta i) * ((n + 2 : ℕ) : ℝ) * T ^ (n + 1) := by
        have hmax := max_le huT hyT
        have hmax0 : 0 ≤ max u y := hu0.trans (le_max_left _ _)
        have hδ0 := (norm_nonneg _).trans hwδ
        gcongr
      _ = _ := by push_cast; ring
  simp only [Block.directedError, hi, hij, or_self, ite_false, hk', directedPotential,
    G, ← base_eq, show n + 2 - 2 = n by omega, show n + 2 - 1 = n + 1 by omega, Nat.cast_add,
    Nat.cast_one, Nat.cast_ofNat]
  change (∑ a, w a * x a ^ (n + 2)) - y ^ (n + 2) ≤
    ((n + 2 : ℝ) * (n + 1) / 2) * T ^ n * B.diameterSq i +
      2 * (n + 2 : ℝ) * T ^ (n + 1) * B.delta i
  linarith only [hgap', hdispl]

end FivePointEnergy.Tasks.G5.Task_G5_2.DirectedReplacement
