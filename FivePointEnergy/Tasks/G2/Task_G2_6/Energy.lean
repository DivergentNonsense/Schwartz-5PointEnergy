module

public import FivePointEnergy.TaskStatements.Numerics.G2
public import FivePointEnergy.Tasks.G2.Task_G2_1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # G2-6: the seventh-derivative bound of the whole energy (Schwartz v4, §5.5, Lemma 5.6)

`energy_of_pairs` derives the `energy` field of `G2_6` from its `pairs` field.

* By G2-1, `localEnergy a` is the rational pair formula: four north-pole terms and six pair
  terms, each `a.potential (4 - base) = Σ_k c_k base^k` with `k ∈ usedExponents`.
* Each term is `northPower k` or `pairPower k` composed with a coordinate selection
  `Coordinates →L Coord n`. By `ContinuousLinearMap.iteratedFDeriv_comp_right`, a seventh mixed
  partial of such a term vanishes unless the term uses the first differentiated coordinate,
  and otherwise it is a mixed partial of the base power.
* Every coordinate is used by exactly four terms: the north term and the three pair terms of
  its point. Hence `|∂_I E| ≤ 4 Σ_k |c_k| M_k`.
* The scaled bounds of `pairs` give `≤ 1/2`, `≤ 13`, `≤ 1/2` and `≤ 37643 + 81/64` for
  `G₄`, `G₅♭`, `G₆` and `G₁₀♯/32`, all below `37664`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FivePointEnergy.Tasks.G2.Task_G2_6.Energy

open FivePointEnergy.TaskStatements.G2 FivePointEnergy.TaskStatements.Numerics.G2

/-! ### The potentials as polynomials in the base -/

/-- `a.potential (4 - x) = Σ_{k ∈ usedExponents} coeff a k * x ^ k`. -/
def coeff : LocalPotential → ℕ → ℝ
  | .g4, k => if k = 4 then 1 else 0
  | .g5Flat, k => if k = 5 then 1 else if k = 1 then -25 else 0
  | .g6, k => if k = 6 then 1 else 0
  | .scaledG10Sharp, k =>
    if k = 10 then 1 / 32 else if k = 5 then 13 / 32 else if k = 2 then 68 / 32 else 0

theorem potential_sub (a : LocalPotential) (x : ℝ) :
    a.potential (4 - x) = ∑ k ∈ usedExponents, coeff a k * x ^ k := by
  cases a <;>
    simp [LocalPotential.potential, Contracts.Auxiliary.potential, G, coeff, usedExponents] <;>
    ring

/-! ### Coordinate selections -/

/-- The coordinate of `q` that feeds the plane coordinate `(i, d)` of `fromCoordinates q`. -/
def src (i : Fin 4) (d : Fin 2) : Option (Fin 7) :=
  (![![some 0, none], ![some 1, some 2], ![some 3, some 4], ![some 5, some 6]] :
    Fin 4 → Fin 2 → Option (Fin 7)) i d

def pick (q : Coordinates) : Option (Fin 7) → ℝ
  | some m => q m
  | none => 0

theorem fromCoordinates_apply (q : Coordinates) (i : Fin 4) (d : Fin 2) :
    fromCoordinates q i d = pick q (src i d) := by
  fin_cases i <;> fin_cases d <;> simp [fromCoordinates, src, pick, plane]

def selLinear {n : ℕ} (sel : Fin n → Option (Fin 7)) : Coordinates →ₗ[ℝ] Coord n where
  toFun q := WithLp.toLp 2 fun r => pick q (sel r)
  map_add' x y := by
    ext r
    cases hs : sel r <;> simp [pick, hs]
  map_smul' c x := by
    ext r
    cases hs : sel r <;> simp [pick, hs]

/-- The linear map reading the selected coordinates. -/
def selMap {n : ℕ} (sel : Fin n → Option (Fin 7)) : Coordinates →L[ℝ] Coord n :=
  LinearMap.toContinuousLinearMap (selLinear sel)

theorem selMap_apply {n : ℕ} (sel : Fin n → Option (Fin 7)) (q : Coordinates) (r : Fin n) :
    selMap sel q r = pick q (sel r) := rfl

theorem selMap_coordDirection_some {n : ℕ} {sel : Fin n → Option (Fin 7)} {m : Fin 7}
    {r : Fin n} (hr : sel r = some m) (huniq : ∀ r', sel r' = some m → r' = r) :
    selMap sel (coordDirection m) = coordDirection r := by
  ext r'
  rw [selMap_apply]
  by_cases h : r' = r
  · subst h
    simp [hr, pick, coordDirection]
  · cases hs : sel r' with
    | none => simp [pick, coordDirection, h]
    | some m' =>
      have hm : m' ≠ m := fun e => h (huniq r' (by rw [hs, e]))
      simp [pick, coordDirection, hm, h]

theorem selMap_coordDirection_none {n : ℕ} {sel : Fin n → Option (Fin 7)} {m : Fin 7}
    (h : ∀ r, sel r ≠ some m) : selMap sel (coordDirection m) = 0 := by
  ext r
  rw [selMap_apply]
  cases hs : sel r with
  | none => simp [pick]
  | some m' =>
    have hm : m' ≠ m := fun e => h r (by rw [hs, e])
    simp [pick, coordDirection, hm]

/-- A seventh mixed partial of a selected term vanishes unless the term uses the first
differentiated coordinate, and otherwise obeys the bound of the base function. -/
theorem abs_mixedPartial_comp_le {n : ℕ} {f : Coord n → ℝ} (hf : ContDiff ℝ ⊤ f)
    {sel : Fin n → Option (Fin 7)} (hinj : ∀ r r' m, sel r = some m → sel r' = some m → r = r')
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ (J : Fin 7 → Fin n) x, |mixedPartial J f x| ≤ M)
    (I : Fin 7 → Fin 7) (q : Coordinates) :
    |mixedPartial I (f ∘ selMap sel) q| ≤ if ∃ r, sel r = some (I 0) then M else 0 := by
  unfold mixedPartial
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right (selMap sel) hf q le_top,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  by_cases hall : ∀ t, ∃ r, sel r = some (I t)
  · choose r hr using hall
    have hdir : (fun t => selMap sel (coordDirection (I t))) = fun t => coordDirection (r t) :=
      funext fun t => selMap_coordDirection_some (hr t) fun r' h' => hinj r' (r t) _ h' (hr t)
    rw [hdir, ite_eq_left ⟨r 0, hr 0⟩]
    exact hM r (selMap sel q)
  · simp only [not_forall, not_exists] at hall
    obtain ⟨t, ht⟩ := hall
    rw [ContinuousMultilinearMap.map_coord_zero _ t (selMap_coordDirection_none ht), abs_zero]
    split_ifs <;> simp [hM0]

/-! ### The ten terms of the energy -/

def northSel (i : Fin 4) : Fin 2 → Option (Fin 7) := src i

def pairSel (i j : Fin 4) : Fin 4 → Option (Fin 7) := ![src i 0, src i 1, src j 0, src j 1]

theorem northSel_inj : ∀ (i : Fin 4) (r r' : Fin 2) (m : Fin 7),
    northSel i r = some m → northSel i r' = some m → r = r' := by
  decide

theorem pairSel_inj : ∀ (i j : Fin 4), i < j → ∀ (r r' : Fin 4) (m : Fin 7),
    pairSel i j r = some m → pairSel i j r' = some m → r = r' := by
  decide

/-- Every coordinate is used by exactly four of the ten terms. -/
theorem uses_count : ∀ m : Fin 7,
    (∑ i : Fin 4, if ∃ r, northSel i r = some m then 1 else 0) +
      (∑ i : Fin 4, ∑ j : Fin 4, if i < j ∧ ∃ r, pairSel i j r = some m then 1 else 0) = 4 := by
  decide

theorem contDiff_coord {n : ℕ} (j : Fin n) : ContDiff ℝ ⊤ (fun y : Coord n => y j) := by
  have := (EuclideanSpace.proj j : Coord n →L[ℝ] ℝ).contDiff (n := ⊤)
  simpa [EuclideanSpace.coe_proj] using this

theorem contDiff_northPower (k : ℕ) : ContDiff ℝ ⊤ (northPower k) := by
  unfold northPower northBase
  exact (((contDiff_const).mul (((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2))).div
    ((contDiff_const.add ((contDiff_coord 0).pow 2)).add ((contDiff_coord 1).pow 2))
    (fun y => by positivity)).pow k

theorem contDiff_pairPower (k : ℕ) : ContDiff ℝ ⊤ (pairPower k) := by
  have hN : ContDiff ℝ ⊤ (fun y : Coord 4 =>
      1 + 2 * y 0 * y 2 + 2 * y 1 * y 3 + (y 0 ^ 2 + y 1 ^ 2) * (y 2 ^ 2 + y 3 ^ 2)) := by
    refine ((contDiff_const.add ((contDiff_const.mul (contDiff_coord 0)).mul (contDiff_coord 2))).add
      ((contDiff_const.mul (contDiff_coord 1)).mul (contDiff_coord 3))).add ?_
    exact (((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2)).mul
      (((contDiff_coord 2).pow 2).add ((contDiff_coord 3).pow 2))
  have hD : ∀ (a b : Fin 4), ContDiff ℝ ⊤ (fun y : Coord 4 => 1 + y a ^ 2 + y b ^ 2) :=
    fun a b => (contDiff_const.add ((contDiff_coord a).pow 2)).add ((contDiff_coord b).pow 2)
  unfold pairPower pairBase
  exact ((contDiff_const.mul hN).div ((hD 0 1).mul (hD 2 3)) (fun y => by positivity)).pow k

theorem northPower_sel (k : ℕ) (i : Fin 4) (q : Coordinates) :
    (northPower k ∘ selMap (northSel i)) q =
      northBase (fromCoordinates q i 0) (fromCoordinates q i 1) ^ k := by
  simp [northPower, selMap_apply, northSel, fromCoordinates_apply]

theorem pairPower_sel (k : ℕ) (i j : Fin 4) (q : Coordinates) :
    (pairPower k ∘ selMap (pairSel i j)) q =
      pairBase (fromCoordinates q i 0) (fromCoordinates q i 1)
        (fromCoordinates q j 0) (fromCoordinates q j 1) ^ k := by
  simp [pairPower, selMap_apply, pairSel, fromCoordinates_apply]

/-- The energy as a combination of the selected base powers. -/
def termSum (k : ℕ) (q : Coordinates) : ℝ :=
  (∑ i : Fin 4, (northPower k ∘ selMap (northSel i)) q) +
    ∑ i : Fin 4, ∑ j : Fin 4, if i < j then (pairPower k ∘ selMap (pairSel i j)) q else 0

theorem localEnergy_eq (a : LocalPotential) :
    localEnergy a = fun q => ∑ k ∈ usedExponents, coeff a k * termSum k q := by
  funext q
  rw [Task_G2_1.localEnergy_eq_rationalEnergy]
  unfold rationalEnergy termSum
  simp only [potential_sub, northPower_sel, pairPower_sel, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
  · conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp

/-! ### Linearity of mixed partials -/

theorem mixedPartial_sum {ι : Type*} (u : Finset ι) {g : ι → Coordinates → ℝ}
    (hg : ∀ s ∈ u, ContDiff ℝ ⊤ (g s)) (I : Fin 7 → Fin 7) (q : Coordinates) :
    mixedPartial I (fun x => ∑ s ∈ u, g s x) q = ∑ s ∈ u, mixedPartial I (g s) q := by
  unfold mixedPartial
  rw [iteratedFDeriv_fun_sum_apply fun s hs => ((hg s hs).contDiffAt).of_le le_top]
  simp

theorem mixedPartial_const_mul (c : ℝ) {g : Coordinates → ℝ} (hg : ContDiff ℝ ⊤ g)
    (I : Fin 7 → Fin 7) (q : Coordinates) :
    mixedPartial I (fun x => c * g x) q = c * mixedPartial I g q := by
  unfold mixedPartial
  have h := iteratedFDeriv_const_smul_apply' (a := c) (i := 7) ((hg.contDiffAt).of_le le_top)
    (x := q)
  simp only [smul_eq_mul] at h
  rw [h]
  rfl

theorem mixedPartial_add {g h : Coordinates → ℝ} (hg : ContDiff ℝ ⊤ g) (hh : ContDiff ℝ ⊤ h)
    (I : Fin 7 → Fin 7) (q : Coordinates) :
    mixedPartial I (fun x => g x + h x) q = mixedPartial I g q + mixedPartial I h q := by
  unfold mixedPartial
  have hfun : (fun x => g x + h x) = g + h := rfl
  rw [hfun, iteratedFDeriv_add_apply ((hg.contDiffAt).of_le le_top) ((hh.contDiffAt).of_le le_top)]
  rfl

theorem contDiff_north_term (k : ℕ) (i : Fin 4) :
    ContDiff ℝ ⊤ (northPower k ∘ selMap (northSel i)) :=
  (contDiff_northPower k).comp (selMap _).contDiff

theorem contDiff_pair_term (k : ℕ) (i j : Fin 4) :
    ContDiff ℝ ⊤ (fun q => if i < j then (pairPower k ∘ selMap (pairSel i j)) q else 0) := by
  split_ifs
  · exact (contDiff_pairPower k).comp (selMap _).contDiff
  · exact contDiff_const

theorem contDiff_termSum (k : ℕ) : ContDiff ℝ ⊤ (termSum k) := by
  unfold termSum
  exact (ContDiff.sum fun i _ => contDiff_north_term k i).add
    (ContDiff.sum fun i _ => ContDiff.sum fun j _ => contDiff_pair_term k i j)

/-! ### The bound on the whole energy -/

/-- One base power summed over the ten terms: only the four terms using `I 0` contribute. -/
theorem abs_mixedPartial_termSum_le (k : ℕ) {M : ℝ} (hM0 : 0 ≤ M)
    (hpair : ∀ (J : Fin 7 → Fin 4) (y : Coord 4), |mixedPartial J (pairPower k) y| ≤ M)
    (hnorth : ∀ (J : Fin 7 → Fin 2) (y : Coord 2), |mixedPartial J (northPower k) y| ≤ M)
    (I : Fin 7 → Fin 7) (q : Coordinates) :
    |mixedPartial I (termSum k) q| ≤ 4 * M := by
  have hsplit : mixedPartial I (termSum k) q =
      (∑ i : Fin 4, mixedPartial I (northPower k ∘ selMap (northSel i)) q) +
        ∑ i : Fin 4, ∑ j : Fin 4,
          mixedPartial I (fun q => if i < j then (pairPower k ∘ selMap (pairSel i j)) q else 0) q := by
    unfold termSum
    rw [mixedPartial_add (ContDiff.sum fun i _ => contDiff_north_term k i)
      (ContDiff.sum fun i _ => ContDiff.sum fun j _ => contDiff_pair_term k i j),
      mixedPartial_sum _ (fun i _ => contDiff_north_term k i),
      mixedPartial_sum _ (fun i _ => ContDiff.sum fun j _ => contDiff_pair_term k i j)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact mixedPartial_sum _ (fun j _ => contDiff_pair_term k i j) I q
  have hnorth' : ∀ i : Fin 4, |mixedPartial I (northPower k ∘ selMap (northSel i)) q| ≤
      M * (if ∃ r, northSel i r = some (I 0) then 1 else 0) := by
    intro i
    refine (abs_mixedPartial_comp_le (contDiff_northPower k) (northSel_inj i) hM0 hnorth I q).trans ?_
    split_ifs <;> simp
  have hpair' : ∀ i j : Fin 4,
      |mixedPartial I (fun q => if i < j then (pairPower k ∘ selMap (pairSel i j)) q else 0) q| ≤
        M * (if i < j ∧ ∃ r, pairSel i j r = some (I 0) then 1 else 0) := by
    intro i j
    by_cases hij : i < j
    · simp only [hij, ite_true, true_and]
      refine (abs_mixedPartial_comp_le (contDiff_pairPower k) (pairSel_inj i j hij) hM0 hpair I
        q).trans ?_
      split_ifs <;> simp
    · simp only [hij, ite_false, false_and, mul_zero]
      have hz : mixedPartial I (fun _ : Coordinates => (0 : ℝ)) q = 0 := by
        unfold mixedPartial
        simp
      rw [hz, abs_zero]
  rw [hsplit]
  calc |(∑ i : Fin 4, mixedPartial I (northPower k ∘ selMap (northSel i)) q) +
        ∑ i : Fin 4, ∑ j : Fin 4,
          mixedPartial I (fun q => if i < j then (pairPower k ∘ selMap (pairSel i j)) q else 0) q|
      ≤ (∑ i : Fin 4, |mixedPartial I (northPower k ∘ selMap (northSel i)) q|) +
        ∑ i : Fin 4, ∑ j : Fin 4,
          |mixedPartial I (fun q => if i < j then (pairPower k ∘ selMap (pairSel i j)) q else 0) q| := by
        refine (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) ?_)
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ (∑ i : Fin 4, M * (if ∃ r, northSel i r = some (I 0) then 1 else 0)) +
        ∑ i : Fin 4, ∑ j : Fin 4, M * (if i < j ∧ ∃ r, pairSel i j r = some (I 0) then 1 else 0) :=
        add_le_add (Finset.sum_le_sum fun i _ => hnorth' i)
          (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair' i j)
    _ = M * ((∑ i : Fin 4, if ∃ r, northSel i r = some (I 0) then (1 : ℝ) else 0) +
        ∑ i : Fin 4, ∑ j : Fin 4, if i < j ∧ ∃ r, pairSel i j r = some (I 0) then (1 : ℝ) else 0) := by
        simp only [Finset.mul_sum, mul_add]
    _ = 4 * M := by
        have h := uses_count (I 0)
        have hcast : ((∑ i : Fin 4, if ∃ r, northSel i r = some (I 0) then (1 : ℝ) else 0) +
            ∑ i : Fin 4, ∑ j : Fin 4,
              if i < j ∧ ∃ r, pairSel i j r = some (I 0) then (1 : ℝ) else 0) = 4 := by
          exact_mod_cast h
        rw [hcast]
        ring

/-- The `energy` field of `G2_6` from its `pairs` field. -/
theorem energy_of_pairs (h : ∀ k ∈ usedExponents, PowerBound k) :
    ∀ a : LocalPotential, ∃ M : ℝ, 0 ≤ M ∧ taylorScale ^ 4 * M / 24 < 37664 ∧
      ∀ (I : Fin 7 → Fin 7) (q : Coordinates), q ∈ localCube →
        |mixedPartial I (localEnergy a) q| ≤ M := by
  have h' : ∀ k, ∃ M : ℝ, 0 ≤ M ∧ (k ∈ usedExponents →
      (∀ (J : Fin 7 → Fin 4) (y : Coord 4), |mixedPartial J (pairPower k) y| ≤ M) ∧
      (∀ (J : Fin 7 → Fin 2) (y : Coord 2), |mixedPartial J (northPower k) y| ≤ M) ∧
      (if k = 10 then taylorScale ^ 4 * (4 * M) / 24 / 32 ≤ 37643
        else taylorScale ^ 4 * (4 * M) / 24 ≤ 1 / 2)) := by
    intro k
    by_cases hk : k ∈ usedExponents
    · obtain ⟨M, hM0, hp, hn, hs⟩ := h k hk
      exact ⟨M, hM0, fun _ => ⟨hp, hn, hs⟩⟩
    · exact ⟨0, le_rfl, fun hk' => (hk hk').elim⟩
  choose M hM0 hM using h'
  have ht : 0 < taylorScale ^ 4 := by unfold taylorScale; positivity
  intro a
  refine ⟨4 * ∑ k ∈ usedExponents, |coeff a k| * M k, ?_, ?_, ?_⟩
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (hM0 k))
  · have m1 := hM 1 (by decide)
    have m2 := hM 2 (by decide)
    have m4 := hM 4 (by decide)
    have m5 := hM 5 (by decide)
    have m6 := hM 6 (by decide)
    have m10 := hM 10 (by decide)
    simp only [show (1 : ℕ) ≠ 10 by decide, show (2 : ℕ) ≠ 10 by decide,
      show (4 : ℕ) ≠ 10 by decide, show (5 : ℕ) ≠ 10 by decide, show (6 : ℕ) ≠ 10 by decide,
      ite_true, ite_false] at m1 m2 m4 m5 m6 m10
    cases a <;>
      simp [coeff, usedExponents, Finset.sum_insert] <;>
      nlinarith [m1.2.2, m2.2.2, m4.2.2, m5.2.2, m6.2.2, m10.2.2, hM0 1, hM0 2, hM0 4, hM0 5,
        hM0 6, hM0 10]
  · intro I q _
    rw [localEnergy_eq, mixedPartial_sum _ fun k _ =>
      contDiff_const.mul (contDiff_termSum k)]
    calc |∑ k ∈ usedExponents, mixedPartial I (fun x => coeff a k * termSum k x) q|
        ≤ ∑ k ∈ usedExponents, |mixedPartial I (fun x => coeff a k * termSum k x) q| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ usedExponents, |coeff a k| * (4 * M k) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [mixedPartial_const_mul _ (contDiff_termSum k), abs_mul]
          obtain ⟨hp, hn, -⟩ := hM k hk
          exact mul_le_mul_of_nonneg_left
            (abs_mixedPartial_termSum_le k (hM0 k) hp hn I q) (abs_nonneg _)
      _ = 4 * ∑ k ∈ usedExponents, |coeff a k| * M k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring

end FivePointEnergy.Tasks.G2.Task_G2_6.Energy
