module

public import FivePointEnergy.Tasks.G4.Task_G4_4.CentralExponent
public import FivePointEnergy.Tasks.G4.Task_G4_8
import FivePointEnergy.Shared.PowerLogBounds
import FivePointEnergy.Tasks.G4.Task_G4_5_Core

/-! Exponent-15 face transfer on four closed off-diagonal rectangles from the
densest part of the accepted upper-exponent certificate. All four use the same
rational power and logarithm checks. -/

@[expose] public section

noncomputable section

namespace FivePointEnergy.Tasks.G4.Task_G4_4.RegionalExponent

open FivePointEnergy.TaskStatements.G4
open FivePointEnergy.TaskStatements.Numerics.G4 (Exponent15)
open ExponentFaces

/-- Lower-left endpoints in units of 1/64. Each cell has side 1/64. -/
def origin : Fin 4 → ℚ × ℚ := ![(54,56), (55,56), (54,57), (53,57)]

def xLo (r : Fin 4) : ℚ := (origin r).1 / 64
def xHi (r : Fin 4) : ℚ := ((origin r).1 + 1) / 64
def yLo (r : Fin 4) : ℚ := (origin r).2 / 64
def yHi (r : Fin 4) : ℚ := ((origin r).2 + 1) / 64

private def cross (x y : ℚ) := 2 * ((1+x^2)*(1+y^2)/(4*(x^2+y^2)))
private def pole (x : ℚ) := 2 * ((1+x^2)/4)
private def opp (x : ℚ) := 2 * ((1+x^2)^2/(16*x^2))

private def bases (r : Fin 4) : Fin 7 → ℚ × ℚ :=
  ![(cross (xHi r) (yHi r), cross (xLo r) (yLo r)),
    (pole (xLo r), pole (xHi r)), (pole (yLo r), pole (yHi r)),
    (opp (xHi r), opp (xLo r)), (opp (yHi r), opp (yLo r)), (2/3,2/3), (1/2,1/2)]

private theorem coords (r : Fin 4) :
    (43/64 : ℚ) ≤ xLo r ∧ xHi r ≤ 1 ∧ (43/64 : ℚ) ≤ yLo r ∧ yHi r ≤ 1 := by
  fin_cases r <;> decide +kernel

private theorem cross_anti {x X y Y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxX : x ≤ X) (hyY : y ≤ Y) (hX : X ≤ 1) (hY : Y ≤ 1) :
    crossBase X Y ≤ crossBase x y := by
  calc
    crossBase X Y ≤ crossBase x Y :=
      Task_G4_8.crossBase_antitone_left hx hxX (hy.le.trans hyY) hY
    _ = crossBase Y x := Task_G4_1.crossBase_comm _ _
    _ ≤ crossBase y x := Task_G4_8.crossBase_antitone_left hy hyY hx.le (hxX.trans hX)
    _ = crossBase x y := Task_G4_1.crossBase_comm _ _

private theorem base_mem (r : Fin 4) {x y : ℝ}
    (hx : x ∈ Set.Icc (xLo r : ℝ) (xHi r : ℝ)) (hy : y ∈ Set.Icc (yLo r : ℝ) (yHi r : ℝ))
    (k : Fin 7) : base x y k ∈ Set.Icc ((bases r k).1 : ℝ) ((bases r k).2 : ℝ) := by
  obtain ⟨ax, bx, ay, by'⟩ := coords r
  have hxl : 0 < (xLo r : ℝ) := Rat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) ax)
  have hyl : 0 < (yLo r : ℝ) := Rat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) ay)
  have hxh : (xHi r : ℝ) ≤ 1 := by exact_mod_cast bx
  have hyh : (yHi r : ℝ) ≤ 1 := by exact_mod_cast by'
  have hcross := And.intro (cross_anti (hxl.trans_le hx.1) (hyl.trans_le hy.1) hx.2 hy.2 hxh hyh)
    (cross_anti hxl hyl hx.1 hy.1 (hx.2.trans hxh) (hy.2.trans hyh))
  have xPole := And.intro (Task_G4_5.poleBase_mono hxl hx.1)
    (Task_G4_5.poleBase_mono (hxl.trans_le hx.1) hx.2)
  have yPole := And.intro (Task_G4_5.poleBase_mono hyl hy.1)
    (Task_G4_5.poleBase_mono (hyl.trans_le hy.1) hy.2)
  have xOpp := And.intro (Task_G4_5.oppositeBase_antitone (hxl.trans_le hx.1) hx.2 hxh)
    (Task_G4_5.oppositeBase_antitone hxl hx.1 (hx.2.trans hxh))
  have yOpp := And.intro (Task_G4_5.oppositeBase_antitone (hyl.trans_le hy.1) hy.2 hyh)
    (Task_G4_5.oppositeBase_antitone hyl hy.1 (hy.2.trans hyh))
  fin_cases k <;> norm_num [base, bases, cross, pole, opp, Set.mem_Icc] <;>
    first | exact hcross | exact xPole | exact yPole | exact xOpp | exact yOpp

/-- A rational lower approximation to a^(n/4), at precision 10^-5.
The trusted checks below verify the computed enclosures by raising to the fourth power. -/
private def lowerPower (a : ℚ) (n : ℕ) : ℚ :=
  (Nat.sqrt (Nat.sqrt (a^n * (100000:ℚ)^4).floor.toNat) : ℚ) / 100000

private def powers (r i : Fin 4) (k : Fin 7) : ℚ × ℚ :=
  let (a,b) := bases r k
  let n := 26+i.val
  (min (lowerPower a n) (lowerPower a (n+1)),
   max (lowerPower b n) (lowerPower b (n+1)) + 1/100000)

private def logs (r : Fin 4) (k : Fin 7) : ℚ × ℚ :=
  let (a,b) := bases r k
  (logPartialSum a 4 - logRemainderBound a 4, logPartialSum b 4 + logRemainderBound b 4)

private def low (r i : Fin 4) (k : Fin 7) : ℚ :=
  min ((powers r i k).1 * (logs r k).1) ((powers r i k).2 * (logs r k).1)

private def high (r i : Fin 4) (k : Fin 7) : ℚ :=
  max ((powers r i k).1 * (logs r k).2) ((powers r i k).2 * (logs r k).2)

private theorem checked_powers : ∀ r i : Fin 4, ∀ k : Fin 7,
    rpowRectangleCheck (bases r k).1 (bases r k).2 (26+i.val) 4 (27+i.val) 4
      (powers r i k).1 (powers r i k).2 = true := by decide +kernel

private theorem checked_logs : ∀ r : Fin 4, ∀ k : Fin 7,
    logRectangleCheck (bases r k).1 (bases r k).2 4 (logs r k).1 (logs r k).2 = true := by decide +kernel

private theorem checked_sums : ∀ r i : Fin 4,
    4 * high r i 0 + 2 * high r i 1 + 2 * high r i 2 + high r i 3 + high r i 4
      - 3 * low r i 5 - low r i 6 < 0 := by decide +kernel

private theorem strip (r i : Fin 4) {x y t : ℝ}
    (hx : x ∈ Set.Icc (xLo r : ℝ) (xHi r : ℝ)) (hy : y ∈ Set.Icc (yLo r : ℝ) (yHi r : ℝ))
    (ht : t ∈ Set.Icc ((26+(i.val:ℝ))/4) ((27+(i.val:ℝ))/4)) : slope x y t < 0 := by
  have bound (k : Fin 7) : base x y k ^ t * Real.log (base x y k) ∈
      Set.Icc (low r i k : ℝ) (high r i k : ℝ) := by
    have hb := base_mem r hx hy k
    have hpow := rpowRectangleCheck_sound (checked_powers r i k) hb (by simpa using ht)
    have hlog := logRectangleCheck_sound (checked_logs r k) hb
    have hp : ∀ r : Fin 4, ∀ k : Fin 7, (0:ℚ) < (bases r k).1 := by decide +kernel
    simpa [low, high] using CentralExponent.product_mem
      (Real.rpow_nonneg ((Rat.cast_pos.mpr (hp r k)).le.trans hb.1) t) hpow hlog
  have hs : 4 * (high r i 0 : ℝ) + 2 * (high r i 1 : ℝ) + 2 * (high r i 2 : ℝ)
    + (high r i 3 : ℝ) + (high r i 4 : ℝ) - 3 * (low r i 5 : ℝ) - (low r i 6 : ℝ) < 0 := by
    exact_mod_cast checked_sums r i
  simp [ExponentFaces.slope, Fin.sum_univ_succ, weight]
  linarith only [hs, (bound 0).2, (bound 1).2, (bound 2).2, (bound 3).2, (bound 4).2,
    (bound 5).1, (bound 6).1]

/-- The whole exponent range on each closed rectangle follows from its exponent-15 face. -/
theorem positive (endpoint : Exponent15) (r : Fin 4) {s x y : ℝ} (hs : s ∈ Set.Icc 13 15)
    (hx : x ∈ Set.Icc (xLo r : ℝ) (xHi r : ℝ)) (hy : y ∈ Set.Icc (yLo r : ℝ) (yHi r : ℝ)) :
    0 < theta s x y := by
  obtain ⟨ax, bx, ay, by'⟩ := coords r
  have hxb : x ∈ broadInterval :=
    ⟨le_trans (by simpa using (Rat.cast_le (K := ℝ)).mpr ax) hx.1, hx.2.trans (by exact_mod_cast bx)⟩
  have hyb : y ∈ broadInterval :=
    ⟨le_trans (by simpa using (Rat.cast_le (K := ℝ)).mpr ay) hy.1, hy.2.trans (by exact_mod_cast by')⟩
  have H := positive_of_upper (Task_G4_1.broadInterval_pos hxb)
    (Task_G4_1.broadInterval_pos hyb) (a := (13/2:ℝ)) (b := (15/2:ℝ)) (t := s/2)
    (by norm_num) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    (by convert endpoint x hxb y hyb using 1; norm_num)
  have sign (u : ℝ) (hu : u ∈ Set.Ioo (13/2:ℝ) (15/2:ℝ)) : slope x y u ≤ 0 := by
    by_cases h0 : u ≤ 27/4
    · apply (strip r 0 hx hy ?_).le
      norm_num; exact ⟨hu.1.le, h0⟩
    by_cases h1 : u ≤ 28/4
    · apply (strip r 1 hx hy ?_).le
      norm_num at *; constructor <;> linarith
    by_cases h2 : u ≤ 29/4
    · apply (strip r 2 hx hy ?_).le
      norm_num at *; constructor <;> linarith
    apply (strip r 3 hx hy ?_).le
    norm_num at *; constructor <;> linarith [hu.2]
  convert H sign using 1; ring_nf

/-- The reflected rectangles reuse the same four sign checks. -/
theorem positive_swapped (endpoint : Exponent15) (r : Fin 4) {s x y : ℝ} (hs : s ∈ Set.Icc 13 15)
    (hx : x ∈ Set.Icc (yLo r : ℝ) (yHi r : ℝ)) (hy : y ∈ Set.Icc (xLo r : ℝ) (xHi r : ℝ)) :
    0 < theta s x y := by
  obtain ⟨ax, _, ay, _⟩ := coords r
  have hxl : 0 < (xLo r : ℝ) := Rat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) ax)
  have hyl : 0 < (yLo r : ℝ) := Rat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) ay)
  unfold theta
  rw [Task_G4_1.axisEnergy_symm s x y (by linarith [hs.1]) (hyl.trans_le hx.1) (hxl.trans_le hy.1)]
  exact positive endpoint r hs hy hx

end FivePointEnergy.Tasks.G4.Task_G4_4.RegionalExponent
