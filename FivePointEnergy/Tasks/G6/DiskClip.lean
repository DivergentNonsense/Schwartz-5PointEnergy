module

public import FivePointEnergy.Tasks.G6.OmegaClip
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Tighten a normalized chart box with the closed disks |zᵢ| ≤ min(x₀,3/2). -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.DiskClip

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

def minSq (a b : ℚ) := (max 0 (max a (-b))) ^ 2

private theorem minSq_le {a b : ℚ} {u : ℝ} (ha : (a : ℝ) ≤ u) (hb : u ≤ b) :
    (minSq a b : ℝ) ≤ u ^ 2 := by
  have h : max 0 (max (a : ℝ) (-b)) ≤ |u| := by
    exact max_le (abs_nonneg _) (max_le (ha.trans (le_abs_self _))
      ((neg_le_neg hb).trans (neg_le_abs _)))
  simpa [minSq] using pow_le_pow_left₀ (le_max_left 0 (max (a : ℝ) (-b))) h 2

/-- A candidate on the 1/256 grid. The caller checks its square in ℚ. -/
def rootCandidate (q : ℚ) : ℚ :=
  (((q * 65536).floor.toNat.sqrt : ℕ) : ℚ) / 256

def upperCandidate (q : ℚ) : ℚ :=
  let s := rootCandidate q
  if q ≤ s^2 then s else s + 1/256

def upper (cap otherSq : ℚ) : ℚ :=
  let t := upperCandidate (cap^2 - otherSq)
  if 0 ≤ t ∧ cap^2 - otherSq ≤ t^2 then t else cap

private theorem upper_mem {cap otherSq : ℚ} {u : ℝ} (hc : 0 ≤ (cap : ℝ))
    (h : u^2 + otherSq ≤ (cap : ℝ)^2) (ho : 0 ≤ (otherSq : ℝ)) :
    -(upper cap otherSq : ℝ) ≤ u ∧ u ≤ upper cap otherSq := by
  suffices ∀ t : ℝ, 0 ≤ t → u ^ 2 ≤ t ^ 2 → -t ≤ u ∧ u ≤ t by
    simp only [upper]
    split
    · rename_i hq
      apply this
      · exact Rat.cast_nonneg.mpr hq.1
      · have ht := Rat.cast_le (K := ℝ) |>.mpr hq.2
        simp only [Rat.cast_sub, Rat.cast_pow] at ht
        linarith only [ht, h]
    · exact this _ hc (by linarith only [h, ho])
  intro t ht hu
  exact abs_le.mp ((sq_le_sq).mp hu |>.trans_eq (abs_of_nonneg ht))

def lower (r : Rect) : ℚ :=
  let q := minSq r.xlo r.xhi + minSq r.ylo r.yhi
  let s := rootCandidate q
  if s^2 ≤ q then s else 0

def diskRect (r : Rect) (cap : ℚ) : Rect :=
  let u := upper cap (minSq r.ylo r.yhi)
  let v := upper cap (minSq r.xlo r.xhi)
  ⟨max r.xlo (-u), min r.xhi u, max r.ylo (-v), min r.yhi v⟩

/-- First enforce height order, then project the radial inequalities onto each coordinate. -/
def clip (b : Block) : Block :=
  let c := OmegaClip.clip b
  let cap := min (c 0).xhi (3/2)
  ![{c 0 with xlo := max (c 0).xlo (max (lower (c 1)) (max (lower (c 2)) (lower (c 3))))},
    diskRect (c 1) cap, diskRect (c 2) cap, diskRect (c 3) cap]

private theorem diskRect_mem {r : Rect} {cap : ℚ} {z : ℝ × ℝ} (hr : r.Contains z)
    (hc : 0 ≤ (cap : ℝ)) (hs : z.1^2 + z.2^2 ≤ (cap : ℝ)^2) :
    (diskRect r cap).Contains z := by
  have hx := minSq_le hr.1 hr.2.1
  have hy := minSq_le hr.2.2.1 hr.2.2.2
  have nn (a b : ℚ) : (0 : ℝ) ≤ minSq a b := Rat.cast_nonneg.mpr (sq_nonneg _)
  have hu := upper_mem hc (by linarith only [hy, hs] : z.1^2 + (minSq r.ylo r.yhi : ℝ) ≤ _) (nn _ _)
  have hv := upper_mem hc (by linarith only [hx, hs] : z.2^2 + (minSq r.xlo r.xhi : ℝ) ≤ _) (nn _ _)
  simp only [diskRect, Rect.Contains, Rat.cast_min, Rat.cast_max, Rat.cast_neg]
  exact ⟨max_le hr.1 hu.1, le_min hr.2.1 hu.2, max_le hr.2.2.1 hv.1, le_min hr.2.2.2 hv.2⟩

private theorem lower_le {r : Rect} {z : ℝ × ℝ} {v : ℝ} (hr : r.Contains z)
    (hv : 0 ≤ v) (h : z.1^2 + z.2^2 ≤ v^2) : (lower r : ℝ) ≤ v := by
  simp only [lower]
  split
  · rename_i hq
    have ht := Rat.cast_le (K := ℝ) |>.mpr hq
    simp only [Rat.cast_pow, Rat.cast_add] at ht
    apply (le_abs_self _).trans
    rw [← abs_of_nonneg hv]
    apply sq_le_sq.mp
    linarith only [ht, h, minSq_le hr.1 hr.2.1, minSq_le hr.2.2.1 hr.2.2.2]
  · simpa using hv

theorem contains {b : Block} {x : Configuration} (hx : Contains b x)
    (hd : parametersOf x ∈ omegaStar) : Contains (clip b) x := by
  let c := OmegaClip.clip b
  have hh : Contains c x := OmegaClip.contains hx hd
  obtain ⟨_, hn, _, _, _, hp, _, hz⟩ := hd
  have hh0 : ‖parametersOf x 0‖ = (x 0).1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) hp.le).mp
    rw [plane_norm_sq, hz]
    ring
  let cap : ℚ := min (c 0).xhi (3/2)
  have hv : 0 ≤ (cap : ℝ) := by
    simp only [cap, Rat.cast_min, Rat.cast_div, Rat.cast_ofNat]
    exact le_min (hp.le.trans (hh 0).2.1) (by norm_num)
  have bound (j : Fin 3) : ‖parametersOf x j.succ‖ ≤ (cap : ℝ) := by
    simp only [cap, Rat.cast_min, Rat.cast_div, Rat.cast_ofNat]
    exact le_min ((hn j).1.trans (hh0 ▸ (hh 0).2.1)) (hn j).2.le
  have sq (j : Fin 3) {t : ℝ} (ht : ‖parametersOf x j.succ‖ ≤ t) :
      (x j.succ).1^2 + (x j.succ).2^2 ≤ t^2 := by
    simpa only [parametersOf, plane_norm_sq, plane_zero, plane_one] using pow_le_pow_left₀ (norm_nonneg _) ht 2
  have lo (j : Fin 3) : (lower (c j.succ) : ℝ) ≤ (x 0).1 :=
    lower_le (hh j.succ) hp.le (sq j ((hn j).1.trans_eq hh0))
  have hr (j : Fin 3) := diskRect_mem (hh j.succ) hv (sq j (bound j))
  intro i
  fin_cases i
  · change (↑(max (c 0).xlo (max (lower (c 1)) (max (lower (c 2)) (lower (c 3))))) : ℝ) ≤ _ ∧ _
    simp only [Rat.cast_max]
    exact ⟨max_le (hh 0).1 (max_le (lo 0) (max_le (lo 1) (lo 2))), (hh 0).2⟩
  · exact hr 0
  · exact hr 1
  · exact hr 2

/-- A proof on the smaller rational box certifies the original closed box. -/
theorem strictOnBlock {p : PotentialId} {b : Block} (h : StrictOnBlock p (clip b)) :
    StrictOnBlock p b :=
  fun x hx hd => h x (contains hx (Task_G6_4.domain_subset_omegaStar p hd)) hd

end FivePointEnergy.Tasks.G6.DiskClip
