module

public import FivePointEnergy.Tasks.G4.Task_G4_4.ExponentFaces
public import FivePointEnergy.Tasks.G4.Task_G4_4.UpperExponent.Checker
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Slope

/-! A lower bound on the middle exponent interval from three spatial vertex values.
The positive and negative parts of the normalized exponential sum are convex. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G4.Task_G4_4.MiddleSecant

open FivePointEnergy.TaskStatements.G4
open FivePointEnergy.TaskStatements.Numerics.G4
open UpperExponent.Certificate (Box PositiveOn)
open FivePointEnergy.Tasks.G4.Task_G4_1
open ExponentFaces (normalized base)

private theorem chord {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) {x y z : ℝ}
    (hxy : x ≤ y) (hyz : y ≤ z) :
    (z-x)*f y ≤ (z-y)*f x + (y-x)*f z := by
  rcases hxy.eq_or_lt with rfl | hxy
  · ring_nf
    exact le_rfl
  rcases hyz.eq_or_lt with rfl | hyz
  · ring_nf
    exact le_rfl
  exact hf.secant_mono_aux1 (Set.mem_univ _) (Set.mem_univ _) hxy hyz

/-- The opposite secant of the positive part is a lower bound on each half.
The secant of the negative part on that same half is an upper bound. -/
theorem gap {P N : ℝ → ℝ} (hP : ConvexOn ℝ Set.univ P) (hN : ConvexOn ℝ Set.univ N)
    {u t : ℝ} (ht : t ∈ Set.Icc (57/8 : ℝ) (59/8))
    (ha : u ≤ 2*P (58/8) - P (59/8) - N (57/8))
    (hm : u ≤ P (58/8) - N (58/8))
    (hb : u ≤ 2*P (58/8) - P (57/8) - N (59/8)) : u ≤ P t - N t := by
  rcases le_total t (58/8 : ℝ) with h | h
  · have p := chord hP h (by norm_num : (58/8 : ℝ) ≤ 59/8)
    have n := chord hN ht.1 h
    nlinarith only [p, n, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ha),
      mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hm)]
  · have p := chord hP (by norm_num : (57/8 : ℝ) ≤ 58/8) h
    have n := chord hN h ht.2
    nlinarith only [p, n, mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hm),
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hb)]

noncomputable def positivePart (x y t : ℝ) :=
  4*(base x y 0)^t + 2*(base x y 1)^t + 2*(base x y 2)^t + (base x y 3)^t + (base x y 4)^t

noncomputable def negativePart (t : ℝ) := 6 + 3*(2/3 : ℝ)^t + (1/2 : ℝ)^t

private theorem part_convex {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ConvexOn ℝ Set.univ (positivePart x y) := by
  have h (k : Fin 7) : ConvexOn ℝ Set.univ (fun t : ℝ => (base x y k)^t) := by
    apply convexOn_rpow_left
    fin_cases k <;> simp [base] <;> positivity [crossBase_pos (y := y) hx, poleBase_pos x,
      poleBase_pos y, oppositeBase_pos hx, oppositeBase_pos hy]
  exact (((((h 0).smul (by norm_num : (0:ℝ) ≤ 4)).add
    ((h 1).smul (by norm_num : (0:ℝ) ≤ 2))).add
    ((h 2).smul (by norm_num : (0:ℝ) ≤ 2))).add (h 3)).add (h 4)

private theorem neg_convex : ConvexOn ℝ Set.univ negativePart := by
  exact ((convexOn_const (6:ℝ) (convex_univ : Convex ℝ (Set.univ : Set ℝ))).add
    ((convexOn_rpow_left (by norm_num : 0 < (2/3:ℝ))).smul
      (by norm_num : (0:ℝ) ≤ 3))).add (convexOn_rpow_left (by norm_num : 0 < (1/2:ℝ)))

private theorem normalized_parts (x y t : ℝ) :
    normalized x y t = positivePart x y t - negativePart t := by
  simp [normalized, positivePart, negativePart, ExponentFaces.weight, base, Fin.sum_univ_succ]
  ring

/-- The lower endpoint of a dyadic enclosure for the real eighth root. -/
def lowerRoot (q : ℚ) : ℚ :=
  (Nat.sqrt (Nat.sqrt (Nat.sqrt (q * (2^192 : ℚ)).floor.toNat)) : ℚ) / 2^24

def upperRoot (q : ℚ) : ℚ := lowerRoot q + 1 / 2^24
def rootCheck (q : ℚ) := rpowPointCheck q 1 8 (lowerRoot q) (upperRoot q)

private theorem powers_sound {q : ℚ} (h : rootCheck q = true) (n : ℕ) :
    (q : ℝ)^((n:ℝ)/8) ∈ Set.Icc (((lowerRoot q)^n : ℚ) : ℝ) (((upperRoot q)^n : ℚ) : ℝ) := by
  have hr := rpowPointCheck_sound h
  have hq := (of_decide_eq_true h).1
  have hl : 0 ≤ (lowerRoot q : ℝ) := Rat.cast_nonneg.mpr (of_decide_eq_true h).2.2.1
  have hr' : 0 ≤ (q:ℝ)^(1/8:ℝ) := Real.rpow_nonneg (Rat.cast_nonneg.mpr hq.le) _
  rw [show (n:ℝ)/8 = (1/8 : ℝ)*n by ring, Real.rpow_mul (Rat.cast_nonneg.mpr hq.le), Real.rpow_natCast]
  push_cast
  exact ⟨pow_le_pow_left₀ hl (by simpa using hr.1) n,
    pow_le_pow_left₀ hr' (by simpa using hr.2) n⟩

def pSum (x y : ℚ) (r : ℚ → ℚ) (n : ℕ) :=
  4 * r (2*UpperExponent.Certificate.cross x y)^n +
  2 * r (2*UpperExponent.Certificate.pole x)^n +
  2 * r (2*UpperExponent.Certificate.pole y)^n +
  r (2*UpperExponent.Certificate.opposite x)^n +
  r (2*UpperExponent.Certificate.opposite y)^n

def nSum (n : ℕ) : ℚ := 6 + 3*upperRoot (2/3)^n + upperRoot (1/2)^n

def rootsOK (x y : ℚ) :=
  rootCheck (2*UpperExponent.Certificate.cross x y) &&
  rootCheck (2*UpperExponent.Certificate.pole x) && rootCheck (2*UpperExponent.Certificate.pole y) &&
  rootCheck (2*UpperExponent.Certificate.opposite x) && rootCheck (2*UpperExponent.Certificate.opposite y)

private theorem pSum_sound {x y : ℚ} (h : rootsOK x y = true) (n : ℕ) :
    positivePart x y ((n:ℝ)/8) ∈ Set.Icc (pSum x y lowerRoot n : ℝ) (pSum x y upperRoot n : ℝ) := by
  simp only [rootsOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩ := h
  have H₀ := powers_sound h₀ n
  have H₁ := powers_sound h₁ n
  have H₂ := powers_sound h₂ n
  have H₃ := powers_sound h₃ n
  have H₄ := powers_sound h₄ n
  norm_num [positivePart, pSum, ExponentFaces.base, UpperExponent.Certificate.cross, UpperExponent.Certificate.pole,
    UpperExponent.Certificate.opposite, crossBase, poleBase, oppositeBase] at H₀ H₁ H₂ H₃ H₄ ⊢
  constructor
  · linarith only [H₀.1,H₁.1,H₂.1,H₃.1,H₄.1]
  · linarith only [H₀.2,H₁.2,H₂.2,H₃.2,H₄.2]

private theorem nSum_sound (n : ℕ) : negativePart ((n:ℝ)/8) ≤ (nSum n : ℝ) := by
  have h₁ := (powers_sound (q := 2/3) (by decide +kernel) n).2
  have h₂ := (powers_sound (q := 1/2) (by decide +kernel) n).2
  norm_num [negativePart, nSum] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

/-- At each spatial vertex certify a lower bound on the entire middle exponent interval. -/
def vertexCheck (x y side : ℚ) : Bool :=
  let lower := pSum x y lowerRoot 58
  let margin := 167*side^2
  rootsOK x y && decide (margin < 2*lower - pSum x y upperRoot 59 - nSum 57 ∧
    margin < lower - nSum 58 ∧ margin < 2*lower - pSum x y upperRoot 57 - nSum 59)

theorem vertex_sound {x y side : ℚ} (h : vertexCheck x y side = true)
    (hx : 0 < (x : ℝ)) (hy : 0 < (y : ℝ)) {s : ℝ} (hs : s ∈ Set.Icc (57/4 : ℝ) (59/4)) :
    (side : ℝ)^2 < theta s x y := by
  obtain ⟨hq, hm⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hl, hc, hh⟩ := of_decide_eq_true hm
  have H₁ := (pSum_sound hq 57).2
  have H₂ := (pSum_sound hq 58).1
  have H₃ := (pSum_sound hq 59).2
  let margin : ℚ := min (2*pSum x y lowerRoot 58 - pSum x y upperRoot 59 - nSum 57)
    (min (pSum x y lowerRoot 58 - nSum 58) (2*pSum x y lowerRoot 58 - pSum x y upperRoot 57 - nSum 59))
  have hmargin : (167 : ℝ)*(side:ℝ)^2 < margin := by
    exact_mod_cast (lt_min hl (lt_min hc hh) : 167*side^2 < margin)
  have hl' : (margin:ℝ) ≤ (2:ℝ)*(pSum x y lowerRoot 58:ℝ) - (pSum x y upperRoot 59:ℝ) - (nSum 57:ℝ) := by
    exact_mod_cast min_le_left _ _
  have hc' : (margin:ℝ) ≤ (pSum x y lowerRoot 58:ℝ) - (nSum 58:ℝ) := by
    exact_mod_cast (min_le_right _ _).trans (min_le_left _ _)
  have hh' : (margin:ℝ) ≤ (2:ℝ)*(pSum x y lowerRoot 58:ℝ) - (pSum x y upperRoot 57:ℝ) - (nSum 59:ℝ) := by
    exact_mod_cast (min_le_right _ _).trans (min_le_right _ _)
  have hg := gap (part_convex hx hy) neg_convex (t := s/2) (u := (margin:ℝ))
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
    (by linarith only [hl', H₂, H₃, nSum_sound 57])
    (by linarith only [hc', H₂, nSum_sound 58])
    (by linarith only [hh', H₂, H₁, nSum_sound 59])
  rw [← normalized_parts, ExponentFaces.normalized_eq hx hy (by linarith [hs.1]),
    show 2*(s/2) = s by ring] at hg
  have hpow : (2:ℝ)^(s/2) ≤ 167 := by
    have h := (rpowPointCheck_sound (x := 2) (n := 59) (d := 8) (lo := 0) (hi := 167) (by decide +kernel)).2
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hs.2] : s/2 ≤ 59/8)).trans
      (by simpa using h)
  have hlt := (mul_le_mul_of_nonneg_right hpow (sq_nonneg (side:ℝ))).trans_lt (hmargin.trans_le hg)
  exact lt_of_mul_lt_mul_left hlt (Real.rpow_nonneg (by norm_num) _)

/-- A spatial leaf reuses the spatial Taylor remainder at the actual exponent. -/
def leafCheck (b : Box) : Bool :=
  decide (b.lo = 57/4 ∧ b.hi = 59/4 ∧ 0 ≤ b.side ∧
    43/64 ≤ b.x ∧ b.x + b.side ≤ 1 ∧ 43/64 ≤ b.y ∧ b.y + b.side ≤ 1) &&
    vertexCheck b.x b.y b.side && vertexCheck b.x (b.y+b.side) b.side &&
    vertexCheck (b.x+b.side) b.y b.side && vertexCheck (b.x+b.side) (b.y+b.side) b.side

theorem leaf_sound {b : Box} (h : leafCheck b = true) : PositiveOn b := by
  simp only [leafCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨ha,hb,hside,hxl,hxr,hyl,hyr⟩,v00⟩,v01⟩,v10⟩,v11⟩ := h
  intro boxes s x y h
  have hs : s ∈ Set.Icc (57/4 : ℝ) (59/4) := by
    simpa [Box.real, ha, hb] using h.1
  have hs' : s ∈ Set.Icc (13 : ℝ) 16 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hside' : 0 ≤ (b.side:ℝ) := by exact_mod_cast hside
  have hx₀ : (43/64:ℝ) ≤ b.x := by simpa using (Rat.cast_le (K := ℝ)).mpr hxl
  have hy₀ : (43/64:ℝ) ≤ b.y := by simpa using (Rat.cast_le (K := ℝ)).mpr hyl
  have hx₁ : (b.x:ℝ) + b.side ≤ 1 := by exact_mod_cast hxr
  have hy₁ : (b.y:ℝ) + b.side ≤ 1 := by exact_mod_cast hyr
  obtain ⟨s', hs'', x', hx', y', hy', hrem⟩ := boxes.remainder s s b.x b.y b.side hs' hs'
    le_rfl hside' ⟨hx₀,by linarith⟩ ⟨by linarith,hx₁⟩ ⟨hy₀,by linarith⟩ ⟨by linarith,hy₁⟩
    s ⟨le_rfl,le_rfl⟩ x h.2.1 y h.2.2
  have hs'eq : s' = s := by simpa using hs''
  subst s'
  have corner : (b.side:ℝ)^2 < theta s x' y' := by
    rcases hx' with hx' | hx' <;> rcases hy' with hy' | hy'
    all_goals subst x'; subst y'
    · exact vertex_sound v00 (by linarith) (by linarith) hs
    · simpa using vertex_sound v01 (by linarith) (by push_cast; linarith) hs
    · simpa using vertex_sound v10 (by push_cast; linarith) (by linarith) hs
    · simpa using vertex_sound v11 (by push_cast; linarith) (by push_cast; linarith) hs
  linarith

/-- Only three children of a diagonal square are distinct up to coordinate exchange. -/
theorem diagonalQuarter {b : Box} (hd : b.x = b.y ∧ 0 < b.x ∧ 0 < b.lo ∧ 0 ≤ b.side)
    (ll : PositiveOn (b.quarter false false)) (ul : PositiveOn (b.quarter false true))
    (ur : PositiveOn (b.quarter true true)) : PositiveOn b := by
  refine PositiveOn.quarter ll ul ?_ ur
  intro boxes s x y h
  have hswap : (b.quarter false true).real.Contains s y x := by
    simpa [Box.quarter, Box.real, ClosedBox.Contains, hd.1, and_left_comm, and_assoc, and_comm] using h
  have hpos : (0:ℝ) < b.x := by exact_mod_cast hd.2.1
  have hside : (0:ℝ) ≤ b.side := by exact_mod_cast hd.2.2.2
  have hs : 0 < s := lt_of_lt_of_le (Rat.cast_pos.mpr hd.2.2.1) h.1.1
  have hx : 0 < x := by
    have := h.2.1.1
    norm_num [Box.quarter, Box.real] at this
    linarith
  have hy : 0 < y := by
    have := h.2.2.1
    norm_num [Box.quarter, Box.real, ← hd.1] at this
    linarith
  rw [theta, Task_G4_1.axisEnergy_symm s x y hs hx hy, ← theta]
  exact ul boxes s y x hswap

def denominator : ℕ := 2^24

def rootNat (q : ℚ) : ℕ := Nat.sqrt (Nat.sqrt (Nat.sqrt (q * (2^192 : ℚ)).floor.toNat))

def posNum (x y : ℚ) (offset n : ℕ) : ℕ :=
  let part (q : ℚ) := (rootNat q + offset)^n
  4 * part (2*UpperExponent.Certificate.cross x y) +
  2 * part (2*UpperExponent.Certificate.pole x) +
  2 * part (2*UpperExponent.Certificate.pole y) +
  part (2*UpperExponent.Certificate.opposite x) +
  part (2*UpperExponent.Certificate.opposite y)

def negNum (n : ℕ) : ℕ :=
  6*denominator^n + 3*(rootNat (2/3) + 1)^n + (rootNat (1/2) + 1)^n

private theorem naturalPower (q : ℚ) (n : ℕ) :
    lowerRoot q ^n = (rootNat q ^ n : ℕ) / (denominator^n : ℕ) ∧
    upperRoot q ^n = ((rootNat q + 1)^n : ℕ) / (denominator^n : ℕ) := by
  push_cast
  have h : upperRoot q = (rootNat q + 1 : ℚ) / denominator := by
    unfold upperRoot lowerRoot rootNat denominator
    ring
  constructor
  · exact div_pow ..
  · rw [h, div_pow]

private theorem posNum_eq (x y : ℚ) (n : ℕ) :
    pSum x y lowerRoot n = (posNum x y 0 n : ℚ) / denominator^n ∧
    pSum x y upperRoot n = (posNum x y 1 n : ℚ) / denominator^n := by
  constructor <;> simp only [pSum, posNum, Nat.add_zero, Nat.cast_add, Nat.cast_ofNat,
    Nat.cast_mul, Nat.cast_pow]
  · simp_rw [(naturalPower _ _).1]
    push_cast
    ring
  · simp_rw [(naturalPower _ _).2]
    push_cast
    ring

private theorem negNum_eq (n : ℕ) : nSum n = (negNum n : ℚ) / denominator^n := by
  simp only [nSum, negNum, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_pow]
  simp_rw [(naturalPower _ _).2]
  push_cast
  have h : (0:ℚ) < denominator := by decide
  field_simp

/-- Integer comparison at common scale 2^(24*59). The side is represented as a dyadic
numerator over a positive denominator. -/
def fastVertex (x y : ℚ) (sn sd : ℕ) : Bool :=
  let d := denominator
  let p58 := posNum x y 0 58 * d
  let margin := 167*sn^2*d^59
  0 < sd && rootsOK x y &&
    decide (margin + sd^2*(posNum x y 1 59 + negNum 57*d^2) < sd^2*(2*p58) ∧
      margin + sd^2*(negNum 58*d) < sd^2*p58 ∧
      margin + sd^2*(posNum x y 1 57*d^2 + negNum 59) < sd^2*(2*p58))

set_option maxRecDepth 4096 in
theorem vertex_of_fast {x y : ℚ} {sn sd : ℕ} (h : fastVertex x y sn sd = true) :
    vertexCheck x y ((sn:ℚ)/sd) = true := by
  simp only [fastVertex, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hd,hr⟩,ha,hm,hb⟩ := h
  simp only [vertexCheck, hr, Bool.true_and, decide_eq_true_eq,
    (posNum_eq _ _ 58).1, (posNum_eq _ _ 57).2, (posNum_eq _ _ 59).2, negNum_eq]
  have hs : (sd:ℚ) ≠ 0 := ne_of_gt (by exact_mod_cast hd)
  have hd' : (denominator:ℚ) ≠ 0 := by decide
  have solveMargin (p n : ℚ) (h : 167*(sn:ℚ)^2*(denominator:ℚ)^59 + (sd:ℚ)^2*n < sd^2*p) :
      167*((sn:ℚ)/sd)^2 < (p-n)/(denominator:ℚ)^59 := by
    apply (lt_div_iff₀ (pow_pos (by decide : (0:ℚ) < denominator) _)).mpr
    apply (mul_lt_mul_iff_left₀ (sq_pos_of_ne_zero hs)).mp
    field_simp
    nlinarith only [h]
  have ac := (Nat.cast_lt (α := ℚ)).mpr ha
  have mc := (Nat.cast_lt (α := ℚ)).mpr hm
  have bc := (Nat.cast_lt (α := ℚ)).mpr hb
  push_cast at ac mc bc
  have ha' := solveMargin _ _ ac
  have hm' := solveMargin _ _ mc
  have hb' := solveMargin _ _ bc
  refine ⟨ha'.trans_le (le_of_eq ?_), hm'.trans_le (le_of_eq ?_), hb'.trans_le (le_of_eq ?_)⟩ <;>
    field_simp <;> ring

/-- The finest spatial coordinates use units of 1/4096. Each point is checked at
the largest side length among all accepted leaves that use it. -/
structure Vertex where
  x : ℕ
  y : ℕ
  side : ℕ
  deriving Inhabited

def grid (k : ℕ) : ℚ := k / 4096

def Vertex.check (v : Vertex) := fastVertex (grid v.x) (grid v.y) v.side 4096

abbrev Table := Array (Array Vertex)

def Table.valid (vs : Table) : Bool := vs.all (fun chunk => chunk.all Vertex.check)

def rowAt (vs : Table) (i : ℕ) := (vs.getD (i / 32) #[]).getD (i % 32) default

def references (vs : Table) (i : ℕ) (x y s : ℚ) : Bool :=
  let v := rowAt vs i
  decide (i/32 < vs.size ∧ i%32 < (vs.getD (i/32) #[]).size ∧
    grid v.x = x ∧ grid v.y = y ∧ 0 ≤ s ∧ s ≤ grid v.side)

private theorem reference_sound {vs : Table} (hv : vs.valid = true) {i : ℕ} {x y s : ℚ}
    (hi : references vs i x y s = true) : vertexCheck x y s = true := by
  obtain ⟨hc, hr, hx, hy, hs, hle⟩ := of_decide_eq_true hi
  have hchunk : (vs.getD (i/32) #[]).all Vertex.check = true := by
    simpa [Array.getD, hc] using Array.all_eq_true.mp hv (i/32) hc
  have hrow : (rowAt vs i).check = true := by
    unfold rowAt
    rw [← Array.getElem_eq_getD (h := hr)]
    exact Array.all_eq_true.mp hchunk (i%32) hr
  have h := vertex_of_fast (x := grid (rowAt vs i).x) (y := grid (rowAt vs i).y)
    (sn := (rowAt vs i).side) (sd := 4096) hrow
  change vertexCheck (grid (rowAt vs i).x) (grid (rowAt vs i).y) (grid (rowAt vs i).side) = true at h
  change grid (rowAt vs i).x = x at hx
  change grid (rowAt vs i).y = y at hy
  rw [hx,hy] at h
  simp only [vertexCheck, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  have hsq := pow_le_pow_left₀ hs hle 2
  exact ⟨h.1, by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.2]⟩

/-- Each leaf lists four references in the order (left,bottom), (left,top),
(right,bottom), (right,top). A diagonal node reuses the reflected child. -/
inductive Cover where
  | leaf (v00 v01 v10 v11 : ℕ)
  | four (ll ul lr ur : Cover)
  | three (ll ul ur : Cover)

def Cover.check (vs : Table) (b : Box) : Cover → Bool
  | .leaf i j k l =>
    decide (b.lo = 57/4 ∧ b.hi = 59/4 ∧ 0 ≤ b.side ∧
      43/64 ≤ b.x ∧ b.x + b.side ≤ 1 ∧ 43/64 ≤ b.y ∧ b.y + b.side ≤ 1) &&
    references vs i b.x b.y b.side && references vs j b.x (b.y+b.side) b.side &&
    references vs k (b.x+b.side) b.y b.side && references vs l (b.x+b.side) (b.y+b.side) b.side
  | .four ll ul lr ur => ll.check vs (b.quarter false false) && ul.check vs (b.quarter false true) &&
    lr.check vs (b.quarter true false) && ur.check vs (b.quarter true true)
  | .three ll ul ur => decide (b.x = b.y ∧ 0 < b.x ∧ 0 < b.lo ∧ 0 ≤ b.side) &&
    ll.check vs (b.quarter false false) && ul.check vs (b.quarter false true) && ur.check vs (b.quarter true true)

theorem cover_sound {vs : Table} (hv : vs.valid = true) {b : Box} {c : Cover}
    (hc : c.check vs b = true) : PositiveOn b := by
  induction c generalizing b with
  | leaf i j k l =>
    simp only [Cover.check, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨h,hi⟩,hj⟩,hk⟩,hl⟩ := hc
    apply leaf_sound
    simpa only [leafCheck, Bool.and_eq_true] using
      And.intro (And.intro (And.intro (And.intro h (reference_sound hv hi))
        (reference_sound hv hj)) (reference_sound hv hk)) (reference_sound hv hl)
  | four _ _ _ _ a b' c d =>
    simp only [Cover.check, Bool.and_eq_true] at hc
    exact PositiveOn.quarter (a hc.1.1.1) (b' hc.1.1.2) (c hc.1.2) (d hc.2)
  | three _ _ _ a b' c =>
    simp only [Cover.check, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact diagonalQuarter hc.1.1.1 (a hc.1.1.2) (b' hc.1.2) (c hc.2)

end FivePointEnergy.Tasks.G4.Task_G4_4.MiddleSecant
