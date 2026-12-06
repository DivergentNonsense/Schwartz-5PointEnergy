module

public import FivePointEnergy.Tasks.G4.Task_G4_4.ExponentFaces
public import FivePointEnergy.Tasks.G4.Task_G4_4.UpperExponent.Checker
public import FivePointEnergy.Tasks.G4.Task_G4_4.DyadicPower
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Slope

/-! A lower bound on the closed exponent interval from three spatial vertex values.
The positive and negative parts of the normalized exponential sum are convex. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G4.Task_G4_4.Secant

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
    {a d u t : ℝ} (hd : 0 < d) (ht : t ∈ Set.Icc a (a+2*d))
    (ha : u ≤ 2*P (a+d) - P (a+2*d) - N a)
    (hm : u ≤ P (a+d) - N (a+d))
    (hb : u ≤ 2*P (a+d) - P a - N (a+2*d)) : u ≤ P t - N t := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right (a := d) _ hd
  rcases le_total t (a+d) with h | h
  · have p := chord hP h (by linarith : a+d ≤ a+2*d)
    have n := chord hN ht.1 h
    nlinarith only [p, n, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ha),
      mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hm)]
  · have p := chord hP (by linarith : a ≤ a+d) h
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

open DyadicPower (Bounds scale value)

structure Band where
  /-- The three normalized exponents have common denominator 2^k. -/
  k : ℕ
  first : ℕ
  stride : ℕ

def Band.num (g : Band) (i : ℕ) := g.first + i*g.stride
def Band.t (g : Band) (i : ℕ) : ℚ := (g.num i : ℚ) / 2^g.k
def Band.power (g : Band) (q : ℚ) (i : ℕ) := value q g.k (g.num i)

private theorem band_power {q : ℚ} (hq : 0 ≤ q) (g : Band) (i : ℕ) :
    (g.power q i).Holds ((q:ℝ)^(g.t i : ℝ)) := by
  simpa only [Band.power, Band.t, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast] using
    DyadicPower.value_sound hq g.k (g.num i)

/-- Positive and negative terms of the normalized energy, in units of 2^-64. -/
def pos (g : Band) (x y : ℚ) (i : ℕ) : Bounds :=
  let cross := g.power (2*UpperExponent.Certificate.cross x y) i
  let px := g.power (2*UpperExponent.Certificate.pole x) i
  let py := g.power (2*UpperExponent.Certificate.pole y) i
  let ox := g.power (2*UpperExponent.Certificate.opposite x) i
  let oy := g.power (2*UpperExponent.Certificate.opposite y) i
  ⟨4*cross.lo + 2*px.lo + 2*py.lo + ox.lo + oy.lo,
   4*cross.hi + 2*px.hi + 2*py.hi + ox.hi + oy.hi⟩

def neg (g : Band) (i : ℕ) : ℕ :=
  6*scale + 3*(g.power (2/3) i).hi + (g.power (1/2) i).hi

private theorem pos_sound (g : Band) (x y : ℚ) (i : ℕ) :
    (pos g x y i).Holds (positivePart x y (g.t i)) := by
  have C := band_power (q := 2*UpperExponent.Certificate.cross x y)
    (by unfold UpperExponent.Certificate.cross; positivity) g i
  have P (v : ℚ) := band_power (q := 2*UpperExponent.Certificate.pole v)
    (by unfold UpperExponent.Certificate.pole; positivity) g i
  have O (v : ℚ) := band_power (q := 2*UpperExponent.Certificate.opposite v)
    (by unfold UpperExponent.Certificate.opposite; positivity) g i
  have Px := P x
  have Py := P y
  have Ox := O x
  have Oy := O y
  simp only [Bounds.Holds] at C Px Py Ox Oy ⊢
  norm_num [positivePart, pos, ExponentFaces.base, UpperExponent.Certificate.cross,
    UpperExponent.Certificate.pole, UpperExponent.Certificate.opposite,
    crossBase, poleBase, oppositeBase] at C Px Py Ox Oy ⊢
  constructor
  · linarith only [C.1, Px.1, Py.1, Ox.1, Oy.1]
  · linarith only [C.2, Px.2, Py.2, Ox.2, Oy.2]

private theorem neg_sound (g : Band) (i : ℕ) :
    negativePart (g.t i) * scale ≤ neg g i := by
  have h₁ := (band_power (q := 2/3) (by norm_num) g i).2
  have h₂ := (band_power (q := 1/2) (by norm_num) g i).2
  norm_num [negativePart, neg] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

def margin (g : Band) (x y : ℚ) : ℤ :=
  let mid : ℤ := (pos g x y 1).lo
  min (2*mid - (pos g x y 2).hi - neg g 0)
    (min (mid - neg g 1) (2*mid - (pos g x y 0).hi - neg g 2))

def factor (g : Band) : ℕ := (g.power 2 2).hi

def vertexCheck (g : Band) (x y side : ℚ) : Bool :=
  decide ((factor g : ℚ)*side^2 < (margin g x y : ℚ))

theorem vertex_sound {g : Band} {x y side : ℚ} (h : vertexCheck g x y side = true)
    (hd : 0 < g.stride) (hx : 0 < (x:ℝ)) (hy : 0 < (y:ℝ)) {s : ℝ}
    (hspos : 0 < s) (hs : s/2 ∈ Set.Icc (g.t 0 : ℝ) (g.t 2 : ℝ)) :
    (side:ℝ)^2 < theta s x y := by
  let d : ℝ := g.stride / 2^g.k
  have hd' : 0 < d := div_pos (Nat.cast_pos.mpr hd) (by positivity)
  have hm : (g.t 1 : ℝ) = g.t 0 + d := by push_cast [Band.t, Band.num, d]; ring
  have hb : (g.t 2 : ℝ) = g.t 0 + 2*d := by push_cast [Band.t, Band.num, d]; ring
  let u : ℝ := margin g x y
  have h₀ : u ≤ 2*((pos g x y 1).lo:ℝ) - (pos g x y 2).hi - neg g 0 := by
    simp only [u, margin, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    exact min_le_left _ _
  have h₁ : u ≤ ((pos g x y 1).lo:ℝ) - neg g 1 := by
    simp only [u, margin, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : u ≤ 2*((pos g x y 1).lo:ℝ) - (pos g x y 0).hi - neg g 2 := by
    simp only [u, margin, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hdsc : (0:ℝ) < scale := by norm_num [scale]
  have hp := (part_convex hx hy).smul hdsc.le
  have hn := neg_convex.smul hdsc.le
  have hg := gap hp hn (a := (g.t 0 : ℝ)) (t := s/2) (u := u) hd' (by rwa [← hb])
    (by change u ≤ 2*((scale:ℝ)*positivePart x y _) - _*positivePart x y _ - _*negativePart _
        rw [← hm, ← hb]
        linarith only [h₀,(pos_sound g x y 1).1,(pos_sound g x y 2).2,neg_sound g 0])
    (by change u ≤ (scale:ℝ)*positivePart x y _ - _*negativePart _
        rw [← hm]
        linarith only [h₁,(pos_sound g x y 1).1,neg_sound g 1])
    (by change u ≤ 2*((scale:ℝ)*positivePart x y _) - _*positivePart x y _ - _*negativePart _
        rw [← hm, ← hb]
        linarith only [h₂,(pos_sound g x y 1).1,(pos_sound g x y 0).2,neg_sound g 2])
  change u ≤ (scale:ℝ)*positivePart x y (s/2) - scale*negativePart (s/2) at hg
  rw [← mul_sub, ← normalized_parts, ExponentFaces.normalized_eq hx hy (by linarith),
    show 2*(s/2) = s by ring] at hg
  have hf : (2:ℝ)^(s/2) * scale ≤ factor g := by
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) hs.2)
      hdsc.le).trans (by simpa [factor] using (band_power (q := 2) (by norm_num) g 2).2)
  have hl : (factor g : ℝ)*(side:ℝ)^2 < u := by
    dsimp only [u]
    exact_mod_cast (of_decide_eq_true h : (factor g:ℚ)*side^2 < margin g x y)
  have hg' := (mul_le_mul_of_nonneg_right hf (sq_nonneg (side:ℝ))).trans_lt (hl.trans_le hg)
  apply lt_of_mul_lt_mul_left (a := (2:ℝ)^(s/2)*scale) _ (by positivity)
  exact hg'.trans_eq (by ring)

def leafCheck (g : Band) (b : Box) : Bool :=
  decide (0 < g.stride ∧ 13 ≤ b.lo ∧ b.hi ≤ 16 ∧ b.lo = 2*g.t 0 ∧ b.hi = 2*g.t 2 ∧ 0 ≤ b.side ∧
    43/64 ≤ b.x ∧ b.x + b.side ≤ 1 ∧ 43/64 ≤ b.y ∧ b.y + b.side ≤ 1) &&
    vertexCheck g b.x b.y b.side && vertexCheck g b.x (b.y+b.side) b.side &&
    vertexCheck g (b.x+b.side) b.y b.side && vertexCheck g (b.x+b.side) (b.y+b.side) b.side

theorem leaf_sound {g : Band} {b : Box} (h : leafCheck g b = true) : PositiveOn b := by
  simp only [leafCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hd,hlo,hhi,ha,hb,hside,hxl,hxr,hyl,hyr⟩,v00⟩,v01⟩,v10⟩,v11⟩ := h
  intro boxes s x y h
  have hsbox : (b.lo:ℝ) ≤ s ∧ s ≤ (b.hi:ℝ) := h.1
  have hs' : s ∈ Set.Icc (13 : ℝ) 16 :=
    ⟨(Rat.cast_le.mpr hlo).trans hsbox.1, hsbox.2.trans (Rat.cast_le.mpr hhi)⟩
  have hspos : 0 < s := by linarith [hs'.1]
  rw [ha, hb] at hsbox
  push_cast at hsbox
  have hs : s/2 ∈ Set.Icc (g.t 0 : ℝ) (g.t 2 : ℝ) := ⟨by linarith [hsbox.1], by linarith [hsbox.2]⟩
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
    · exact vertex_sound v00 hd (by linarith) (by linarith) hspos hs
    · simpa using vertex_sound v01 hd (by linarith) (by push_cast; linarith) hspos hs
    · simpa using vertex_sound v10 hd (by push_cast; linarith) (by linarith) hspos hs
    · simpa using vertex_sound v11 hd (by push_cast; linarith) (by push_cast; linarith) hspos hs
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

structure Vertex where
  x : ℕ
  y : ℕ
  side : ℕ
  deriving Inhabited

def grid (k : ℕ) : ℚ := k / 65536

def Vertex.check (g : Band) (v : Vertex) := vertexCheck g (grid v.x) (grid v.y) (grid v.side)

abbrev Table := Array (Array Vertex)

def Table.valid (vs : Table) (g : Band) : Bool := vs.all (fun chunk => chunk.all (Vertex.check g))

def rowAt (vs : Table) (i : ℕ) := (vs.getD (i / 32) #[]).getD (i % 32) default

def references (vs : Table) (i : ℕ) (x y s : ℚ) : Bool :=
  let v := rowAt vs i
  decide (i/32 < vs.size ∧ i%32 < (vs.getD (i/32) #[]).size ∧
    grid v.x = x ∧ grid v.y = y ∧ 0 ≤ s ∧ s ≤ grid v.side)

private theorem reference_sound {g : Band} {vs : Table} (hv : vs.valid g = true) {i : ℕ} {x y s : ℚ}
    (hi : references vs i x y s = true) : vertexCheck g x y s = true := by
  obtain ⟨hc, hr, hx, hy, hs, hle⟩ := of_decide_eq_true hi
  have hchunk : (vs.getD (i/32) #[]).all (Vertex.check g) = true := by
    simpa [Array.getD, hc] using Array.all_eq_true.mp hv (i/32) hc
  have hrow : Vertex.check g (rowAt vs i) = true := by
    unfold rowAt
    rw [← Array.getElem_eq_getD (h := hr)]
    exact Array.all_eq_true.mp hchunk (i%32) hr
  change vertexCheck g (grid (rowAt vs i).x) (grid (rowAt vs i).y) (grid (rowAt vs i).side) = true at hrow
  change grid (rowAt vs i).x = x at hx
  change grid (rowAt vs i).y = y at hy
  rw [hx,hy] at hrow
  apply decide_eq_true
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hle 2) (Nat.cast_nonneg _)).trans_lt
    (of_decide_eq_true hrow)

/-- Each leaf lists four references in the order (left,bottom), (left,top),
(right,bottom), (right,top). A diagonal node reuses the reflected child. -/
inductive Cover where
  | leaf (v00 v01 v10 v11 : ℕ)
  | four (ll ul lr ur : Cover)
  | three (ll ul ur : Cover)

def Cover.check (g : Band) (vs : Table) (b : Box) : Cover → Bool
  | .leaf i j k l =>
    decide (0 < g.stride ∧ 13 ≤ b.lo ∧ b.hi ≤ 16 ∧ b.lo = 2*g.t 0 ∧ b.hi = 2*g.t 2 ∧ 0 ≤ b.side ∧
      43/64 ≤ b.x ∧ b.x + b.side ≤ 1 ∧ 43/64 ≤ b.y ∧ b.y + b.side ≤ 1) &&
    references vs i b.x b.y b.side && references vs j b.x (b.y+b.side) b.side &&
    references vs k (b.x+b.side) b.y b.side && references vs l (b.x+b.side) (b.y+b.side) b.side
  | .four ll ul lr ur => ll.check g vs (b.quarter false false) && ul.check g vs (b.quarter false true) &&
    lr.check g vs (b.quarter true false) && ur.check g vs (b.quarter true true)
  | .three ll ul ur => decide (b.x = b.y ∧ 0 < b.x ∧ 0 < b.lo ∧ 0 ≤ b.side) &&
    ll.check g vs (b.quarter false false) && ul.check g vs (b.quarter false true) && ur.check g vs (b.quarter true true)

theorem cover_sound {g : Band} {vs : Table} (hv : vs.valid g = true) {b : Box} {c : Cover}
    (hc : c.check g vs b = true) : PositiveOn b := by
  induction c generalizing b with
  | leaf i j k l =>
    simp only [Cover.check, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨h,hi⟩,hj⟩,hk⟩,hl⟩ := hc
    apply leaf_sound (g := g)
    simpa only [leafCheck, Bool.and_eq_true] using
      And.intro (And.intro (And.intro (And.intro h (reference_sound hv hi))
        (reference_sound hv hj)) (reference_sound hv hk)) (reference_sound hv hl)
  | four _ _ _ _ a b' c d =>
    simp only [Cover.check, Bool.and_eq_true] at hc
    exact PositiveOn.quarter (a hc.1.1.1) (b' hc.1.1.2) (c hc.1.2) (d hc.2)
  | three _ _ _ a b' c =>
    simp only [Cover.check, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact diagonalQuarter hc.1.1.1 (a hc.1.1.2) (b' hc.1.2) (c hc.2)

end FivePointEnergy.Tasks.G4.Task_G4_4.Secant
