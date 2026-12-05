module

public import FivePointEnergy.TaskStatements.Numerics.G4
public import FivePointEnergy.Shared.PowerLogBounds
import FivePointEnergy.Tasks.G4.Task_G4_1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Kernel-replayed closed boxes for the upper exponent slice of Critical II. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G4.Task_G4_4.UpperExponent.Certificate

open FivePointEnergy.TaskStatements.G4
open FivePointEnergy.TaskStatements.Numerics.G4

/-- Dyadic subdivisions are formed in the rationals, then transported to closed real boxes. -/
structure Box where
  lo : ℚ
  hi : ℚ
  x : ℚ
  y : ℚ
  side : ℚ

def root : Box := ⟨59 / 4, 15, 43 / 64, 43 / 64, 21 / 64⟩

noncomputable def Box.real (b : Box) : ClosedBox := ⟨b.lo, b.hi, b.x, b.y, b.side⟩

def Box.bisect (b : Box) (upper : Bool) : Box :=
  let m := (b.lo + b.hi) / 2
  if upper then { b with lo := m } else { b with hi := m }

def Box.quarter (b : Box) (right top : Bool) : Box :=
  let h := b.side / 2
  { b with x := if right then b.x + h else b.x
           y := if top then b.y + h else b.y
           side := h }

private theorem Box.real_bisect (b : Box) (upper : Bool) :
    (b.bisect upper).real = b.real.bisectExponent upper := by
  cases upper <;> simp [Box.bisect, Box.real, ClosedBox.bisectExponent]

private theorem Box.real_quarter (b : Box) (right top : Bool) :
    (b.quarter right top).real = b.real.quarterSquare right top := by
  cases right <;> cases top <;> simp [Box.quarter, Box.real, ClosedBox.quarterSquare]

def Box.domainCheck (b : Box) : Bool :=
  decide (13 ≤ b.lo ∧ b.lo ≤ b.hi ∧ b.hi ≤ 16 ∧ 0 ≤ b.side ∧
    43 / 64 ≤ b.x ∧ b.x + b.side ≤ 1 ∧ 43 / 64 ≤ b.y ∧ b.y + b.side ≤ 1)

private theorem Box.admissible_of_check {b : Box} (h : b.domainCheck = true) :
    b.real.Admissible := by
  obtain ⟨hl, hlh, hh, hh₀, hx₀, hx₁, hy₀, hy₁⟩ := of_decide_eq_true h
  have hl' : (13 : ℝ) ≤ b.lo := by exact_mod_cast hl
  have hlh' : (b.lo : ℝ) ≤ b.hi := by exact_mod_cast hlh
  have hh' : (b.hi : ℝ) ≤ 16 := by exact_mod_cast hh
  have hh₀' : (0 : ℝ) ≤ b.side := by exact_mod_cast hh₀
  have hx₀' : (43 / 64 : ℝ) ≤ b.x := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_le.mpr hx₀ : ((43 / 64 : ℚ) : ℝ) ≤ (b.x : ℝ))
  have hx₁' : (b.x : ℝ) + b.side ≤ 1 := by exact_mod_cast hx₁
  have hy₀' : (43 / 64 : ℝ) ≤ b.y := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_le.mpr hy₀ : ((43 / 64 : ℚ) : ℝ) ≤ (b.y : ℝ))
  have hy₁' : (b.y : ℝ) + b.side ≤ 1 := by exact_mod_cast hy₁
  simp only [ClosedBox.Admissible, Box.real, broadInterval, Set.mem_Icc]
  exact ⟨⟨hl', hlh'.trans hh'⟩, ⟨hl'.trans hlh', hh'⟩, hlh', hh₀',
    ⟨hx₀', by linarith⟩, ⟨by linarith, hx₁'⟩, ⟨hy₀', by linarith⟩, ⟨by linarith, hy₁'⟩⟩

def scale : ℚ := 281474976710656  -- 2^48

/-- A C-2 enclosure of `base ^ exponent`, with endpoints in units of `2^-48`. -/
structure PowerRow where
  base : ℚ
  exponent : ℚ
  lower : ℤ
  upper : ℤ
  deriving Inhabited

def PowerRow.check (row : PowerRow) : Bool :=
  rpowPointCheck row.base row.exponent.num row.exponent.den
    (row.lower / scale) (row.upper / scale)

private theorem PowerRow.sound {row : PowerRow} (h : row.check = true) :
    (row.base : ℝ) ^ (row.exponent : ℝ) ∈
      Set.Icc ((row.lower : ℝ) / (scale : ℝ)) ((row.upper : ℝ) / (scale : ℝ)) := by
  have he : (row.exponent : ℝ) = (row.exponent.num : ℝ) / row.exponent.den :=
    Rat.cast_def _
  rw [he]
  simpa only [Rat.cast_div, Rat.cast_intCast] using rpowPointCheck_sound h

abbrev PowerTable := Array (Array PowerRow)

/-- Fixed-width chunks keep index lookup short in kernel reduction. -/
def powerChunkSize : ℕ := 64

def PowerTable.check (powers : PowerTable) : Bool :=
  powers.toList.all (fun rows => rows.all PowerRow.check)

def powerChunk (powers : PowerTable) (idx : Nat) : Array PowerRow :=
  powers.getD (idx / powerChunkSize) #[]

def powerAt (powers : PowerTable) (idx : Nat) : PowerRow :=
  (powerChunk powers idx).getD (idx % powerChunkSize) default

def checkKey (powers : PowerTable) (idx : Nat) (q u : ℚ) : Bool :=
  let row := powerAt powers idx
  decide (idx / powerChunkSize < powers.size ∧ idx % powerChunkSize < (powerChunk powers idx).size ∧
    row.base = q ∧ row.exponent = u)

private theorem powerAt_sound {powers : PowerTable} (checked : powers.check = true)
    {idx : Nat} {q u : ℚ} (key : checkKey powers idx q u = true) :
    (q : ℝ) ^ (u : ℝ) ∈ Set.Icc
      (((powerAt powers idx).lower : ℝ) / (scale : ℝ))
      (((powerAt powers idx).upper : ℝ) / (scale : ℝ)) := by
  obtain ⟨hi, hj, hq, hu⟩ := of_decide_eq_true key
  have htable : powers.all (fun rows => rows.all PowerRow.check) = true := by
    simpa only [PowerTable.check, Array.all_toList] using checked
  have hchunk : (powerChunk powers idx).all PowerRow.check = true := by
    simpa [powerChunk, Array.getD, hi] using (Array.all_eq_true.mp htable (idx / powerChunkSize) hi)
  have hrow : (powerAt powers idx).check = true := by
    simpa [powerAt, Array.getD, hj] using (Array.all_eq_true.mp hchunk (idx % powerChunkSize) hj)
  rw [← hq, ← hu]
  exact PowerRow.sound hrow

def opposite (x : ℚ) : ℚ := (1 + x ^ 2) ^ 2 / (16 * x ^ 2)
def pole (x : ℚ) : ℚ := (1 + x ^ 2) / 4
def cross (x y : ℚ) : ℚ := (1 + x ^ 2) * (1 + y ^ 2) / (4 * (x ^ 2 + y ^ 2))

/-- Vertex coordinates and the eight power-table indices in the energy difference.
The last field is a lower bound for that difference, in units of `2^-48`. -/
structure VertexRow where
  s : ℚ
  x : ℚ
  y : ℚ
  oppositeX : Nat
  oppositeY : Nat
  poleX : Nat
  poleY : Nat
  crossXY : Nat
  half : Nat
  third : Nat
  quarter : Nat
  lower : ℤ
  deriving Inhabited

def VertexRow.weightedLower (v : VertexRow) (powers : PowerTable) : ℤ :=
  let lower i := (powerAt powers i).lower
  let upper i := (powerAt powers i).upper
  lower v.oppositeX + lower v.oppositeY + 2 * lower v.poleX + 2 * lower v.poleY +
    4 * lower v.crossXY - (6 * upper v.half + 3 * upper v.third + upper v.quarter)

def VertexRow.check (powers : PowerTable) (v : VertexRow) : Bool :=
  let key i q := checkKey powers i q (v.s / 2)
  key v.oppositeX (opposite v.x) && key v.oppositeY (opposite v.y) &&
  key v.poleX (pole v.x) && key v.poleY (pole v.y) &&
  key v.crossXY (cross v.x v.y) && key v.half (1 / 2) && key v.third (1 / 3) &&
  key v.quarter (1 / 4) && decide (v.lower = v.weightedLower powers)

private theorem VertexRow.sound {powers : PowerTable} (hp : powers.check = true)
    {v : VertexRow} (hc : v.check powers = true)
    (hs : (0 : ℝ) < v.s) (hx : (0 : ℝ) < v.x) (hy : (0 : ℝ) < v.y) :
    (v.lower : ℝ) / (scale : ℝ) ≤ theta v.s v.x v.y := by
  simp only [VertexRow.check, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hax, hay⟩, hbx⟩, hby⟩, hcxy⟩, h₂⟩, h₃⟩, h₄⟩, hv⟩ := hc
  have ax := (powerAt_sound hp hax).1
  have ay := (powerAt_sound hp hay).1
  have bx := (powerAt_sound hp hbx).1
  have by' := (powerAt_sound hp hby).1
  have cxy := (powerAt_sound hp hcxy).1
  have e₂ := (powerAt_sound hp h₂).2
  have e₃ := (powerAt_sound hp h₃).2
  have e₄ := (powerAt_sound hp h₄).2
  simp only [opposite, pole, cross, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_one,
    Rat.cast_pow, Rat.cast_ofNat] at ax ay bx by' cxy e₂ e₃ e₄
  rw [of_decide_eq_true hv, theta, Task_G4_1.axis_energy _ _ _ hs hx hy,
    Task_G4_1.tbp_energy_riesz _ hs, otherPairEnergy]
  push_cast [VertexRow.weightedLower]
  norm_num [scale, oppositeBase, poleBase, crossBase] at ax ay bx by' cxy e₂ e₃ e₄ ⊢
  linarith only [ax, ay, bx, by', cxy, e₂, e₃, e₄]

def vertexAt (vertices : Array VertexRow) (idx : Nat) : VertexRow :=
  vertices.getD idx default

def checkVertex (vertices : Array VertexRow) (idx : Nat) (s x y rem : ℚ) : Bool :=
  let v := vertexAt vertices idx
  decide (idx < vertices.size ∧ v.s = s ∧
    ((v.x = x ∧ v.y = y) ∨ (v.x = y ∧ v.y = x)) ∧ rem < v.lower / scale)

private theorem checkVertex_sound {powers : PowerTable} {vertices : Array VertexRow}
    (hp : powers.check = true) (hv : vertices.all (VertexRow.check powers) = true)
    {idx : Nat} {s x y rem : ℚ} (hc : checkVertex vertices idx s x y rem = true)
    (hs : (0 : ℝ) < s) (hx : (0 : ℝ) < x) (hy : (0 : ℝ) < y) :
    (rem : ℝ) < theta (s : ℝ) (x : ℝ) (y : ℝ) := by
  obtain ⟨hi, hvs, hxy, hr⟩ := of_decide_eq_true hc
  have hc : (vertexAt vertices idx).check powers = true := by
    simpa [vertexAt, Array.getD, hi] using (Array.all_eq_true.mp hv idx hi)
  have hr' : (rem : ℝ) < ((vertexAt vertices idx).lower : ℝ) / (scale : ℝ) := by
    exact_mod_cast hr
  have hs' : (0 : ℝ) < (vertexAt vertices idx).s := by rwa [hvs]
  rcases hxy with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have h := VertexRow.sound hp hc hs' (by rwa [h₁]) (by rwa [h₂])
    rw [hvs, h₁, h₂] at h
    exact hr'.trans_le h
  · have h := VertexRow.sound hp hc hs' (by rwa [h₁]) (by rwa [h₂])
    rw [hvs, h₁, h₂, theta, Task_G4_1.axisEnergy_symm _ _ _ hs hy hx, ← theta] at h
    exact hr'.trans_le h

def both (f : Bool → Bool) : Bool := f false && f true

private theorem both_sound {f : Bool → Bool} (h : both f = true) (b : Bool) : f b = true := by
  have h' := Bool.and_eq_true_iff.mp h
  cases b
  · exact h'.1
  · exact h'.2

def select (which : Bool) (lo hi : ℚ) : ℚ := if which then hi else lo
def cornerIndex (s x y : Bool) : Nat := 4 * s.toNat + 2 * x.toNat + y.toNat

def Box.margin (b : Box) : ℚ := (b.hi - b.lo) ^ 2 / 512 + b.side ^ 2

def checkLeaf (b : Box) (vertices : Array VertexRow) (corners : Array Nat) : Bool :=
  b.domainCheck && both (fun si => both (fun xi => both (fun yi =>
    checkVertex vertices (corners.getD (cornerIndex si xi yi) 0)
      (select si b.lo b.hi) (select xi b.x (b.x + b.side)) (select yi b.y (b.y + b.side))
      b.margin)))

private theorem mem_pair (a b t : ℝ) (h : t ∈ ({a, b} : Set ℝ)) :
    ∃ choice : Bool, t = (if choice then b else a) := by
  rcases h with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

private theorem cast_select (b : Bool) (x y : ℚ) :
    (select b x y : ℝ) = if b then (y : ℝ) else (x : ℝ) := by cases b <;> rfl

private theorem vertexMargin_of_check {b : Box} {powers : PowerTable} {vertices : Array VertexRow}
    {corners : Array Nat} (hp : powers.check = true)
    (hv : vertices.all (VertexRow.check powers) = true) (hc : checkLeaf b vertices corners = true) :
    b.real.VertexMargin := by
  obtain ⟨hd, hm⟩ := Bool.and_eq_true_iff.mp hc
  have ⟨hs₀, hs₁, _, _, hx₀, hx₁, hy₀, hy₁⟩ := Box.admissible_of_check hd
  intro s hs x hx y hy
  rcases mem_pair _ _ _ hs with ⟨si, rfl⟩
  rcases mem_pair _ _ _ hx with ⟨xi, rfl⟩
  rcases mem_pair _ _ _ hy with ⟨yi, rfl⟩
  have spos : 0 < (select si b.lo b.hi : ℝ) := by
    rw [cast_select]
    cases si
    · exact lt_of_lt_of_le (by norm_num) hs₀.1
    · exact lt_of_lt_of_le (by norm_num) hs₁.1
  have xpos : 0 < (select xi b.x (b.x + b.side) : ℝ) := by
    rw [cast_select, Rat.cast_add]
    cases xi
    · exact lt_of_lt_of_le (by norm_num) hx₀.1
    · exact lt_of_lt_of_le (by norm_num) hx₁.1
  have ypos : 0 < (select yi b.y (b.y + b.side) : ℝ) := by
    rw [cast_select, Rat.cast_add]
    cases yi
    · exact lt_of_lt_of_le (by norm_num) hy₀.1
    · exact lt_of_lt_of_le (by norm_num) hy₁.1
  have h := checkVertex_sound hp hv (both_sound (both_sound (both_sound hm si) xi) yi) spos xpos ypos
  simpa only [Box.margin, Box.real, cast_select, Rat.cast_add, Rat.cast_div, Rat.cast_sub,
    Rat.cast_pow, Rat.cast_ofNat] using h

/-- A leaf gives the eight vertex indices. Internal nodes describe a full closed partition. -/
inductive Tree where
  | leaf (corners : Array Nat)
  | bisect (lower upper : Tree)
  | quarter (lowerLeft upperLeft lowerRight upperRight : Tree)

def Tree.check (vertices : Array VertexRow) (b : Box) : Tree → Bool
  | .leaf corners => checkLeaf b vertices corners
  | .bisect low high =>
      low.check vertices (b.bisect false) && high.check vertices (b.bisect true)
  | .quarter ll ul lr ur =>
      ll.check vertices (b.quarter false false) && ul.check vertices (b.quarter false true) &&
      lr.check vertices (b.quarter true false) && ur.check vertices (b.quarter true true)

def PositiveOn (b : Box) : Prop :=
  BoxResults → ∀ s x y : ℝ, b.real.Contains s x y → 0 < theta s x y

protected theorem PositiveOn.bisect {b : Box}
    (low : PositiveOn (b.bisect false)) (high : PositiveOn (b.bisect true)) : PositiveOn b := by
  intro boxes s x y h
  obtain ⟨upper, hu⟩ := boxes.bisectCovers b.real s x y h
  rw [← b.real_bisect] at hu
  cases upper
  · exact low boxes s x y hu
  · exact high boxes s x y hu

protected theorem PositiveOn.quarter {b : Box}
    (ll : PositiveOn (b.quarter false false)) (ul : PositiveOn (b.quarter false true))
    (lr : PositiveOn (b.quarter true false)) (ur : PositiveOn (b.quarter true true)) : PositiveOn b := by
  intro boxes s x y h
  obtain ⟨right, top, hcorner⟩ := boxes.quarterCovers b.real s x y h
  rw [← b.real_quarter] at hcorner
  cases right <;> cases top
  · exact ll boxes s x y hcorner
  · exact ul boxes s x y hcorner
  · exact lr boxes s x y hcorner
  · exact ur boxes s x y hcorner

/-- Check vertex references and leaf margins using the shared power table. -/
def check (b : Box) (powers : PowerTable) (vertices : Array VertexRow) (tree : Tree) : Bool :=
  vertices.toList.all (VertexRow.check powers) && tree.check vertices b

theorem sound {b : Box} {powers : PowerTable} {vertices : Array VertexRow} {tree : Tree}
    (hp : powers.check = true) (hc : check b powers vertices tree = true) : PositiveOn b := by
  obtain ⟨hv, ht⟩ := Bool.and_eq_true_iff.mp hc
  simp only [Array.all_toList] at hv
  clear hc
  induction tree generalizing b with
  | leaf corners =>
      intro boxes s x y h
      exact boxes.positive b.real (Box.admissible_of_check (Bool.and_eq_true_iff.mp ht).1)
        (vertexMargin_of_check hp hv ht) s x y h
  | bisect low high ih₁ ih₂ =>
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp ht
      exact PositiveOn.bisect (ih₁ h₁) (ih₂ h₂)
  | quarter ll ul lr ur ih₁ ih₂ ih₃ ih₄ =>
      simp only [Tree.check, Bool.and_eq_true] at ht
      obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := ht
      exact PositiveOn.quarter (ih₁ h₁) (ih₂ h₂) (ih₃ h₃) (ih₄ h₄)

end FivePointEnergy.Tasks.G4.Task_G4_4.UpperExponent.Certificate
