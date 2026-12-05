module

public import FivePointEnergy.Tasks.G2.Task_G2_N.Evaluation
public import FivePointEnergy.Tasks.G2.Task_G2_6.Energy
public import FivePointEnergy.Tasks.G2.Task_G2_1
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # G2-N: the cubic local energy as ten selected term lists

By G2-1 the local energy of `G₃` is the sum of `northBase ^ 3` over the four planar points and of
`pairBase ^ 3` over the six pairs (`avatarEnergy_G3`). Each summand is `evalTerms L ∘ selMap sel`,
where `L` is `N3` (four terms) or `P3` (63 terms) and `sel` reads the coordinates of the points
involved (G2-6).

* `mixedPartial_sel` writes a mixed partial of a selected term as the derived list along the
  located word, or `0` when the word uses a coordinate the term does not read.
* `cubicVal_sound` turns the integer evaluation `cubicVal` into the exact mixed partials of the
  cubic energy at the centre, `K · ∂ᴵE(ξ₀) = A + B √3` with `K = 4^16 · 3^14`.
* `abs_mixedPartial_cubic_le` is the uniform bound `weight · ∏_{j<m} 4(3 + j)` of `Powers123`,
  summed over the ten terms.
-/

@[expose] public section

open scoped BigOperators

namespace FivePointEnergy.Tasks.G2.Task_G2_N

open FivePointEnergy FivePointEnergy.Contracts FivePointEnergy.TaskStatements.G2
open FivePointEnergy.Tasks.G2.Task_G2_6.Energy (src pick selMap selMap_apply
  selMap_coordDirection_some selMap_coordDirection_none)
open FivePointEnergy.Tasks.G2.Task_G2_6.Powers123 (evalTerms_nil evalTerms_cons weight Good
  GoodTerm deriveTerms_bound abs_evalTerms_le)

/-! ### The two cubed bases -/

/-- `pairBase ^ 3 = 64 (1 + 2ac + 2bd + (a² + b²)(c² + d²))³ / (D₁³ D₂³)` as 63 terms. -/
def P3 : List DerivativeTerm :=
    [⟨64, ![0, 0, 0, 0], 3, 3⟩, ⟨384, ![0, 1, 0, 1], 3, 3⟩, ⟨960, ![0, 2, 0, 2], 3, 3⟩,
     ⟨192, ![0, 2, 2, 0], 3, 3⟩, ⟨1280, ![0, 3, 0, 3], 3, 3⟩, ⟨768, ![0, 3, 2, 1], 3, 3⟩,
     ⟨960, ![0, 4, 0, 4], 3, 3⟩, ⟨1152, ![0, 4, 2, 2], 3, 3⟩, ⟨192, ![0, 4, 4, 0], 3, 3⟩,
     ⟨384, ![0, 5, 0, 5], 3, 3⟩, ⟨768, ![0, 5, 2, 3], 3, 3⟩, ⟨384, ![0, 5, 4, 1], 3, 3⟩,
     ⟨64, ![0, 6, 0, 6], 3, 3⟩, ⟨192, ![0, 6, 2, 4], 3, 3⟩, ⟨192, ![0, 6, 4, 2], 3, 3⟩,
     ⟨64, ![0, 6, 6, 0], 3, 3⟩, ⟨384, ![1, 0, 1, 0], 3, 3⟩, ⟨1536, ![1, 1, 1, 1], 3, 3⟩,
     ⟨2304, ![1, 2, 1, 2], 3, 3⟩, ⟨768, ![1, 2, 3, 0], 3, 3⟩, ⟨1536, ![1, 3, 1, 3], 3, 3⟩,
     ⟨1536, ![1, 3, 3, 1], 3, 3⟩, ⟨384, ![1, 4, 1, 4], 3, 3⟩, ⟨768, ![1, 4, 3, 2], 3, 3⟩,
     ⟨384, ![1, 4, 5, 0], 3, 3⟩, ⟨192, ![2, 0, 0, 2], 3, 3⟩, ⟨960, ![2, 0, 2, 0], 3, 3⟩,
     ⟨768, ![2, 1, 0, 3], 3, 3⟩, ⟨2304, ![2, 1, 2, 1], 3, 3⟩, ⟨1152, ![2, 2, 0, 4], 3, 3⟩,
     ⟨2304, ![2, 2, 2, 2], 3, 3⟩, ⟨1152, ![2, 2, 4, 0], 3, 3⟩, ⟨768, ![2, 3, 0, 5], 3, 3⟩,
     ⟨1536, ![2, 3, 2, 3], 3, 3⟩, ⟨768, ![2, 3, 4, 1], 3, 3⟩, ⟨192, ![2, 4, 0, 6], 3, 3⟩,
     ⟨576, ![2, 4, 2, 4], 3, 3⟩, ⟨576, ![2, 4, 4, 2], 3, 3⟩, ⟨192, ![2, 4, 6, 0], 3, 3⟩,
     ⟨768, ![3, 0, 1, 2], 3, 3⟩, ⟨1280, ![3, 0, 3, 0], 3, 3⟩, ⟨1536, ![3, 1, 1, 3], 3, 3⟩,
     ⟨1536, ![3, 1, 3, 1], 3, 3⟩, ⟨768, ![3, 2, 1, 4], 3, 3⟩, ⟨1536, ![3, 2, 3, 2], 3, 3⟩,
     ⟨768, ![3, 2, 5, 0], 3, 3⟩, ⟨192, ![4, 0, 0, 4], 3, 3⟩, ⟨1152, ![4, 0, 2, 2], 3, 3⟩,
     ⟨960, ![4, 0, 4, 0], 3, 3⟩, ⟨384, ![4, 1, 0, 5], 3, 3⟩, ⟨768, ![4, 1, 2, 3], 3, 3⟩,
     ⟨384, ![4, 1, 4, 1], 3, 3⟩, ⟨192, ![4, 2, 0, 6], 3, 3⟩, ⟨576, ![4, 2, 2, 4], 3, 3⟩,
     ⟨576, ![4, 2, 4, 2], 3, 3⟩, ⟨192, ![4, 2, 6, 0], 3, 3⟩, ⟨384, ![5, 0, 1, 4], 3, 3⟩,
     ⟨768, ![5, 0, 3, 2], 3, 3⟩, ⟨384, ![5, 0, 5, 0], 3, 3⟩, ⟨64, ![6, 0, 0, 6], 3, 3⟩,
     ⟨192, ![6, 0, 2, 4], 3, 3⟩, ⟨192, ![6, 0, 4, 2], 3, 3⟩, ⟨64, ![6, 0, 6, 0], 3, 3⟩]

/-- `northBase ^ 3` as four terms in the first two coordinates. -/
def N3 : List DerivativeTerm :=
    [⟨64, ![0, 6, 0, 0], 3, 0⟩, ⟨192, ![2, 4, 0, 0], 3, 0⟩, ⟨192, ![4, 2, 0, 0], 3, 0⟩,
     ⟨64, ![6, 0, 0, 0], 3, 0⟩]

theorem weight_P3 : weight P3 = 46656 := by decide

theorem weight_N3 : weight N3 = 512 := by decide

theorem good_P3 : Good 3 P3 := by
  unfold Good GoodTerm DerivativeTerm.degreeOK
  decide

theorem good_N3 : Good 3 N3 := by
  unfold Good GoodTerm DerivativeTerm.degreeOK
  decide

theorem evalTerms_P3 (y : Coord 4) : evalTerms P3 y = pairBase (y 0) (y 1) (y 2) (y 3) ^ 3 := by
  have hD : (1 + y 0 ^ 2 + y 1 ^ 2 : ℝ) ≠ 0 := by positivity
  have hE : (1 + y 2 ^ 2 + y 3 ^ 2 : ℝ) ≠ 0 := by positivity
  simp only [P3, evalTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    DerivativeTerm.eval, Fin.prod_univ_four, pairBase]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, pow_zero, pow_one, one_mul, mul_one, Int.cast_ofNat]
  field_simp
  ring

theorem evalTerms_N3 (y : Coord 4) : evalTerms N3 y = northBase (y 0) (y 1) ^ 3 := by
  have hD : (1 + y 0 ^ 2 + y 1 ^ 2 : ℝ) ≠ 0 := by positivity
  simp only [N3, evalTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    DerivativeTerm.eval, Fin.prod_univ_four, northBase]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, pow_zero, one_mul, mul_one, Int.cast_ofNat]
  field_simp
  ring

/-! ### The ten selected terms -/

/-- The coordinates read by the north-pole term of point `i`. -/
def nsel (i : Fin 4) : Fin 4 → Option (Fin 7) := ![src i 0, src i 1, none, none]

/-- The coordinates read by the pair term of points `i` and `j`. -/
def psel (i j : Fin 4) : Fin 4 → Option (Fin 7) := ![src i 0, src i 1, src j 0, src j 1]

/-- A term of the energy: the coordinates it reads, its list, the centre point it is evaluated
at, and the coordinates that vanish there. -/
structure TermData where
  sel : Fin 4 → Option (Fin 7)
  L : List DerivativeTerm
  pt : CPoint
  z : Fin 4 → Bool

/-- The four north-pole terms and the six pair terms. The centre has the planar points `(1, 0)`,
`(0, -√3/3)`, `(-1, 0)` and `(0, √3/3)`. -/
def terms : List TermData :=
  [⟨nsel 0, N3, ⟨![1, 0, 0, 0], ![false, false, false, false], 2, 4⟩,
     ![false, true, true, true]⟩,
   ⟨nsel 1, N3, ⟨![0, -1, 0, 0], ![false, true, false, false], 3, 4⟩,
     ![true, false, true, true]⟩,
   ⟨nsel 2, N3, ⟨![-1, 0, 0, 0], ![false, false, false, false], 2, 4⟩,
     ![false, true, true, true]⟩,
   ⟨nsel 3, N3, ⟨![0, 1, 0, 0], ![false, true, false, false], 3, 4⟩,
     ![true, false, true, true]⟩,
   ⟨psel 0 1, P3, ⟨![1, 0, 0, -1], ![false, false, false, true], 2, 3⟩,
     ![false, true, true, false]⟩,
   ⟨psel 0 2, P3, ⟨![1, 0, -1, 0], ![false, false, false, false], 2, 2⟩,
     ![false, true, false, true]⟩,
   ⟨psel 0 3, P3, ⟨![1, 0, 0, 1], ![false, false, false, true], 2, 3⟩,
     ![false, true, true, false]⟩,
   ⟨psel 1 2, P3, ⟨![0, -1, -1, 0], ![false, true, false, false], 3, 2⟩,
     ![true, false, false, true]⟩,
   ⟨psel 1 3, P3, ⟨![0, -1, 0, 1], ![false, true, false, true], 3, 3⟩,
     ![true, false, true, false]⟩,
   ⟨psel 2 3, P3, ⟨![-1, 0, 0, 1], ![false, false, false, true], 2, 3⟩,
     ![false, true, true, false]⟩]

noncomputable section

/-- The term as a function of the seven coordinates. -/
def TermData.fn (t : TermData) (q : Coordinates) : ℝ := evalTerms t.L (selMap t.sel q)

/-- The local energy of `G₃` as the sum of the ten terms. -/
def cubic (q : Coordinates) : ℝ := (terms.map fun t => t.fn q).sum

theorem avatarEnergy_G3 (q : Coordinates) : avatarEnergy (G 3) (fromCoordinates q) = cubic q := by
  have hG : ∀ x : ℝ, G 3 (4 - x) = x ^ 3 := fun x => by simp [G]
  rw [avatarEnergy, Task_G2_1.energy_avatar]
  simp only [hG, cubic, terms, TermData.fn, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, evalTerms_N3, evalTerms_P3, Fin.sum_univ_four, Fin.isValue]
  simp [selMap_apply, nsel, psel, src, pick, fromCoordinates]
  ring

theorem contDiff_fn (t : TermData) : ContDiff ℝ ⊤ t.fn :=
  (Task_G2_4.contDiff_evalTerms t.L).comp (selMap t.sel).contDiff

theorem contDiff_sum_fn (ts : List TermData) :
    ContDiff ℝ ⊤ fun q => (ts.map fun t => t.fn q).sum := by
  induction ts with
  | nil => exact contDiff_const
  | cons t ts ih => simpa only [List.map_cons, List.sum_cons] using (contDiff_fn t).add ih

theorem contDiff_cubic : ContDiff ℝ ⊤ cubic := contDiff_sum_fn terms

/-! ### Mixed partials of sums -/

theorem mixedPartial_zero {m : ℕ} (I : Fin m → Fin 7) (q : Coordinates) :
    mixedPartial I (fun _ : Coordinates => (0 : ℝ)) q = 0 := by
  unfold mixedPartial
  simp

theorem mixedPartial_add {m : ℕ} {g h : Coordinates → ℝ} (hg : ContDiff ℝ ⊤ g)
    (hh : ContDiff ℝ ⊤ h) (I : Fin m → Fin 7) (q : Coordinates) :
    mixedPartial I (fun x => g x + h x) q = mixedPartial I g q + mixedPartial I h q := by
  unfold mixedPartial
  have hfun : (fun x => g x + h x) = g + h := rfl
  rw [hfun, iteratedFDeriv_add_apply ((hg.contDiffAt).of_le le_top)
    ((hh.contDiffAt).of_le le_top)]
  rfl

theorem mixedPartial_sum_fn {m : ℕ} (I : Fin m → Fin 7) (q : Coordinates) (ts : List TermData) :
    mixedPartial I (fun q => (ts.map fun t => t.fn q).sum) q =
      (ts.map fun t => mixedPartial I t.fn q).sum := by
  induction ts with
  | nil => simpa using mixedPartial_zero I q
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [mixedPartial_add (contDiff_fn t) (contDiff_sum_fn ts), ih]

end

/-! ### Locating a word in the coordinates of a term -/

/-- The slot of `sel` reading coordinate `m`. -/
def locate (sel : Fin 4 → Option (Fin 7)) (m : Fin 7) : Option (Fin 4) :=
  if sel 0 = some m then some 0 else if sel 1 = some m then some 1 else
    if sel 2 = some m then some 2 else if sel 3 = some m then some 3 else none

/-- The word in the slots of `sel`, if every letter is read by `sel`. -/
def wordLoc (sel : Fin 4 → Option (Fin 7)) : List (Fin 7) → Option (List (Fin 4))
  | [] => some []
  | m :: w =>
    match locate sel m, wordLoc sel w with
    | some r, some rs => some (r :: rs)
    | _, _ => none

theorem locate_some {sel : Fin 4 → Option (Fin 7)} {m : Fin 7} {r : Fin 4}
    (h : locate sel m = some r) : sel r = some m := by
  unfold locate at h
  split_ifs at h <;> simp_all

theorem locate_none {sel : Fin 4 → Option (Fin 7)} {m : Fin 7} (h : locate sel m = none) :
    ∀ r, sel r ≠ some m := by
  unfold locate at h
  intro r
  split_ifs at h with h0 h1 h2 h3
  fin_cases r <;> assumption

theorem wordLoc_ofFn_some {sel : Fin 4 → Option (Fin 7)} :
    ∀ {m : ℕ} (I : Fin m → Fin 7) {w : List (Fin 4)}, wordLoc sel (List.ofFn I) = some w →
      ∃ r : Fin m → Fin 4, (∀ t, sel (r t) = some (I t)) ∧ w = List.ofFn r
  | 0, I, w, h => by
    simp only [List.ofFn_zero, wordLoc, Option.some.injEq] at h
    exact ⟨Fin.elim0, fun t => t.elim0, by simp [← h]⟩
  | m + 1, I, w, h => by
    rw [List.ofFn_succ] at h
    unfold wordLoc at h
    split at h
    · rename_i r rs hr hrs
      simp only [Option.some.injEq] at h
      obtain ⟨r', hr', rfl⟩ := wordLoc_ofFn_some (fun t => I t.succ) hrs
      refine ⟨Fin.cons r r', fun t => ?_, by rw [List.ofFn_succ]; simp [← h]⟩
      cases t using Fin.cases with
      | zero => simpa using locate_some hr
      | succ t => simpa using hr' t
    · simp at h

theorem wordLoc_ofFn_none {sel : Fin 4 → Option (Fin 7)} :
    ∀ {m : ℕ} (I : Fin m → Fin 7), wordLoc sel (List.ofFn I) = none →
      ∃ t, ∀ r, sel r ≠ some (I t)
  | 0, I, h => by simp [wordLoc] at h
  | m + 1, I, h => by
    rw [List.ofFn_succ] at h
    unfold wordLoc at h
    split at h
    · simp at h
    · rename_i hne
      cases hl : locate sel (I 0) with
      | none => exact ⟨0, locate_none hl⟩
      | some r =>
        cases hw : wordLoc sel (List.ofFn fun t => I t.succ) with
        | none =>
          obtain ⟨t, ht⟩ := wordLoc_ofFn_none (fun t => I t.succ) hw
          exact ⟨t.succ, ht⟩
        | some rs => exact (hne r rs hl hw).elim

/-- A mixed partial of a selected term list. -/
theorem mixedPartial_sel {m : ℕ} (L : List DerivativeTerm) (sel : Fin 4 → Option (Fin 7))
    (hinj : ∀ r r' k, sel r = some k → sel r' = some k → r = r') (I : Fin m → Fin 7)
    (q : Coordinates) :
    mixedPartial I (fun q => evalTerms L (selMap sel q)) q =
      match wordLoc sel (List.ofFn I) with
      | some w => evalTerms (deriveTerms w L) (selMap sel q)
      | none => 0 := by
  unfold mixedPartial
  rw [show (fun q => evalTerms L (selMap sel q)) = evalTerms L ∘ selMap sel from rfl,
    ContinuousLinearMap.iteratedFDeriv_comp_right (selMap sel) (Task_G2_4.contDiff_evalTerms L) q
      le_top, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  split
  · rename_i w hw
    obtain ⟨r, hr, rfl⟩ := wordLoc_ofFn_some I hw
    have hdir : (fun t => selMap sel (coordDirection (I t))) = fun t => coordDirection (r t) :=
      funext fun t => selMap_coordDirection_some (hr t) fun r' h' => hinj r' (r t) _ h' (hr t)
    rw [hdir]
    exact Task_G2_4.iteratedCorrect m r L (selMap sel q)
  · rename_i hw
    obtain ⟨t, ht⟩ := wordLoc_ofFn_none I hw
    exact ContinuousMultilinearMap.map_coord_zero _ t (selMap_coordDirection_none ht)

/-! ### The centre values -/

/-- The scale `K = 4^(2Λ₀) · 3^Ξ₀` of the integer evaluation. -/
def Λ0 : ℕ := 8

def Ξ0 : ℕ := 14

/-- `K · ∂ᴵ(term)(ξ₀)` as `(A, B)`, meaning `A + B √3`. -/
def termVal (t : TermData) (w : List (Fin 7)) : Option (ℤ × ℤ) :=
  match wordLoc t.sel w with
  | none => some (0, 0)
  | some lw => listI t.pt Λ0 Ξ0 (pderive t.z lw t.L)

def addOpt : Option (ℤ × ℤ) → Option (ℤ × ℤ) → Option (ℤ × ℤ)
  | some a, some b => some (a.1 + b.1, a.2 + b.2)
  | _, _ => none

def sumVal (ts : List TermData) (w : List (Fin 7)) : Option (ℤ × ℤ) :=
  ts.foldr (fun t acc => addOpt (termVal t w) acc) (some (0, 0))

/-- `K · ∂ᴵE(ξ₀)` for the cubic local energy `E`, as `(A, B)`. -/
def cubicVal (w : List (Fin 7)) : Option (ℤ × ℤ) := sumVal terms w

/-- What each term needs at the centre: injective selection, the centre point described by
`pt`, and the vanishing coordinates `z`. -/
structure TermData.OK (t : TermData) : Prop where
  inj : ∀ r r' k, t.sel r = some k → t.sel r' = some k → r = r'
  realizes : t.pt.Realizes (selMap t.sel tbpCenter)
  zeros : ∀ i, t.z i = true → selMap t.sel tbpCenter i = 0

theorem terms_ok : ∀ t ∈ terms, t.OK := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  intro t ht
  simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  refine ⟨by decide, ⟨fun i => ?_, by norm_num, by norm_num, ?_, ?_⟩,
    fun i hi => ?_⟩
  all_goals first
    | (fin_cases i <;> simp [selMap_apply, pick, nsel, psel, src, tbpCenter] at hi ⊢)
    | (fin_cases i <;> simp [selMap_apply, pick, nsel, psel, src, tbpCenter, CPoint.ρ])
    | (simp only [selMap_apply, pick, nsel, psel, src, tbpCenter]
       norm_num [div_pow, h3])

noncomputable section

/-- The scale of the integer evaluation as a real number. -/
def scaleK : ℝ := (4 : ℝ) ^ (2 * Λ0) * 3 ^ Ξ0

theorem termVal_sound {t : TermData} (ht : t.OK) {m : ℕ} (I : Fin m → Fin 7) {a : ℤ × ℤ}
    (h : termVal t (List.ofFn I) = some a) :
    scaleK * mixedPartial I t.fn tbpCenter = a.1 + a.2 * Real.sqrt 3 := by
  unfold TermData.fn
  rw [mixedPartial_sel t.L t.sel ht.inj I tbpCenter]
  unfold termVal at h
  split at h <;> rename_i hw <;> simp only [hw]
  · simp only [Option.some.injEq] at h
    subst h
    simp
  · rw [← evalTerms_pderive ht.zeros]
    exact listI_sound ht.realizes h

theorem sumVal_sound {m : ℕ} (I : Fin m → Fin 7) :
    ∀ (ts : List TermData), (∀ t ∈ ts, t.OK) → ∀ {a : ℤ × ℤ},
      sumVal ts (List.ofFn I) = some a →
        scaleK * (ts.map fun t => mixedPartial I t.fn tbpCenter).sum = a.1 + a.2 * Real.sqrt 3
  | [], _, a, h => by
    simp only [sumVal, List.foldr_nil, Option.some.injEq] at h
    subst h
    simp
  | t :: ts, hts, a, h => by
    simp only [sumVal, List.foldr_cons] at h
    unfold addOpt at h
    split at h
    · rename_i b c hb hc
      simp only [Option.some.injEq] at h
      subst h
      simp only [List.map_cons, List.sum_cons, mul_add]
      rw [termVal_sound (hts t (by simp)) I hb,
        sumVal_sound I ts (fun u hu => hts u (by simp [hu])) hc]
      push_cast
      ring
    · simp at h

/-- The exact centre partials of the cubic local energy from the integer evaluation. -/
theorem cubicVal_sound {m : ℕ} (I : Fin m → Fin 7) {a : ℤ × ℤ}
    (h : cubicVal (List.ofFn I) = some a) :
    scaleK * mixedPartial I cubic tbpCenter = a.1 + a.2 * Real.sqrt 3 := by
  unfold cubic
  rw [mixedPartial_sum_fn]
  exact sumVal_sound I terms terms_ok h

/-! ### The uniform bound -/

theorem abs_mixedPartial_fn_le {t : TermData} (ht : t.OK) (hgood : Good 3 t.L) {m : ℕ}
    (I : Fin m → Fin 7) (q : Coordinates) :
    |mixedPartial I t.fn q| ≤ weight t.L * ∏ j ∈ Finset.range m, 4 * (3 + j) := by
  have hpos : (0 : ℝ) ≤ weight t.L * ∏ j ∈ Finset.range m, 4 * (3 + j) := by positivity
  unfold TermData.fn
  rw [mixedPartial_sel t.L t.sel ht.inj I q]
  split
  · rename_i w hw
    obtain ⟨r, -, rfl⟩ := wordLoc_ofFn_some I hw
    obtain ⟨hg, hwt⟩ := deriveTerms_bound (List.ofFn r) hgood
    rw [List.length_ofFn] at hwt
    refine (abs_evalTerms_le hg _).trans ?_
    exact_mod_cast hwt
  · simpa using hpos

/-- Every mixed partial of order `m` of the cubic local energy is at most
`(6 · 46656 + 4 · 512) ∏_{j<m} 4(3 + j)` everywhere. -/
theorem abs_mixedPartial_cubic_le {m : ℕ} (I : Fin m → Fin 7) (q : Coordinates) :
    |mixedPartial I cubic q| ≤ 281984 * ∏ j ∈ Finset.range m, (4 * (3 + j) : ℝ) := by
  unfold cubic
  rw [mixedPartial_sum_fn]
  have hle : ∀ ts : List TermData, (∀ t ∈ ts, t.OK ∧ Good 3 t.L) →
      |(ts.map fun t => mixedPartial I t.fn q).sum| ≤
        (ts.map fun t => (weight t.L : ℝ)).sum * ∏ j ∈ Finset.range m, (4 * (3 + j) : ℝ) := by
    intro ts hts
    induction ts with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, add_mul]
      have h1 := abs_mixedPartial_fn_le (hts t (by simp)).1 (hts t (by simp)).2 I q
      push_cast at h1
      exact (abs_add_le _ _).trans (add_le_add h1 (ih fun u hu => hts u (by simp [hu])))
  have hall : ∀ t ∈ terms, t.OK ∧ Good 3 t.L := by
    intro t ht
    refine ⟨terms_ok t ht, ?_⟩
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact good_N3 | exact good_P3
  refine (hle terms hall).trans (le_of_eq ?_)
  simp only [terms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, weight_P3, weight_N3]
  norm_num

end

end FivePointEnergy.Tasks.G2.Task_G2_N
