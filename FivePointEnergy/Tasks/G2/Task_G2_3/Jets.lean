module

public import FivePointEnergy.Tasks.G2.Task_G2_3.Exact
public import FivePointEnergy.Tasks.G2.Task_G2_3.Convolution
public import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! A finite representation of the degree-six Taylor coefficients. Each operation is
checked on the same set of multi-indices, and can read materialized coefficient arrays. -/

@[expose] public section

open scoped BigOperators

namespace FivePointEnergy.Tasks.G2.Task_G2_3

abbrev MultiIndex := Fin 4 → ℕ
abbrev Series4 := MvPowerSeries (Fin 4) ℝ
abbrev Jet := MultiIndex → Quad
abbrev JetArray := Array (Array (Array (Array Quad)))

def totalDegree (α : MultiIndex) : ℕ := α 0 + α 1 + α 2 + α 3

noncomputable def fIndex (α : MultiIndex) : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm α

def jetIndices (d : ℕ) : List MultiIndex :=
  (List.range (d + 1)).flatMap fun a =>
  (List.range (d - a + 1)).flatMap fun b =>
  (List.range (d - a - b + 1)).flatMap fun c =>
  (List.range (d - a - b - c + 1)).map fun e => ![a, b, c, e]

theorem mem_jetIndices {α : MultiIndex} {d : ℕ} (h : totalDegree α ≤ d) : α ∈ jetIndices d := by
  simp only [jetIndices, List.mem_flatMap, List.mem_map, List.mem_range]
  refine ⟨α 0, by unfold totalDegree at h; omega, α 1, by unfold totalDegree at h; omega,
    α 2, by unfold totalDegree at h; omega, α 3, by unfold totalDegree at h; omega, ?_⟩
  funext i
  fin_cases i <;> rfl

def readJet (a : JetArray) (α : MultiIndex) : Quad :=
  (((a.getD (α 0) #[]).getD (α 1) #[]).getD (α 2) #[]).getD (α 3) 0

/-- Materialize a jet with only the entries in the simplex of degree at most `d`. -/
def tabulateJet (d : ℕ) (f : Jet) : JetArray :=
  ((List.range (d+1)).map fun a =>
    ((List.range (d-a+1)).map fun b =>
      ((List.range (d-a-b+1)).map fun c =>
        ((List.range (d-a-b-c+1)).map fun e => f ![a,b,c,e]).toArray).toArray).toArray).toArray

theorem readJet_tabulateJet (d : ℕ) (f : Jet) (α : MultiIndex) (h : totalDegree α ≤ d) :
    readJet (tabulateJet d f) α = f α := by
  unfold totalDegree at h
  have ha : α 0 < d + 1 := by omega
  have hb : α 1 < d - α 0 + 1 := by omega
  have hc : α 2 < d - α 0 - α 1 + 1 := by omega
  have he : α 3 < d - α 0 - α 1 - α 2 + 1 := by omega
  have hv : (![α 0, α 1, α 2, α 3] : MultiIndex) = α := by
    funext i
    fin_cases i <;> rfl
  simp [readJet, tabulateJet, Array.getD_eq_getD_getElem?, ha, hb, hc, he, hv]

/-- The computed coefficients agree with the formal series through the chosen degree. -/
def Realizes (d : ℕ) (f : Jet) (F : Series4) : Prop :=
  ∀ α : MultiIndex, totalDegree α ≤ d → realValue (f α) = MvPowerSeries.coeff (fIndex α) F

def checkJet (d : ℕ) (f g : Jet) : Bool := (jetIndices d).all fun α => decide (f α = g α)

theorem checkJet_correct {d : ℕ} {f g : Jet} {F : Series4}
    (h : checkJet d f g = true) (hg : Realizes d g F) : Realizes d f F := by
  intro α hα
  have he : f α = g α := of_decide_eq_true (List.all_eq_true.mp h α (mem_jetIndices hα))
  rw [he, hg α hα]

def constantJet (r : Quad) : Jet := fun α => if α = 0 then r else 0

def shiftedCoordinateJet (q : Quad) (i : Fin 4) : Jet := fun α =>
  if α = 0 then q else if α = Pi.single i 1 then 1 else 0

theorem fIndex_zero : fIndex 0 = 0 := by
  ext i
  simp [fIndex]

theorem fIndex_single (i : Fin 4) : fIndex (Pi.single i 1) = Finsupp.single i 1 := by
  ext j
  simp [fIndex, Finsupp.single_apply]

theorem fIndex_injective : Function.Injective fIndex := Finsupp.equivFunOnFinite.symm.injective

theorem realizes_constant (d : ℕ) (r : Quad) :
    Realizes d (constantJet r) (MvPowerSeries.C (realValue r)) := by
  intro α _
  have he : fIndex α = 0 ↔ α = 0 := by rw [← fIndex_zero, fIndex_injective.eq_iff]
  by_cases h : α = 0
  · subst α
    simp [constantJet, fIndex_zero]
  · simp [constantJet, MvPowerSeries.coeff_C, he, h]

theorem realizes_shiftedCoordinate (d : ℕ) (q : Quad) (i : Fin 4) :
    Realizes d (shiftedCoordinateJet q i) (MvPowerSeries.C (realValue q) + MvPowerSeries.X i) := by
  intro α _
  have he : fIndex α = 0 ↔ α = 0 := by rw [← fIndex_zero, fIndex_injective.eq_iff]
  have ho : fIndex α = Finsupp.single i 1 ↔ α = Pi.single i 1 := by
    rw [← fIndex_single, fIndex_injective.eq_iff]
  by_cases h : α = 0
  · subst h
    simp [shiftedCoordinateJet, fIndex_zero]
  · by_cases h' : α = Pi.single i 1
    · subst α
      have hn : (Pi.single i 1 : MultiIndex) ≠ 0 := by
        intro hzero
        have := congrFun hzero i
        simp at this
      simp [shiftedCoordinateJet, hn, fIndex_single, MvPowerSeries.coeff_C,
        MvPowerSeries.coeff_X]
    · simp [shiftedCoordinateJet, MvPowerSeries.coeff_C, MvPowerSeries.coeff_X, he, ho, h, h']

def addJet (f g : Jet) : Jet := fun α => f α + g α

def subJet (f g : Jet) : Jet := fun α => f α - g α

def scaleJet (r : Quad) (f : Jet) : Jet := fun α => r * f α

theorem realizes_add {d : ℕ} {f g : Jet} {F G : Series4}
    (hf : Realizes d f F) (hg : Realizes d g G) : Realizes d (addJet f g) (F + G) := by
  intro α hα
  simp [addJet, hf α hα, hg α hα]

theorem realizes_sub {d : ℕ} {f g : Jet} {F G : Series4}
    (hf : Realizes d f F) (hg : Realizes d g G) : Realizes d (subJet f g) (F - G) := by
  intro α hα
  simp [subJet, hf α hα, hg α hα]

theorem realizes_scale {d : ℕ} (r : Quad) {f : Jet} {F : Series4} (hf : Realizes d f F) :
    Realizes d (scaleJet r f) (MvPowerSeries.C (realValue r) * F) := by
  intro α hα
  simp [scaleJet, hf α hα, MvPowerSeries.coeff_C_mul]

def nonzeroMul (x : Quad) (y : Unit → Quad) : Quad := if x = 0 then 0 else x * y ()

private theorem nonzeroMul_eq (x : Quad) (y : Unit → Quad) : nonzeroMul x y = x * y () := by
  by_cases hx : x = 0 <;> simp [nonzeroMul, hx]

/-- Discrete convolution, visiting only multi-indices bounded by `α` componentwise. -/
def mulJet (f g : Jet) : Jet := fun α =>
  ∑ a ∈ Finset.range (α 0 + 1), ∑ b ∈ Finset.range (α 1 + 1),
    ∑ c ∈ Finset.range (α 2 + 1), ∑ e ∈ Finset.range (α 3 + 1),
      nonzeroMul (f ![a,b,c,e]) (fun _ => g ![α 0 - a, α 1 - b, α 2 - c, α 3 - e])

theorem realizes_mul {d : ℕ} {f g : Jet} {F G : Series4}
    (hf : Realizes d f F) (hg : Realizes d g G) : Realizes d (mulJet f g) (F * G) := by
  intro α hα
  rw [fIndex, coeff_mul_box α F G]
  unfold mulJet
  simp only [map_sum, nonzeroMul_eq, map_mul]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb =>
    Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun e he => ?_
  simp only [Finset.mem_range] at ha hb hc he
  have h1 : totalDegree ![a,b,c,e] ≤ d := by
    unfold totalDegree at hα ⊢
    change a + b + c + e ≤ d
    omega
  have h2 : totalDegree ![α 0-a,α 1-b,α 2-c,α 3-e] ≤ d := by
    unfold totalDegree at hα ⊢
    change (α 0 - a) + (α 1 - b) + (α 2 - c) + (α 3 - e) ≤ d
    omega
  have hv : (![α 0-a,α 1-b,α 2-c,α 3-e] : MultiIndex) =
      fun i => α i - (![a,b,c,e] : MultiIndex) i := by
    funext i
    fin_cases i <;> rfl
  rw [hf _ h1, hg _ h2, hv]
  rfl

theorem degree_fIndex (α : MultiIndex) : (fIndex α).degree = totalDegree α := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_four]
  rfl

theorem realizes_one (d : ℕ) : Realizes d (constantJet 1) (1 : Series4) := by
  simpa using realizes_constant d (1 : Quad)

def powJet (d : ℕ) (f : Jet) : ℕ → Jet
  | 0 => constantJet 1
  | n+1 => readJet (tabulateJet d (mulJet (powJet d f n) f))

theorem realizes_pow {d : ℕ} {f : Jet} {F : Series4} (hf : Realizes d f F) (n : ℕ) :
    Realizes d (powJet d f n) (F ^ n) := by
  induction n with
  | zero => simpa [powJet] using realizes_one d
  | succ n ih =>
    intro α hα
    rw [powJet, readJet_tabulateJet d _ _ hα, pow_succ]
    exact realizes_mul ih hf α hα

def sumJet {ι : Type} (s : Finset ι) (f : ι → Jet) : Jet := fun α => ∑ i ∈ s, f i α

theorem realizes_sum {d : ℕ} {ι : Type} (s : Finset ι) {f : ι → Jet} {F : ι → Series4}
    (hf : ∀ i ∈ s, Realizes d (f i) (F i)) :
    Realizes d (sumJet s f) (∑ i ∈ s, F i) := by
  intro α hα
  simp only [sumJet, map_sum]
  exact Finset.sum_congr rfl fun i hi => hf i hi α hα

private noncomputable def fullSeries (g : Jet) : Series4 :=
  fun β => realValue (g (Finsupp.equivFunOnFinite β))

private theorem realizes_fullSeries (d : ℕ) (g : Jet) : Realizes d g (fullSeries g) := by
  intro α _
  change realValue (g α) = realValue (g (Finsupp.equivFunOnFinite (fIndex α)))
  simp [fIndex]

private theorem agree_mul_left {d : ℕ} {F G : Series4} (B : Series4)
    (h : ∀ α, totalDegree α ≤ d → MvPowerSeries.coeff (fIndex α) F = MvPowerSeries.coeff (fIndex α) G)
    (α : MultiIndex) (hd : totalDegree α ≤ d) :
    MvPowerSeries.coeff (fIndex α) (B * F) = MvPowerSeries.coeff (fIndex α) (B * G) := by
  simp only [fIndex, coeff_mul_box]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
  have hsmall : totalDegree (fun i => α i - ![a,b,c,e] i) ≤ d := by
    unfold totalDegree at hd
    change (α 0 - a) + (α 1 - b) + (α 2 - c) + (α 3 - e) ≤ d
    omega
  change _ * MvPowerSeries.coeff (fIndex _) F = _ * MvPowerSeries.coeff (fIndex _) G
  rw [h _ hsmall]

/-- A finite reciprocal certificate checks the product with its denominator through degree `d`.
Multiplying by the genuine formal inverse identifies every checked coefficient. -/
theorem realizes_inv_of_check {d : ℕ} {f g : Jet} {F : Series4} (hf : Realizes d f F)
    (hc : MvPowerSeries.constantCoeff F ≠ 0)
    (hcheck : checkJet d (mulJet f g) (constantJet 1) = true) : Realizes d g F⁻¹ := by
  have hl := realizes_mul hf (realizes_fullSeries d g)
  have hr := checkJet_correct hcheck (realizes_one d)
  have he (α : MultiIndex) (hα : totalDegree α ≤ d) :
      MvPowerSeries.coeff (fIndex α) (F * fullSeries g) = MvPowerSeries.coeff (fIndex α) 1 :=
    (hl α hα).symm.trans (hr α hα)
  intro α hα
  have h := agree_mul_left F⁻¹ he α hα
  rw [← mul_assoc, MvPowerSeries.inv_mul_cancel F hc, one_mul, mul_one] at h
  exact (realizes_fullSeries d g α hα).trans h

end FivePointEnergy.Tasks.G2.Task_G2_3
