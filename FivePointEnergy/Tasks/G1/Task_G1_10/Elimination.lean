module

public import FivePointEnergy.Tasks.G1.Task_G1_10.Moments

@[expose] public section
noncomputable section
open scoped ComplexConjugate
namespace FivePointEnergy.Tasks.G1.Task_G1_10.Elimination
open FivePointEnergy.TaskStatements.G1 Coordinates Moments

@[simp] private theorem conj_two : conj (2 : ℂ)=2 := by apply Complex.ext <;> norm_num
@[simp] private theorem conj_three : conj (3 : ℂ)=3 := by apply Complex.ext <;> norm_num
@[simp] private theorem conj_four : conj (4 : ℂ)=4 := by apply Complex.ext <;> norm_num
@[simp] private theorem conj_eight : conj (8 : ℂ)=8 := by apply Complex.ext <;> norm_num

/-- Quartic division supplies the product identities, with the unit-circle Newton identities. -/
theorem relations (Y : Config 5) (r : ℝ) (z : Fin 3 → ℂ)
    (hr : r ∈ Set.Ioo (-1 : ℝ) 1) (hz : ∀ i, ‖z i‖=1) (hi : Function.Injective z)
    (hY : ∀ i, (Y i : E3)=points r z i) (hS : Stationary Y) :
    let x := first z; let y := conj x; let t := product z
    t*eliminationD r x y=eliminationB r x ∧
    t*eliminationB r y=eliminationD r y x ∧
    t^2*y*(y^2+2*(r : ℂ)^2)=x*(x^2+2*(r : ℂ)^2) ∧
    (r : ℂ)*(x^2-2*y*t)+2*x = -8*(r : ℂ)^3-3*(r : ℂ) ∧
    t*((r : ℂ)*y^2+2*y+8*(r : ℂ)^3+3*(r : ℂ))=2*(r : ℂ)*x := by
  let x := first z
  let y := conj x
  let t := product z
  let A := conj (second z)+2*(r : ℂ)^2
  let B := 2*y+4*(r : ℂ)
  let C := -2*x-4*(r : ℂ)
  let D := -second z-2*(r : ℂ)^2
  have ht : t*conj t=1 := product_unit z hz
  have hn : second z=x^2-2*y*t := newton z hz
  have hnc := congrArg conj hn
  norm_num [y] at hnc
  have hA : A*t=y^2*t-2*x+2*(r : ℂ)^2*t := by
    dsimp [A]
    linear_combination t*hnc-2*x*ht
  have hD : D = -x^2+2*y*t-2*(r : ℂ)^2 := by dsimp [D]; rw [hn]; ring
  obtain ⟨hm,hq⟩ := stationary_moments Y r z hr hz hY hS
  have hrem := Symmetric.remainder_zero z hi x y t A B C D
    (cubic_roots z hz) (fun i => by
      dsimp [A,B,C,D,x,y,t]
      linear_combination hq i)
  have hp := Symmetric.product_relations (r : ℂ) x y t A B C D hA rfl hD hrem.1 hrem.2.2
  have h1 : t*eliminationD r x y=eliminationB r x := hp.1
  have hc := congrArg conj h1
  have hcD : conj (eliminationD r x y)=eliminationD r y x := by norm_num [eliminationD,x,y]
  have hcB : conj (eliminationB r x)=eliminationB r y := by norm_num [eliminationB,x,y]
  rw [map_mul,hcD,hcB] at hc
  have h2 : t*eliminationB r y=eliminationD r y x := by
    linear_combination -t*hc+(eliminationD r y x)*ht
  have hx : (r : ℂ)*(x^2-2*y*t)+2*x = -8*(r : ℂ)^3-3*(r : ℂ) := by
    rw [← hn]; exact hm
  have hy : t*((r : ℂ)*y^2+2*y+8*(r : ℂ)^3+3*(r : ℂ))=2*(r : ℂ)*x := by
    have hmc := congrArg conj hm
    norm_num at hmc
    dsimp [y,x] at *
    linear_combination t*hmc-(r : ℂ)*t*hnc+2*(r : ℂ)*(first z)*ht
  exact ⟨h1,h2,hp.2,hx,hy⟩

/-- A nonzero reflected-pair parameter forces a real first moment and product ±1. -/
theorem real_parameters (Y : Config 5) (r : ℝ) (z : Fin 3 → ℂ)
    (hr : r ∈ Set.Ioo (-1 : ℝ) 1) (hr0 : r ≠ 0)
    (hz : ∀ i, ‖z i‖=1) (hi : Function.Injective z)
    (hY : ∀ i, (Y i : E3)=points r z i) (hS : Stationary Y) :
    ∃ a : ℝ, first z=(a : ℂ) ∧ a ≠ 0 ∧ a ∈ Set.Icc (-3 : ℝ) 3 ∧
      (product z=1 ∨ product z= -1) := by
  obtain ⟨h1,h2,hp,hx,hy⟩ := relations Y r z hr hz hi hY hS
  have he := Symmetric.elimination_relations r (first z) (conj (first z)) (product z) h1 h2 hx hy
  obtain ⟨a,ha,_⟩ := Roots.real_diagonal r hr0 (first z) (conj (first z)) rfl he.1 he.2.1 he.2.2
  have ha0 : a ≠ 0 := by
    intro h
    rw [ha,h] at hx
    norm_num at hx
    have hre := congrArg Complex.re hx
    norm_num [pow_succ] at hre
    have hf : r*(8*r^2+3)=0 := by nlinarith [hre]
    exact (mul_ne_zero hr0 (ne_of_gt (by positivity : 0<8*r^2+3))) hf
  have hab : a ∈ Set.Icc (-3 : ℝ) 3 := by
    have hb : ‖first z‖ ≤ 3 := calc
      _ ≤ ‖z 0‖+‖z 1‖+‖z 2‖ := (norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)
      _ = 3 := by rw [hz 0,hz 1,hz 2]; norm_num
    rw [ha,Complex.norm_real,Real.norm_eq_abs] at hb
    exact abs_le.mp hb
  have hf : (a : ℂ)*((a : ℂ)^2+2*(r : ℂ)^2) ≠ 0 := by
    have h : a^2+2*r^2 ≠ 0 := ne_of_gt (by positivity)
    exact mul_ne_zero (by exact_mod_cast ha0) (by exact_mod_cast h)
  rw [ha] at hp
  simp only [Complex.conj_ofReal] at hp
  have ht : (product z)^2=1 := by
    apply (mul_left_inj' hf).mp
    linear_combination hp
  exact ⟨a,ha,ha0,hab,(sq_eq_one_iff).mp ht⟩

/-- Product-one normalization connects the actual stationary equations to real diagonal classification. -/
theorem normalized_branch (Y : Config 5) (r : ℝ) (z : Fin 3 → ℂ)
    (hr : r ∈ Set.Ioo (-1 : ℝ) 1) (hr0 : r ≠ 0)
    (hz : ∀ i, ‖z i‖=1) (hi : Function.Injective z)
    (hY : ∀ i, (Y i : E3)=points r z i) (hS : Stationary Y) (ht : product z=1) :
    (r= -(1:ℝ)/2 ∧ first z=1) ∨
      (Diagonal.cubic r=0 ∧ first z=((2*r+1 : ℝ) : ℂ)) := by
  obtain ⟨a,ha,_,hab,_⟩ := real_parameters Y r z hr hr0 hz hi hY hS
  obtain ⟨h1,_,_,hx,_⟩ := relations Y r z hr hz hi hY hS
  rw [ha,ht] at h1 hx
  norm_num [eliminationD,eliminationB] at h1 hx
  have hf : Diagonal.f r a=0 := by
    have h := congrArg Complex.re h1
    norm_num [pow_succ] at h
    dsimp [Diagonal.f]
    nlinarith [h]
  have hg : Diagonal.g r a=0 := by
    have h := congrArg Complex.re hx
    norm_num [pow_succ] at h
    dsimp [Diagonal.g]
    nlinarith [h]
  rcases Diagonal.classify r a hr0 hab hf hg with ⟨hr,ha'⟩ | ⟨hr,ha'⟩
  · exact Or.inl ⟨hr,by simpa [ha'] using ha⟩
  · exact Or.inr ⟨hr,by simpa [ha'] using ha⟩

end FivePointEnergy.Tasks.G1.Task_G1_10.Elimination
