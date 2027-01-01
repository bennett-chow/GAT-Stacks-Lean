/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-! # The shortest translations on the figure-eight cusp

Develop the eight corner triangles as unit equilateral triangles in the complex
plane. In the resulting lattice a primitive short direction is ω = (1+i√3)/2,
and 4-2ω is the perpendicular primitive direction. These results concern the
horospherical flat metric, measured in units of the triangle side.
-/

noncomputable section
namespace RicciFlow.Geometrization.FigureEight.Lattice

def omega : ℂ := ⟨1/2,Real.sqrt 3/2⟩

def translation (m n : ℤ) : ℂ := 4 * (m : ℂ) + (n : ℂ) * omega

private theorem sqrt_three_sq : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)

theorem shape_relations : omega^2 - omega + 1 = 0 ∧ omega^6 = 1 ∧ ‖omega‖ = 1 := by
  have h : omega ^ 2 - omega + 1 = 0 := by
    apply Complex.ext <;>
      simp [pow_two, omega, Complex.mul_re, Complex.mul_im] <;> nlinarith [sqrt_three_sq]
  refine ⟨h, ?_, ?_⟩
  · linear_combination (omega^4 + omega^3 - omega - 1) * h
  · rw [Complex.norm_def]
    have hs : Complex.normSq omega = 1 := by
      rw [Complex.normSq_apply]
      change (1/2:ℝ)*(1/2) + (Real.sqrt 3/2)*(Real.sqrt 3/2) = 1
      nlinarith [sqrt_three_sq]
    rw [hs, Real.sqrt_one]

/-- The exact squared length for every lattice translation, including long
slopes. The two squares come from perpendicular rectangular directions. -/
theorem squared_length (m n : ℤ) :
    ‖translation m n‖ ^ 2 = ((n:ℝ) + 2*m)^2 + 12*(m:ℝ)^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [translation, omega, Complex.mul_re, Complex.mul_im]
  nlinarith [show (n:ℝ)^2 * (Real.sqrt 3)^2 = (n:ℝ)^2 * 3 by rw [sqrt_three_sq]]

/-- In the Euclidean cusp plane the shortest nonzero translations are exactly
the two orientations of ω. -/
theorem shortest_translations (m n : ℤ) (hnonzero : m ≠ 0 ∨ n ≠ 0) :
    1 ≤ ‖translation m n‖ ∧ (‖translation m n‖ = 1 ↔ m = 0 ∧ (n = 1 ∨ n = -1)) := by
  have h := squared_length m n
  have hlen := norm_nonneg (translation m n)
  by_cases hm : m = 0
  · subst m
    have hn : n ≠ 0 := hnonzero.resolve_left (by simp)
    have hd : (1:ℤ) ≤ n^2 := by nlinarith [sq_pos_of_ne_zero hn]
    have hd' : (1:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hd
    simp only [Int.cast_zero, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)] at h
    refine ⟨by nlinarith, ?_⟩
    constructor
    · intro he
      have he' : n^2 = (1:ℤ) := by exact_mod_cast (show (n:ℝ)^2 = 1 by nlinarith)
      have hx : (n-1)*(n+1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hx with hk | hk
      · exact ⟨rfl, Or.inl (by omega)⟩
      · exact ⟨rfl, Or.inr (by omega)⟩
    · rintro ⟨_, rfl | rfl⟩ <;> norm_num at h <;> rcases h with h | h <;> linarith
  · have hm' : (1:ℤ) ≤ m^2 := by nlinarith [sq_pos_of_ne_zero hm]
    have hlarge : 12 ≤ ‖translation m n‖ ^ 2 := by
      have hm'' : (1:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast hm'
      nlinarith [sq_nonneg ((n:ℝ) + 2*m)]
    refine ⟨by nlinarith, ?_⟩
    constructor
    · intro hf
      nlinarith
    · rintro ⟨hzero,_⟩
      exact (hm hzero).elim

/-- Among translations independent of the short direction, the two shortest
ones are ±(4−2ω), perpendicular to ω and of length 2√3. -/
theorem shortest_independent (m n : ℤ) (hm : m ≠ 0) :
    2 * Real.sqrt 3 ≤ ‖translation m n‖ ∧
      (‖translation m n‖ = 2 * Real.sqrt 3 ↔
        (m = 1 ∧ n = -2) ∨ (m = -1 ∧ n = 2)) := by
  have h := squared_length m n
  have hlen := norm_nonneg (translation m n)
  have hroot := Real.sqrt_nonneg (3:ℝ)
  have hm' : (1:ℤ) ≤ m^2 := by nlinarith [sq_pos_of_ne_zero hm]
  have hm'' : (1:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast hm'
  have hsmall : 12 ≤ ‖translation m n‖ ^ 2 := by nlinarith [sq_nonneg ((n:ℝ)+2*m)]
  refine ⟨by nlinarith [sqrt_three_sq], ?_⟩
  constructor
  · intro he
    have hsq : ‖translation m n‖ ^ 2 = 12 := by rw [he]; nlinarith [sqrt_three_sq]
    have hlin : (n:ℝ)+2*m = 0 := by nlinarith [sq_nonneg ((n:ℝ)+2*m)]
    have hnm : n + 2*m = 0 := by exact_mod_cast hlin
    have hone : (m:ℝ)^2 = 1 := by rw [hlin] at h; nlinarith
    have hon : m^2 = (1:ℤ) := by exact_mod_cast hone
    have hz : (m-1)*(m+1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hz with hpos | hneg
    · left; constructor <;> omega
    · right; constructor <;> omega
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> norm_num at h <;> nlinarith [sqrt_three_sq]

end RicciFlow.Geometrization.FigureEight.Lattice

end

/-! # A horotorus systole and ambient injectivity radius

In the vertical plane through any horizontal period the actual hyperbolic
distance is available in Mathlib. The book multiplies that distance by two.
The buffer for an ambient chart comes from disjoint lifted cusp neighborhoods
and geodesic midpoints. Finally we evaluate the actual figure-eight lattice.
-/

set_option autoImplicit false
noncomputable section

open Real Set Metric
open scoped UpperHalfPlane
namespace RicciFlow.Geometrization.HorotorusInjectivity

/-- The point (x,y) in the vertical upper half-plane of a period. -/
def point (x y : ℝ) (hy : 0 < y) : ℍ := ⟨⟨x,y⟩,hy⟩

/-- Actual distance of a lifted horizontal translation in curvature −1. -/
-- BEGIN READER equal_height_distance
theorem equal_height_distance (x v y : ℝ) (hy : 0 < y) :
    dist (point x y hy) (point (x+v) y hy) = 2 * arsinh (|v| / (2*y)) := by
  have hd : ((point x y hy : ℍ) : ℂ) - (point (x+v) y hy : ℍ) = -(v : ℂ) := by
    apply Complex.ext <;> simp [point]
  rw [UpperHalfPlane.dist_eq, Complex.dist_eq, hd, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  change 2 * arsinh (|v|/(2*√(y*y))) = _
  rw [sqrt_mul_self hy.le]
-- END READER equal_height_distance

/-- Take the vertical plane through the two endpoints of a period in the
horizontal complex plane. Rotating its horizontal axis in that direction puts
the endpoints at the signed coordinates 0 and ‖v‖. -/
def periodDistance (v : ℂ) (y : ℝ) (hy : 0 < y) : ℝ :=
  2 * dist (point 0 y hy) (point ‖v‖ y hy)

/-- Given any shortest nonzero vector of a lattice, taking the true hyperbolic
distances to all its translates has a least element, realized by that vector. -/
-- BEGIN READER shortest_period_distance
theorem shortest_period_distance {Λ : AddSubgroup ℂ} {v : ℂ}
    (hv : v ∈ Λ) (hv0 : v ≠ 0) (hmin : ∀ w ∈ Λ, w ≠ 0 → ‖v‖ ≤ ‖w‖)
    (y : ℝ) (hy : 0 < y) :
    IsLeast ((fun w => periodDistance w y hy) '' ((Λ : Set ℂ) \ {0}))
      (4 * arsinh (‖v‖/(2*y))) := by
  have he (w : ℂ) : periodDistance w y hy = 4 * arsinh (‖w‖/(2*y)) := by
    unfold periodDistance
    have d := equal_height_distance 0 ‖w‖ y hy
    rw [zero_add, abs_of_nonneg (norm_nonneg w)] at d
    rw [d]
    ring
  refine ⟨⟨v,⟨hv,hv0⟩,he v⟩,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  change _ ≤ periodDistance u y hy
  rw [he]
  exact mul_le_mul_of_nonneg_left (arsinh_le_arsinh.mpr
    (div_le_div_of_nonneg_right (hmin u hu.1 hu.2) (by positivity))) (by norm_num)
-- END READER shortest_period_distance

/-- Along a complete geodesic line joining two centers, disjoint neighborhoods
containing their open s-balls force displacement at least 2s, including equality. -/
-- BEGIN READER separated_displacement
theorem separated_displacement {X : Type*} [MetricSpace X] {B C : Set X} (hd : Disjoint B C)
    {γ : ℝ → X} (hγ : Isometry γ) (a b s : ℝ)
    (hB : ball (γ a) s ⊆ B) (hC : ball (γ b) s ⊆ C) :
    2*s ≤ dist (γ a) (γ b) := by
  by_contra! h
  have hm (z : ℝ) (hz : z = a ∨ z = b) :
      dist (γ ((a+b)/2)) (γ z) = dist (γ a) (γ b)/2 := by
    rcases hz with hA | hB
    · rw [hA, hγ.dist_eq, hγ.dist_eq, Real.dist_eq, Real.dist_eq,
        show (a+b)/2-a = -((a-b)/2) by ring, abs_neg, abs_div,
        abs_of_pos (by norm_num : (0:ℝ)<2)]
    · rw [hB, hγ.dist_eq, hγ.dist_eq, Real.dist_eq, Real.dist_eq,
        show (a+b)/2-b = (a-b)/2 by ring, abs_div,
        abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hp : γ ((a+b)/2) ∈ ball (γ a) s := by rw [mem_ball, hm a (Or.inl rfl)]; linarith
  have hq : γ ((a+b)/2) ∈ ball (γ b) s := by rw [mem_ball, hm b (Or.inr rfl)]; linarith
  exact Set.disjoint_left.mp hd (hB hp) (hC hq)
-- END READER separated_displacement

/-- At this explicit depth half of the shortest cusp displacement is at most
the distance to the truncation horotorus. -/
-- BEGIN READER sufficient_depth
theorem sufficient_depth {h : ℝ} (hh : 0 < h) (s : ℝ) :
    2*arsinh (h/(4*exp (s/2))) ≤ s ↔ log (1+h/2) ≤ s := by
  have he : 2*sinh (s/2)*exp (s/2) = exp s-1 := by
    calc
      _ = exp (s/2)*exp (s/2)-1 := by
        rw [sinh_eq, exp_neg]
        field_simp [(exp_pos (s/2)).ne']
      _ = _ := by rw [← exp_add, show s/2+s/2=s by ring]
  rw [show 2*arsinh (h/(4*exp (s/2))) ≤ s ↔ arsinh (h/(4*exp (s/2))) ≤ s/2 by
    constructor <;> intro hx <;> linarith]
  rw [← sinh_le_sinh, sinh_arsinh, div_le_iff₀ (by positivity),
    log_le_iff_le_exp (by positivity)]
  constructor <;> intro hx <;> nlinarith
-- END READER sufficient_depth

/-- In the parabolic model the strict full-displacement threshold selects
exactly the depths above this cross-section. -/
-- BEGIN READER open_thin_cutoff
theorem open_thin_cutoff {h μ : ℝ} (hh : 0 < h) (hμ : 0 < μ) (s : ℝ) :
    4*arsinh (h/(4*exp (s/2))) < μ ↔ 2*log (h/(4*sinh (μ/4))) < s := by
  have hsh : 0 < sinh (μ/4) := sinh_pos_iff.mpr (by positivity)
  rw [show 4*arsinh (h/(4*exp (s/2))) < μ ↔ arsinh (h/(4*exp (s/2))) < μ/4 by
    constructor <;> intro hx <;> linarith]
  rw [show 2*log (h/(4*sinh (μ/4))) < s ↔ log (h/(4*sinh (μ/4))) < s/2 by
    constructor <;> intro hx <;> linarith]
  rw [← sinh_lt_sinh, sinh_arsinh, div_lt_iff₀ (by positivity),
    log_lt_iff_lt_exp (by positivity),
    div_lt_iff₀ (by positivity)]
  ring_nf
-- END READER open_thin_cutoff

/-- With horizontal endpoints at ±a at height one, the top of their geodesic
semicircle is an actual metric midpoint. The second statement is its vertical
rise in log-height when distances are doubled. -/
-- BEGIN READER geodesic_apex
theorem geodesic_apex {a : ℝ} (ha : 0 ≤ a) :
    let b := √(1+a^2)
    let top := point 0 b (sqrt_pos.mpr (by positivity))
    (dist (point (-a) 1 one_pos) top = arsinh a ∧
      dist top (point a 1 one_pos) = arsinh a ∧
      dist (point (-a) 1 one_pos) (point a 1 one_pos) = 2*arsinh a) ∧
      2*log b = log (1+a^2) := by
  have hb : 0 < √(1+a^2) := sqrt_pos.mpr (by positivity)
  have hsq := sq_sqrt (by positivity : 0 ≤ 1+a^2)
  have side (x : ℝ) (hx : x^2 = a^2) :
      dist (point x 1 one_pos) (point 0 √(1+a^2) hb) = arsinh a := by
    apply cosh_strictMonoOn.injOn dist_nonneg (arsinh_nonneg_iff.mpr ha)
    rw [UpperHalfPlane.cosh_dist', cosh_arsinh]
    change ((x-0)^2+1^2+(√(1+a^2))^2)/(2*1*√(1+a^2)) = _
    rw [div_eq_iff (by positivity)]
    nlinarith
  refine ⟨⟨side (-a) (by ring), (dist_comm _ _).trans (side a rfl), ?_⟩, ?_⟩
  · have h := equal_height_distance (-a) (2*a) 1 one_pos
    rw [show -a+2*a=a by ring, abs_of_nonneg (by positivity : 0 ≤ 2*a)] at h
    simpa using h
  · calc
      _ = log ((√(1+a^2))^2) := by simp
      _ = _ := by rw [hsq]
-- END READER geodesic_apex

/-- The concrete eight-triangle cusp admits exactly two oriented periods
realizing the least displacement, at every positive Euclidean height. -/
-- BEGIN READER figure_eight_shortest
theorem figure_eight_shortest (m n : ℤ) (hn : m ≠ 0 ∨ n ≠ 0) (y : ℝ) (hy : 0 < y) :
    4*arsinh (1/(2*y)) ≤ periodDistance (FigureEight.Lattice.translation m n) y hy ∧
      (periodDistance (FigureEight.Lattice.translation m n) y hy = 4*arsinh (1/(2*y)) ↔
        m=0 ∧ (n=1 ∨ n= -1)) := by
  obtain ⟨bound,eq⟩ := FigureEight.Lattice.shortest_translations m n hn
  unfold periodDistance
  have d := equal_height_distance 0 ‖FigureEight.Lattice.translation m n‖ y hy
  rw [zero_add, abs_of_nonneg (norm_nonneg _)] at d
  rw [d]
  constructor
  · have h := arsinh_le_arsinh.mpr (div_le_div_of_nonneg_right bound (by positivity : 0 ≤ 2*y))
    linarith
  · constructor
    · intro h
      apply eq.mp
      apply (div_left_inj' (by positivity : 2*y ≠ 0)).mp
      apply arsinh_injective
      linarith
    · intro h
      rw [eq.mpr h]
      ring
-- END READER figure_eight_shortest

end RicciFlow.Geometrization.HorotorusInjectivity

#print axioms RicciFlow.Geometrization.HorotorusInjectivity.equal_height_distance
#print axioms RicciFlow.Geometrization.HorotorusInjectivity.shortest_period_distance
#print axioms RicciFlow.Geometrization.HorotorusInjectivity.separated_displacement
#print axioms RicciFlow.Geometrization.HorotorusInjectivity.sufficient_depth
#print axioms RicciFlow.Geometrization.HorotorusInjectivity.open_thin_cutoff
#print axioms RicciFlow.Geometrization.HorotorusInjectivity.geodesic_apex
#print axioms RicciFlow.Geometrization.HorotorusInjectivity.figure_eight_shortest
