/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! # Smoothing the surface of collapse labels

The model computes the actual orthogonal projections on the normal lines
of two planes in a normal cross-section. The resulting smoothed graph has
the third Euclidean coordinate as a free product direction. The final rank
estimate applies to the linearization of the geometric projection.
-/

noncomputable section
open scoped InnerProductSpace ContDiff NNReal
open Complex

namespace RicciFlow.Geometrization.CollapseLabelSurface

/-- The two real Euclidean coordinates are horizontal position and height. -/
def normal (a : ℝ) : ℂ := ⟨a, 3⟩

/-- The normalized average of the two actual orthogonal projections. -/
def average (u : ℝ) : ℂ →L[ℝ] ℂ :=
  ((1 + u) / 2) • (ℝ ∙ normal (-1)).starProjection +
    ((1 - u) / 2) • (ℝ ∙ normal 1).starProjection

private theorem plane_inner (v w : ℂ) :
    inner ℝ v w = v.re * w.re + v.im * w.im := by
  rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply']
  change (star v * w).re = _
  simp [Complex.mul_re, mul_comm]

/-- Applying the weighted average to an arbitrary vector gives the
symmetric 2-by-2 transverse matrix of the two chart normals. -/
-- BEGIN READER average_projection_matrix
theorem average_projection_matrix (u : ℝ) (v : ℂ) :
    average u v = ⟨(v.re - 3 * u * v.im) / 10, (9 * v.im - 3 * u * v.re) / 10⟩ := by
  simp only [average, add_apply, smul_apply,
    Submodule.starProjection_singleton, plane_inner, Complex.sq_norm, Complex.normSq_apply]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  all_goals dsimp [normal]; ring
-- END READER average_projection_matrix

def radius (u : ℝ) : ℝ := Real.sqrt (16 + 9 * u^2)

private theorem radius_sq (u : ℝ) : radius u ^ 2 = 16 + 9 * u ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem radius_ge (u : ℝ) : 4 ≤ radius u := by
  have h := Real.sqrt_nonneg (16 + 9 * u^2)
  change 0 ≤ radius u at h
  nlinarith [radius_sq u, sq_nonneg u]

def upper (u : ℝ) : ℝ := (5 + radius u) / 10
def lower (u : ℝ) : ℝ := (5 - radius u) / 10
def upperVector (u : ℝ) : ℂ := ⟨-3 * u, 4 + radius u⟩
def lowerVector (u : ℝ) : ℂ := ⟨4 + radius u, 3 * u⟩

/-- The orthogonal normal and tangent eigenvectors, and a uniform spectral
gap throughout the overlap where both local weights are nonnegative. -/
-- BEGIN READER separated_eigenvectors
theorem separated_eigenvectors {u : ℝ} (hu : |u| ≤ 1) :
    average u (upperVector u) = upper u • upperVector u ∧
    average u (lowerVector u) = lower u • lowerVector u ∧
    inner ℝ (upperVector u) (lowerVector u) = 0 ∧
    0 ≤ lower u ∧ lower u ≤ 1 / 10 ∧ 9 / 10 ≤ upper u ∧ upper u ≤ 1 := by
  have h₄ := radius_ge u
  have hu₂ : u^2 ≤ 1 := by
    nlinarith [(sq_le_sq₀ (abs_nonneg u) zero_le_one).mpr hu, sq_abs u]
  have h₅ : radius u ≤ 5 := by nlinarith [radius_sq u]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [average_projection_matrix]
    apply Complex.ext <;> simp [upperVector, upper, Complex.real_smul] <;> nlinarith [radius_sq u]
  · rw [average_projection_matrix]
    apply Complex.ext <;> simp [lowerVector, lower, Complex.real_smul] <;> nlinarith [radius_sq u]
  · rw [plane_inner]
    dsimp [upperVector, lowerVector]
    ring
  all_goals dsimp [lower, upper]; linarith
-- END READER separated_eigenvectors

/-- At equal weights both transverse directions are detected by the raw
average, even though each of the original maps projects to just one line. -/
-- BEGIN READER midpoint_average_has_trivial_kernel
theorem midpoint_average_has_trivial_kernel {w : ℂ} : average 0 w = 0 ↔ w = 0 := by
  constructor
  · intro h
    rw [average_projection_matrix] at h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    apply Complex.ext <;> simp_all
  · rintro rfl; exact map_zero _
-- END READER midpoint_average_has_trivial_kernel

/-- The near-one eigenspace of the actual average is exactly the displayed
one-dimensional normal space. -/
-- BEGIN READER upper_eigenspace
theorem upper_eigenspace {u : ℝ} (hu : |u| ≤ 1) (v : ℂ) :
    average u v = upper u • v ↔ v ∈ ℝ ∙ upperVector u := by
  have hden : 0 < 4 + radius u := by linarith [radius_ge u]
  constructor
  · intro h
    rw [average_projection_matrix] at h
    have hr : (v.re - 3 * u * v.im) / 10 = (5 + radius u) / 10 * v.re := by
      simpa [upper, Complex.real_smul] using congrArg Complex.re h
    rw [Submodule.mem_span_singleton]
    refine ⟨v.im / (4 + radius u), ?_⟩
    apply Complex.ext
    · rw [Complex.smul_re]
      change v.im / (4 + radius u) * (-3 * u) = v.re
      field_simp
      linarith
    · rw [Complex.smul_im]
      change v.im / (4 + radius u) * (4 + radius u) = v.im
      field_simp
  · rw [Submodule.mem_span_singleton]
    rintro ⟨c, rfl⟩
    rw [map_smul, (separated_eigenvectors hu).1, smul_comm]
-- END READER upper_eigenspace

/-- The model section of the normal line at (x,z), using centers at
heights ±1/5 and weights (1±x)/2. -/
def residual (x z : ℝ) : ℂ :=
  (ℝ ∙ upperVector x).starProjection ⟨x, z - x / 5⟩

def graphHeight (x : ℝ) : ℝ := x / 5 + (radius x - 4) / 3

/-- The common zero set of the projected displacement is exactly one
graph. This evaluates the actual orthogonal projection, including its
dependence on the moving eigenspace. -/
-- BEGIN READER residual_zero_iff_graph
theorem residual_zero_iff_graph (x z : ℝ) :
    residual x z = 0 ↔ z = graphHeight x := by
  rw [residual, Submodule.starProjection_apply_eq_zero_iff,
    Submodule.mem_orthogonal_singleton_iff_inner_left, plane_inner]
  change x * (-3 * x) + (z - x / 5) * (4 + radius x) = 0 ↔ z = _
  have hd : 0 < 4 + radius x := by linarith [radius_ge x]
  have hr := radius_sq x
  constructor
  · intro h
    apply (mul_right_inj' hd.ne').mp
    dsimp [graphHeight]
    nlinarith [h, hr]
  · rintro rfl
    dsimp [graphHeight]
    nlinarith [hr]
-- END READER residual_zero_iff_graph

/-- The graph is smooth; its slope at x is 1/5 + 3x/sqrt(16+9x²). -/
-- BEGIN READER smooth_graph_with_slope
theorem smooth_graph_with_slope (x : ℝ) :
    ContDiff ℝ ∞ graphHeight ∧ HasDerivAt graphHeight (1 / 5 + 3 * x / radius x) x := by
  have hpositive (y : ℝ) : 0 < 16 + 9 * y ^ 2 := by positivity
  have hs : ContDiff ℝ ∞ (fun y : ℝ => 16 + 9 * y^2) := by fun_prop
  constructor
  · unfold graphHeight radius
    exact (contDiff_id.div_const 5).add
      (((hs.sqrt fun y => (hpositive y).ne').sub contDiff_const).div_const 3)
  · have hd : HasDerivAt (fun y : ℝ => 16 + 9 * y ^ 2) (9 * (2 * x)) x := by
      simpa using HasDerivAt.const_add 16 (HasDerivAt.const_mul 9 ((hasDerivAt_id x).pow 2))
    have hr : HasDerivAt radius (9 * (2 * x) / (2 * radius x)) x :=
      HasDerivAt.sqrt hd (hpositive x).ne'
    have ha : HasDerivAt (fun y : ℝ => y / 5) (1 / 5) x :=
      HasDerivAt.div_const (hasDerivAt_id x) 5
    have hb : HasDerivAt (fun y => (radius y - 4) / 3) (9 * (2 * x) / (2 * radius x) / 3) x :=
      HasDerivAt.div_const (HasDerivAt.sub_const 4 hr) 3
    convert HasDerivAt.add ha hb using 1 <;> first | rfl | ring
-- END READER smooth_graph_with_slope

/-- The normal equation has exactly one zero in a buffered normal ball
when the derivative differs from the identity by at most one half and
the residual at its center occupies at most half of the available radius. -/
-- BEGIN READER normal_zero_in_ball
theorem normal_zero_in_ball {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (η : F → F) (dη : F → F →L[ℝ] F) {b : ℝ} (hb : 0 ≤ b)
    (hcenter : ‖η 0‖ ≤ b / 2)
    (hd : ∀ x ∈ Metric.closedBall 0 b, HasFDerivAt η (dη x) x)
    (hsmall : ∀ x ∈ Metric.closedBall 0 b, ‖ContinuousLinearMap.id ℝ F - dη x‖ ≤ 1 / 2) :
    ∃! x : F, x ∈ Metric.closedBall 0 b ∧ η x = 0 := by
  let s := Metric.closedBall (0 : F) b
  let G (x : F) := x - η x
  have h0 : (0 : F) ∈ s := Metric.mem_closedBall_self hb
  have hderiv (x : F) (hx : x ∈ s) :
      HasFDerivWithinAt G (ContinuousLinearMap.id ℝ F - dη x) s x :=
    ((hasFDerivAt_id x).sub (hd x hx)).hasFDerivWithinAt
  have hLip {x y : F} (hx : x ∈ s) (hy : y ∈ s) :
      ‖G y - G x‖ ≤ (1 / 2 : ℝ) * ‖y - x‖ :=
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hsmall (convex_closedBall 0 b) hx hy
  have hmaps : Set.MapsTo G s s := by
    intro x hx
    have hx' : ‖x‖ ≤ b := by simpa [s, Metric.mem_closedBall, dist_zero_right] using hx
    have hdif := hLip h0 hx
    rw [sub_zero] at hdif
    have hG0 : ‖G 0‖ = ‖η 0‖ := by simp [G]
    have htri := norm_le_norm_sub_add (G x) (G 0)
    rw [hG0] at htri
    change dist (G x) 0 ≤ b
    rw [dist_zero_right]
    linarith
  let f := hmaps.restrict G s s
  have hc : ContractingWith (1 / 2 : ℝ≥0) f := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (G x.val) (G y.val) ≤ _ * dist x.val y.val
    simpa [dist_eq_norm] using hLip y.property x.property
  let : Nonempty s := ⟨⟨0, h0⟩⟩
  let : CompleteSpace s := Metric.isClosed_closedBall.isComplete.completeSpace_coe
  let x := hc.fixedPoint f
  have hfixed := congrArg Subtype.val hc.fixedPoint_isFixedPt.eq
  change (x.val - η x.val) = x.val at hfixed
  refine ⟨x.val, ⟨x.property, sub_eq_self.mp hfixed⟩, ?_⟩
  rintro y ⟨hy, hzero⟩
  apply congrArg Subtype.val (a₁ := (⟨y, hy⟩ : s)) (a₂ := x)
  apply hc.fixedPoint_unique
  apply Subtype.ext
  change y - η y = y
  simp [hzero]
-- END READER normal_zero_in_ball

/-- A small error in the ambient derivative preserves full rank on the
horizontal directions. The perturbed map already takes values in W. -/
-- BEGIN READER close_horizontal_map_surjective
theorem close_horizontal_map_surjective
    {U W H : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : U →ₗ[ℝ] H) (B : U →ₗ[ℝ] W) (ι : W →ₗ[ℝ] H)
    {σ ε : ℝ} (hgap : ε < σ) (hdim : Module.finrank ℝ U = Module.finrank ℝ W)
    (hlower : ∀ v : U, σ * ‖v‖ ≤ ‖A v‖)
    (herror : ∀ v : U, ‖ι (B v) - A v‖ ≤ ε * ‖v‖) : Function.Surjective B := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have he := herror v
  rw [hv, map_zero, zero_sub, norm_neg] at he
  by_contra hn
  exact (not_lt_of_ge ((hlower v).trans he)) (mul_lt_mul_of_pos_right hgap (norm_pos_iff.mpr hn))
-- END READER close_horizontal_map_surjective

end RicciFlow.Geometrization.CollapseLabelSurface

#print axioms RicciFlow.Geometrization.CollapseLabelSurface.average_projection_matrix
#print axioms RicciFlow.Geometrization.CollapseLabelSurface.separated_eigenvectors
#print axioms RicciFlow.Geometrization.CollapseLabelSurface.midpoint_average_has_trivial_kernel
#print axioms RicciFlow.Geometrization.CollapseLabelSurface.upper_eigenspace
#print axioms RicciFlow.Geometrization.CollapseLabelSurface.residual_zero_iff_graph
#print axioms RicciFlow.Geometrization.CollapseLabelSurface.smooth_graph_with_slope
#print axioms RicciFlow.Geometrization.CollapseLabelSurface.normal_zero_in_ball
#print axioms RicciFlow.Geometrization.CollapseLabelSurface.close_horizontal_map_surjective
