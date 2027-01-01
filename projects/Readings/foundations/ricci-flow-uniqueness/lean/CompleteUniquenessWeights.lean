/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.IsometryComplete
import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Uniqueness on complete slices and an exponential volume weight

A fixed initial isometry identifies two bounded-curvature Ricci flows when the
reference solution has a preceding time interval. We also give the unbuffered
scalar energy comparison and compute the weighted radial tail of hyperbolic
three-space. The full parabolic energy estimate is proved in the book.
-/

noncomputable section

open Bundle Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology

namespace RicciFlow.CompleteUniquenessWeights

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

/-- One initial identification works at every later time. Only the reference
flow needs to exist before the comparison time. -/
theorem forward_isometry_against_buffered_reference
    {D₁ D₂ : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D₁)
    (G : SolutionOn (I := I) (M := M) D₂) (hS : IsSolutionOn S) (hG : IsSolutionOn G)
    {a₀ a b K L : ℝ} (hbuffer : a₀ < a) (hab : a < b)
    (hSdom : Icc a b ⊆ D₁.carrier) (hGdom : Icc a₀ b ⊆ D₂.carrier)
    (hSreg : Ioo a b ⊆ D₁.regular) (hGreg : Ioo a₀ b ⊆ D₂.regular)
    (hcomplete : RiemannianMetricComplete (G.base.metric a₀))
    (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hSrm : ∀ t ∈ Icc a b, ∀ x : M, normSq0S (S.base.metric t) x 4 (S.base.rm04 t x) ≤ K)
    (hGrm : ∀ t ∈ Icc a₀ b, ∀ x : M, normSq0S (G.base.metric t) x 4 (G.base.rm04 t x) ≤ L)
    (Φ : M ≃ₘ⟮I, I⟯ M)
    (hstart : Diffeomorph.pullbackMetricCross (S.base.metric a) Φ = G.base.metric a) :
    ∀ t ∈ Icc a b, Diffeomorph.pullbackMetricCross (S.base.metric t) Φ = G.base.metric t := by
  let P := S.pullback Φ
  have hP : IsSolutionOn P := IsSolutionOn.pullback S hS Φ
  have hPrm : ∀ t ∈ Icc a b, ∀ x : M,
      normSq0S (P.base.metric t) x 4 (P.base.rm04 t x) ≤ K := by
    intro t ht x
    change normSq0S (Diffeomorph.pullbackMetricCross (S.base.metric t) Φ) x 4
      (metricRm04At (Diffeomorph.pullbackMetricCross (S.base.metric t) Φ) x) ≤ K
    rw [DifferentialGeometry.CheegerGromovCompactness.riemannNormSq_cross]
    exact hSrm t ht (Φ x)
  exact forward_unique_on_closed_slab_of_complete_bounded_curvature_of_buffered_reference
    P G hP hG hbuffer hab hSdom hGdom hSreg hGreg hcomplete hK hL hPrm hGrm hstart

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [ConnectedSpace M] in
/-- For an isometry of a slice, the sectional curvature of a tangent pair
agrees with that of its derivative image. -/
theorem sectional_of_slice_isometry (g : SmoothRiemannianMetric I M) (Φ : M ≃ₘ⟮I, I⟯ M)
    (hg : Diffeomorph.pullbackMetricCross g Φ = g) (x : M) (v w : TangentSpace I x) :
    Riemannian.sectionalCurvature g x v w =
      Riemannian.sectionalCurvature g (Φ x)
        (mfderiv I I (Φ : M → M) x v) (mfderiv I I (Φ : M → M) x w) := by
  calc
    _ = Riemannian.sectionalCurvature (Diffeomorph.pullbackMetricCross g Φ) x v w := by rw [hg]
    _ = _ := by
      simp only [Riemannian.sectionalCurvature_eq_metricRm04StandardAt_div,
        metricRm04Standard_pullbackCross, Diffeomorph.pullbackMetricCross_inner]

end Geometry

/-- An integrable square-root singularity in the energy coefficient permits
comparison from the true initial time. -/
theorem energy_zero_from_initial {F : ℝ → ℝ} {C T : ℝ} (hT : 0 ≤ T)
    (hcont : ContinuousOn F (Icc 0 T)) (hzero : F 0 = 0)
    (hpos : ∀ t ∈ Icc 0 T, 0 ≤ F t)
    (hd : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ F t)
    (hbound : ∀ t ∈ Ioo 0 T, deriv F t ≤ C * (1 + 1 / Real.sqrt t) * F t) :
    ∀ t ∈ Icc 0 T, F t = 0 := by
  let w := fun t : ℝ => Real.exp (-C * (t + 2 * Real.sqrt t))
  have hw (t : ℝ) (ht : 0 < t) : HasDerivAt w (w t * (-C * (1 + 1 / Real.sqrt t))) t := by
    have hs := (Real.hasDerivAt_sqrt ht.ne').const_mul 2
    have hp := (((hasDerivAt_id t).add hs).const_mul (-C)).exp
    convert hp using 1 <;> dsimp [w, id]
    ring
  have deriv_prod (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (fun s => w s * F s)
        (w t * (-C * (1 + 1 / Real.sqrt t)) * F t + w t * deriv F t) t :=
    (hw t ht.1).mul (hd t ht).hasDerivAt
  have hanti : AntitoneOn (fun t => w t * F t) (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    · exact (show Continuous w by dsimp [w]; fun_prop).continuousOn.mul hcont
    · rw [interior_Icc]
      exact fun t ht => (deriv_prod t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(deriv_prod t ht).deriv]
      have hb := mul_le_mul_of_nonneg_left (hbound t ht) (Real.exp_nonneg _ : 0 ≤ w t)
      linarith only [hb]
  intro t ht
  have hz := hanti ⟨le_rfl, hT⟩ ht ht.1
  change w t * F t ≤ w 0 * F 0 at hz
  rw [hzero, mul_zero] at hz
  exact le_antisymm (nonpos_of_mul_nonpos_right hz (Real.exp_pos _)) (hpos t ht)

/-- Exact radial density on hyperbolic three-space, after dividing out the
constant angular volume and the constant spatial rescaling. -/
theorem hyperbolic_weight_density (rate r : ℝ) :
    4 * Real.exp (-rate * r) * Real.sinh r ^ 2 =
      Real.exp ((2 - rate) * r) * (1 - Real.exp (-2 * r)) ^ 2 := by
  have h : Real.exp (-r) = Real.exp r * Real.exp (-2 * r) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [Real.sinh_eq, h]
  have hp : Real.exp ((2 - rate) * r) = Real.exp (-rate * r) * Real.exp r ^ 2 := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hp]
  ring

/-- The borderline exponential weight leaves a positive shell density at infinity. -/
theorem critical_shell_limit :
    Tendsto (fun r : ℝ => 4 * Real.exp (-2 * r) * Real.sinh r ^ 2) atTop (𝓝 1) := by
  have hz : Tendsto (fun r : ℝ => Real.exp (-2 * r)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (by norm_num) tendsto_id)
  simp_rw [hyperbolic_weight_density (2 : ℝ), sub_self, zero_mul, Real.exp_zero, one_mul]
  simpa using (tendsto_const_nhds (x := (1 : ℝ)) |>.sub hz).pow 2

/-- Actual improper integral of the weight in the figure, beyond any real radius. -/
theorem hyperbolic_tail (R : ℝ) :
    (∫ r : ℝ in Ioi R, 4 * Real.exp (-3 * r) * Real.sinh r ^ 2) =
      Real.exp (-R) - (2 / 3) * Real.exp (-3 * R) + (1 / 5) * Real.exp (-5 * R) := by
  have expand (r : ℝ) :
      4 * Real.exp (-3 * r) * Real.sinh r ^ 2 =
        Real.exp (-1 * r) - 2 * Real.exp (-3 * r) + Real.exp (-5 * r) := by
    rw [hyperbolic_weight_density (3 : ℝ)]
    norm_num1
    have mul_exp (a b : ℝ) : Real.exp (a * r) * Real.exp (b * r) = Real.exp ((a + b) * r) := by
      rw [← Real.exp_add, add_mul]
    have h₁ := mul_exp (-1) (-2)
    have h₂ := mul_exp (-3) (-2)
    norm_num at h₁ h₂
    norm_num
    linear_combination (Real.exp (-(2 * r)) - 2) * h₁ + h₂
  have hi (a : ℝ) (ha : a < 0) := integrableOn_exp_mul_Ioi ha R
  simp_rw [expand]
  have hsum : IntegrableOn (fun r : ℝ => Real.exp (-1 * r) - 2 * Real.exp (-3 * r))
      (Ioi R) := (hi (-1) (by norm_num)).sub ((hi (-3) (by norm_num)).const_mul 2)
  rw [integral_add hsum
      (hi (-5) (by norm_num)),
    integral_sub (hi (-1) (by norm_num)) ((hi (-3) (by norm_num)).const_mul 2),
    integral_const_mul]
  rw [integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0),
    integral_exp_mul_Ioi (by norm_num : (-3 : ℝ) < 0),
    integral_exp_mul_Ioi (by norm_num : (-5 : ℝ) < 0)]
  ring_nf

end RicciFlow.CompleteUniquenessWeights
