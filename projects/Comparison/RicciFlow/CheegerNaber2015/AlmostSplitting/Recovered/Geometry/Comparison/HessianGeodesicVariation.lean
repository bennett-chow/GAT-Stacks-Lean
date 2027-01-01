/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramDerivative
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientSegments
import DifferentialGeometry.Geometry.Comparison.Hessian.AlongGeodesic
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Smoothness

/-! Hessian control of scalar derivatives along actual geodesics.
The second-derivative identity is CC96 (2.30), printed p.201; the estimate
below is its zero-model integral consequence for the splitting argument. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Tensor0SBundle
open Geometry.Riemannian Geometry.Riemannian.Geodesic Geometry.Riemannian.Exponential
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The variation of the actual derivative along a geodesic is bounded by
the integral of the invariant Hessian norm times the actual squared speed.
Only smoothness near the traced segment is required of the scalar function. -/
theorem enorm_deriv_comp_geodesic_sub_le_lintegral_hessian_speedSq
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    {γ : ℝ → M} (hcont : Continuous γ) (hgeo : IsGeodesic g γ)
    {a b : ℝ} (hab : a ≤ b) (hpath : MapsTo γ (Icc a b) U) :
    ‖deriv (f ∘ γ) b - deriv (f ∘ γ) a‖ₑ ≤
      ∫⁻ t in Icc a b, ENNReal.ofReal
        (Real.sqrt (normSq0S g (γ t) 2 (hessTensorAt g f (γ t))) *
          g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)) := by
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := isGeodesic_contMDiff g hgeo hcont
  have hpre : IsOpen (γ ⁻¹' U) := hU.preimage hγ.continuous
  have hcomp : ContDiffOn ℝ ∞ (f ∘ γ) (γ ⁻¹' U) :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp hγ.contMDiffOn (fun _ ht => ht))
  have hd : ContDiffOn ℝ 1 (deriv (f ∘ γ)) (Icc a b) :=
    (hcomp.deriv_of_isOpen hpre (by simp)).mono hpath
  apply (enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hd hab).trans
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  have hsecond := deriv2_comp_geo_on g hU hf hγ hgeo (hpath ht)
  change deriv (deriv (f ∘ γ)) t = hessFun g f (γ t)
    (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) at hsecond
  rw [hsecond, ← ofReal_norm, Real.norm_eq_abs]
  apply ENNReal.ofReal_le_ofReal
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis g (γ t)
  have hb := abs_apply_le_sqrt_normSq0S g (γ t) 2 basis hON
    (hessTensorAt g f (γ t))
    (Geometry.Curvature.vec2 (I := I)
      (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (mfderiv 𝓘(ℝ, ℝ) I γ t 1))
  have hb' : |hessFun g f (γ t)
      (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)| ≤
      Real.sqrt (normSq0S g (γ t) 2 (hessTensorAt g f (γ t))) *
        (Real.sqrt (g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)
          (mfderiv 𝓘(ℝ, ℝ) I γ t 1)) *
        Real.sqrt (g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)
          (mfderiv 𝓘(ℝ, ℝ) I γ t 1))) := by
    simpa [hessTensorAt_apply, Fin.prod_univ_two, Geometry.Curvature.vec2, pow_two] using hb
  simpa only [Real.mul_self_sqrt (metric_inner_self_nonneg g _ _)] using hb'
end DifferentialGeometry
