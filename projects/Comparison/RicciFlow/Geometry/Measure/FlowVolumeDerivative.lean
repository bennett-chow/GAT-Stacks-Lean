/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.Geometry.Measure.MetricDensityVariation
import DifferentialGeometry.Geometry.Metric.LieDerivative.Flow
import DifferentialGeometry.Geometry.Comparison.Volume.DiffeomorphVolume
import Mathlib.Tactic

/-! The volume Jacobian of an actual smooth flow satisfies the divergence equation. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Integral.Measure
open Geometry.Connection Geometry.Operator Geometry.Riemannian.Variation
  PDE.RicciFlow.Pullback PDE.DeTurck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The actual pulled-back metric density evolves by divergence along the
flow. The flow equation and joint smoothness refer to the same diffeomorphisms. -/
theorem hasDerivAt_riemannianVolumeDensity_flow
    (g : SmoothRiemannianMetric I M)
    (X : ℝ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (T : ℝ) (Φ : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hΦ : ∀ x : M, ∀ t ∈ Ioo (0 : ℝ) T,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s => Φ s x) (Ici (0 : ℝ)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (Φ t x))))
    (hjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × M => Φ p.1 p.2) (Ioo (0 : ℝ) T ×ˢ univ))
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) (x : M) :
    HasDerivAt (fun s => riemannianVolumeDensity g (Diffeomorph.pullbackMetric g (Φ s)) x)
      (divergence (LeviCivita g) (X t) (Φ t x) *
        riemannianVolumeDensity g (Diffeomorph.pullbackMetric g (Φ t)) x) t := by
  let e := (Φ t).mfderivToContinuousLinearEquiv (by simp : (∞ : WithTop ℕ∞) ≠ 0) x
  let B := ((LeviCivita g) (X t) (Φ t x)).toLinearMap
  let A := e.toLinearEquiv.symm.conj B
  have he (v : TangentSpace I x) : e v = mfderiv I I (Φ t) x v := by
    exact congrArg (fun f : TangentSpace I x →L[ℝ] TangentSpace I (Φ t x) => f v)
      (Diffeomorph.mfderivToContinuousLinearEquiv_coe (Φ := Φ t) (x := x)
        (by simp : (∞ : WithTop ℕ∞) ≠ 0))
  have hA (v : TangentSpace I x) : e (A v) = B (e v) := by
    change e (e.symm (B (e v))) = B (e v)
    exact e.apply_symm_apply _
  have hmetric (v w : TangentSpace I x) :
      HasDerivAt (fun s => (Diffeomorph.pullbackMetric g (Φ s)).inner x v w)
        ((Diffeomorph.pullbackMetric g (Φ t)).inner x (A v) w +
          (Diffeomorph.pullbackMetric g (Φ t)).inner x v (A w)) t := by
    have hh := (flow_metric_pairing_hasDerivWithinAt g X T Φ hΦ hjoint t ht x v w).hasDerivAt
      (Ici_mem_nhds ht.1)
    simp only [cartan_formula_for_lie_deriv_metric] at hh
    simpa only [hasDerivAt_iff_tendsto, Diffeomorph.pullbackMetric_inner,
      ← he, hA, B, ContinuousLinearMap.coe_coe, smul_eq_mul, Real.norm_eq_abs] using hh
  have hd := hasDerivAt_riemannianVolumeDensity_of_inner_variation
    g (fun s => Diffeomorph.pullbackMetric g (Φ s)) t x A hmetric
  have htrace : LinearMap.trace ℝ (TangentSpace I x) A =
      divergence (LeviCivita g) (X t) (Φ t x) :=
    LinearMap.trace_conj' B e.toLinearEquiv.symm
  simpa only [htrace] using hd
end DifferentialGeometry.Integral.Measure
