/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Comparison.Variation.EndpointExponential
import RicciFlow.Geometry.Comparison.Variation.LocalSecondVariation
import RicciFlow.Geometry.Comparison.Variation.ParametricEnergy

/-!
# Actual endpoint energy second variation

The constructed exponential family realizes the prescribed index form.
The proof uses actual geodesic endpoint curves and the actual slice derivative.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Manifold Bundle MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open scoped Topology ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {n : ℕ}

/-- The actual simultaneous endpoint ray has the actual prescribed-field energy second variation. -/
theorem secondVariation_endpointExpVariation
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (e : Fin (n + 1) → (r : ℝ) → TangentSpace I (γ r))
    (he : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r => (⟨γ r, e i r⟩ : TangentBundle I M)))
    {L : ℝ} (hL : 0 < L) (hgeo : IsGeodesicOn g γ (Icc 0 L))
    (u v : Fin (n + 1) → ℝ) :
    HasDerivAt (deriv (fun s : ℝ => curveEnergy g
      (fun r => endpointExpVariation g L e (s • u) (s • v) r) 0 L))
      (2 * indexForm g γ 0 L (endpointInterpolationField L e u v)
        (endpointInterpolationField L e u v)) 0 := by
  let f := fun p : ℝ × ℝ => endpointExpVariation g L e (p.1 • u) (p.1 • v) p.2
  have hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f :=
    (endpointExpVariation_contMDiff g hg L e hγ he).comp
      (((contDiff_fst.smul contDiff_const).prodMk
        (contDiff_fst.smul contDiff_const)).prodMk contDiff_snd).contMDiff
  have hc : (fun r => f (0, r)) = γ := by
    funext r
    simp [f]
  have hcentral : IsGeodesicOn g (fun r => f (0, r)) (Icc 0 L) := by
    rw [hc]
    exact hgeo
  have hstart : HasGeodesicEquationAt g (fun s => f (s, 0)) 0 :=
    (endpointExpVariation_ray g hg L e u v 0).1 0
  have hend : HasGeodesicEquationAt g (fun s => f (s, L)) 0 :=
    (endpointExpVariation_ray g hg L e u v L).1 0
  have hs := secondVariation_curveEnergy_geodesicEndpoints_local g f hL isOpen_univ
    (subset_univ _) hf.contMDiffOn hcentral hstart hend
  have hv : (fun r => (centralVariationField (I := I) (Function.curry f) r : E)) =
      (fun r => (endpointInterpolationField L e u v r : E)) := by
    funext r
    exact (endpointExpVariation_ray g hg L e u v r).2
  erw [hc] at hs
  simpa only [hv] using hs

end DifferentialGeometry.Geometry.Riemannian.Variation
