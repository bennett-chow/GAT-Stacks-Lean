/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Comparison.Variation.LocalSecondVariation

/-!
# Local second variation with a general variation field

Supports ER-DIST-energy-barrier without assuming globally smooth variations
or parallel variation fields. All energies and index forms are geometric.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The index density of a variation depends only on its joint germ. -/
theorem centralIndexFormIntegrand_eq_of_eventuallyEq (g : SmoothRiemannianMetric I M)
    {d f : ℝ × ℝ → M} {t : ℝ} (h : d =ᶠ[𝓝 (0, t)] f) :
    indexFormIntegrand (I := I) g (fun u => d (0, u))
      (centralVariationField (I := I) (Function.curry d))
      (centralVariationField (I := I) (Function.curry d)) t =
    indexFormIntegrand (I := I) g (fun u => f (0, u))
      (centralVariationField (I := I) (Function.curry f))
      (centralVariationField (I := I) (Function.curry f)) t := by
  have hp := h.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
  have hv := centralVariationField_eventuallyEq (I := I) h
  have hc := covDerivAlong_congr_curve g
    (centralVariationField (I := I) (Function.curry d))
    (centralVariationField (I := I) (Function.curry f)) hp hv
  have hb := h.self_of_nhds
  have hr := centralCurvatureDensity_eq_of_eventuallyEq g h
  change g.inner (d (0, t)) _ _ - centralCurvatureDensity g (Function.curry d) t =
    g.inner (f (0, t)) _ _ - centralCurvatureDensity g (Function.curry f) t
  erw [hc, hb, hr]
  rfl

/-- Full index-form second variation for a locally smooth variation with geodesic
endpoint curves. The variation field need not be parallel. -/
theorem secondVariation_curveEnergy_geodesicEndpoints_local
    (g : SmoothRiemannianMetric I M) (f : ℝ × ℝ → M) {L : ℝ} (hL : 0 < L)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hsub : ({0} ×ˢ Icc 0 L) ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f U)
    (hcentral : IsGeodesicOn (I := I) g (fun t => f (0, t)) (Icc 0 L))
    (hinitial : HasGeodesicEquationAt (I := I) g (fun s => f (s, 0)) 0)
    (hterminal : HasGeodesicEquationAt (I := I) g (fun s => f (s, L)) 0) :
    HasDerivAt (deriv (fun s => curveEnergy (I := I) g (fun t => f (s, t)) 0 L))
      (2 * indexForm (I := I) g (fun t => f (0, t)) 0 L
        (centralVariationField (I := I) (Function.curry f))
        (centralVariationField (I := I) (Function.curry f))) 0 := by
  obtain ⟨d, hd, heq⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_global_smooth_variation_eq_jointly_near_slice
      hL.le hU hsub hf
  have hjoint : ∀ t ∈ Icc (0 : ℝ) L, d =ᶠ[𝓝 (0, t)] f := heq.self_of_nhds
  have hpath (t : ℝ) (ht : t ∈ Icc (0 : ℝ) L) :
      (fun u => d (0, u)) =ᶠ[𝓝 t] (fun u => f (0, u)) :=
    (hjoint t ht).comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
  have hd8 : IsSmoothVariation (I := I) (Function.curry d) := by
    unfold IsSmoothVariation
    have hh : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (8 : ℕ) d := hd.of_le (by decide)
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hh
    exact hh
  have hg : IsGeodesicOn (I := I) g (fun t => d (0, t)) (Icc 0 L) := by
    intro t ht
    exact HasGeodesicEquationAt.congr_of_eventuallyEq_at
      (hpath t ht).eq_of_nhds (hpath t ht) (hcentral t ht)
  have hend (t : ℝ) (ht : t ∈ Icc (0 : ℝ) L)
      (hgt : HasGeodesicEquationAt (I := I) g (fun s => f (s, t)) 0) :
      HasGeodesicEquationAt (I := I) g (fun s => d (s, t)) 0 := by
    have hs := (hjoint t ht).comp_tendsto (continuous_id.prodMk continuous_const).continuousAt
    exact HasGeodesicEquationAt.congr_of_eventuallyEq_at hs.eq_of_nhds hs hgt
  have hE : (fun s => curveEnergy (I := I) g (fun t => d (s, t)) 0 L) =ᶠ[𝓝 (0 : ℝ)]
      (fun s => curveEnergy (I := I) g (fun t => f (s, t)) 0 L) := by
    filter_upwards [heq] with s hs
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hL.le] at ht
    exact (speedSq_eventuallyEq g (hs t ht)).eq_of_nhds
  have hsecond := secondVariation_curveEnergy_geodesicEndpoints
    g (Function.curry d) L hd8 hL hg
    (hend 0 ⟨le_rfl, hL.le⟩ hinitial) (hend L ⟨hL.le, le_rfl⟩ hterminal)
  have hi : indexForm (I := I) g (fun t => d (0, t)) 0 L
      (centralVariationField (I := I) (Function.curry d))
      (centralVariationField (I := I) (Function.curry d)) =
      indexForm (I := I) g (fun t => f (0, t)) 0 L
        (centralVariationField (I := I) (Function.curry f))
        (centralVariationField (I := I) (Function.curry f)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hL.le] at ht
    exact centralIndexFormIntegrand_eq_of_eventuallyEq g (hjoint t ht)
  erw [hi] at hsecond
  exact hsecond.congr_of_eventuallyEq hE.deriv.symm

end DifferentialGeometry.Geometry.Riemannian.Variation
