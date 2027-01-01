/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity
import DifferentialGeometry.Analysis.Calculus.Matrix.Determinant
import DifferentialGeometry.Bundle.Hom

/-!
# Joint regularity of the intrinsic density between varying metrics

Both metrics and the evaluation point may vary with an arbitrary parameter.
The hypotheses concern their actual bilinear coefficient sections. Positivity,
coordinate independence and the measure law belong to the canonical density
already provided by the pinned library. No candidate ratio is supplied.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff Matrix.Norms.Elementwise
open DifferentialGeometry DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure
namespace DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]

/-- The actual coordinate density of a metric family along an actual base map. -/
private theorem chartDensity_at (g : P → SmoothRiemannianMetric I M) (f : P → M)
    (p₀ : P) {n : ℕ∞}
    (hg : ContMDiffAt IP (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun p => (⟨f p, (g p).inner (f p)⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) p₀) :
    ContMDiffAt IP 𝓘(ℝ, ℝ) n
      (fun p => chartDensity (g p) (f p₀) (f p)) p₀ := by
  have hf := (Bundle.contMDiffAt_totalSpace.mp hg).1
  have hv (i : Fin (Module.finrank ℝ E)) : ContMDiffAt IP I.tangent n
      (fun p => (⟨f p, chartBasisVecFiber (I := I) (f p₀) i (f p)⟩ : TangentBundle I M)) p₀ := by
    have hi := (chartBasisVec_contMDiffOn (I := I) (f p₀) i).contMDiffAt
      ((trivializationAt E (TangentSpace I) (f p₀)).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I) (f p₀)))
    exact (hi.of_le (WithTop.coe_le_coe.mpr le_top)).comp p₀ hf
  have hGram : ContMDiffAt IP
      𝓘(ℝ, Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ) n
      (fun p => fun i j => chartGramMatrix (g p) (f p₀) (f p) i j) p₀ := by
    refine contMDiffAt_pi_space.mpr fun i => contMDiffAt_pi_space.mpr fun j => ?_
    have h : ContMDiffAt IP (I.prod 𝓘(ℝ, ℝ)) n
        (fun p => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (f p)
          ((g p).inner (f p)
            (chartBasisVecFiber (I := I) (f p₀) i (f p))
            (chartBasisVecFiber (I := I) (f p₀) j (f p)))) p₀ :=
      hg.clm_bundle_apply₂ (hv i) (hv j)
    have hv := (Bundle.contMDiffAt_totalSpace.mp h).2
    simpa only [chartGramMatrix_apply, Bundle.Trivial.fiberBundle_trivializationAt',
      Bundle.Trivial.trivialization_apply] using hv
  have hdet := (Matrix.contDiff_det (𝕜 := ℝ) (R := ℝ)
    (ι := Fin (Module.finrank ℝ E)) (n := (n : ℕ∞ω))).contMDiff.contMDiffAt.comp p₀ hGram
  have hne := ne_of_gt (chartGramMatrix_det_pos (g p₀) (f p₀)
    (mem_baseSet_trivializationAt E (TangentSpace I) (f p₀)))
  exact (Real.contDiffAt_sqrt hne).contMDiffAt.comp p₀ hdet


variable [T2Space M] [SigmaCompactSpace M]

/-- Joint regularity of the actual intrinsic volume ratio for two varying metrics.
Only the actual coefficient sections along the evaluation map are inputs. -/
theorem contMDiffAt_riemannianVolumeDensity_family
    (q h : P → SmoothRiemannianMetric I M) (f : P → M)
    (p₀ : P) {n : ℕ∞}
    (hq : ContMDiffAt IP (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun p => (⟨f p, (q p).inner (f p)⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) p₀)
    (hh : ContMDiffAt IP (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun p => (⟨f p, (h p).inner (f p)⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) p₀) :
    ContMDiffAt IP 𝓘(ℝ, ℝ) n
      (fun p => riemannianVolumeDensity (q p) (h p) (f p)) p₀ := by
  have hf := (Bundle.contMDiffAt_totalSpace.mp hq).1
  have hdiv := (chartDensity_at h f p₀ hh).div₀ (chartDensity_at q f p₀ hq)
    (ne_of_gt (chartDensity_pos (q p₀) (f p₀) (mem_chart_source H (f p₀))))
  apply hdiv.congr_of_eventuallyEq
  filter_upwards [hf.continuousAt ((chartAt H (f p₀)).open_source.mem_nhds
    (mem_chart_source H (f p₀)))] with p hp
  exact riemannianVolumeDensity_apply_of_mem_chart_source (q p) (h p) (f p₀) hp

end DifferentialGeometry.Integral.Measure
