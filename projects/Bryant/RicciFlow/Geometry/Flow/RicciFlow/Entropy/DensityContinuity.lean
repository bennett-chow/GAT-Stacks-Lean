/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.DensityFunctionals
import RicciFlow.Geometry.Operator.Gradient.FamilyContinuity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Potential.Smoothness
import DifferentialGeometry.Analysis.Integration.Measure.Family.CompactSupportContinuity

/-! # Entropy integral continuity on physical positive-time sets

Within-set smoothness supplies actual gradient energy continuity and moving
volume integral continuity, including closed endpoints. No off-slab PDE is used.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
namespace DifferentialGeometry.PDE.RicciFlow.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
omit [I.Boundaryless] in
/-- Nash entropy is continuous on the actual positive time set, including endpoints. -/
theorem densityNashEntropy_continuousOn
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (J ×ˢ univ))
    (htime : J ⊆ Ioi (0 : ℝ)) (hpos : ∀ r ∈ J, ∀ x, 0 < u r x) :
    ContinuousOn (fun r => densityNashEntropy (g r) r (u r)) J := by
  have hf := contMDiffOn_perelmanPotential (Module.finrank ℝ E) hu
    (fun p hp => htime hp.1) (fun p hp => hpos p.1 hp.1 p.2)
  have hi := continuousOn_integral_riemannianVolumeMeasure_of_compact_support g
    (fun α i j => (chartGramMatrix_joint_contMDiffOn g J hg α i j).continuousOn)
    (fun r x => u r x * perelmanPotential (Module.finrank ℝ E) r (u r) x)
    (hu.continuousOn.mul hf.continuousOn) isCompact_univ
    (fun _ _ _ h => (h (mem_univ _)).elim)
  exact hi.sub continuousOn_const

/-- Actual target energy is continuous up to physical endpoints from within-slab
metric/density smoothness and actual scalar continuity. -/
theorem densityPerelmanEnergy_continuousOn
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (J ×ˢ univ))
    (htime : J ⊆ Ioi (0 : ℝ)) (hpos : ∀ r ∈ J, ∀ x, 0 < u r x)
    (hR : ContinuousOn (fun p : ℝ × M => metricScalarAt (g p.1) p.2) (J ×ˢ univ)) :
    ContinuousOn (fun r => densityPerelmanEnergy (g r) r (u r)) J := by
  have hf := contMDiffOn_perelmanPotential (Module.finrank ℝ E) hu
    (fun p hp => htime hp.1) (fun p hp => hpos p.1 hp.1 p.2)
  have hq := gradient_norm_sq_continuousOn_family g hg
    (fun r => perelmanPotential (Module.finrank ℝ E) r (u r)) hf
  have hq' : ContinuousOn (fun p : ℝ × M =>
      normGradSqFun (g p.1) (perelmanPotential (Module.finrank ℝ E) p.1 (u p.1)) p.2)
      (J ×ˢ univ) := by simpa only [normGradSqFun, gradient_eq_gradFun] using hq
  exact continuousOn_integral_riemannianVolumeMeasure_of_compact_support g
    (fun α i j => (chartGramMatrix_joint_contMDiffOn g J hg α i j).continuousOn)
    (fun r x => u r x * (normGradSqFun (g r)
      (perelmanPotential (Module.finrank ℝ E) r (u r)) x + metricScalarAt (g r) x))
    (hu.continuousOn.mul (hq'.add hR)) isCompact_univ
    (fun _ _ _ h => (h (mem_univ _)).elim)

/-- W is continuous on a physical positive-time set, without a mass-one assumption. -/
theorem densityWEntropy_continuousOn
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (J ×ˢ univ))
    (htime : J ⊆ Ioi (0 : ℝ)) (hpos : ∀ r ∈ J, ∀ x, 0 < u r x)
    (hR : ContinuousOn (fun p : ℝ × M => metricScalarAt (g p.1) p.2) (J ×ˢ univ)) :
    ContinuousOn (fun r => densityWEntropy (g r) r (u r)) J := by
  have hf := contMDiffOn_perelmanPotential (Module.finrank ℝ E) hu
    (fun p hp => htime hp.1) (fun p hp => hpos p.1 hp.1 p.2)
  have hq := gradient_norm_sq_continuousOn_family g hg
    (fun r => perelmanPotential (Module.finrank ℝ E) r (u r)) hf
  have hq' : ContinuousOn (fun p : ℝ × M =>
      normGradSqFun (g p.1) (perelmanPotential (Module.finrank ℝ E) p.1 (u p.1)) p.2)
      (J ×ˢ univ) := by simpa only [normGradSqFun, gradient_eq_gradFun] using hq
  exact continuousOn_integral_riemannianVolumeMeasure_of_compact_support g
    (fun α i j => (chartGramMatrix_joint_contMDiffOn g J hg α i j).continuousOn)
    (fun r x => u r x * (r * (normGradSqFun (g r)
      (perelmanPotential (Module.finrank ℝ E) r (u r)) x + metricScalarAt (g r) x) +
      perelmanPotential (Module.finrank ℝ E) r (u r) x - (Module.finrank ℝ E : ℝ)))
    (hu.continuousOn.mul
      (((continuousOn_fst.mul (hq'.add hR)).add hf.continuousOn).sub continuousOn_const))
    isCompact_univ (fun _ _ _ h => (h (mem_univ _)).elim)
end DifferentialGeometry.PDE.RicciFlow.Entropy
