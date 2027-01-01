/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.DensityFunctionals
import RicciFlow.Geometry.Operator.Hessian.FamilyContinuity
import DifferentialGeometry.Geometry.Metric.Family.TensorNorm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Potential.Smoothness
import DifferentialGeometry.Analysis.Integration.Measure.Family.CompactSupportContinuity

/-! # Continuity of actual Perelman dissipation integrals

The weighted canonical Ricci-Hessian square varies continuously on physical
parameter sets. The tensor shift is arbitrary and may vary with time.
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
/-- The actual weighted Ricci-Hessian square integral is continuous on a physical
parameter set, with an arbitrary continuous metric shift. -/
theorem integral_ricciHessian_shift_continuousOn
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (hmetric : tensor0SFamilyContinuousOnSet 2 J
      (fun r x => metricTensorField (g r) x))
    (hRic : tensor0SFamilyContinuousOnSet 2 J (fun r x => metricRicciAt (g r) x))
    (f : ℝ → C^∞⟮I, M; ℝ⟯)
    (hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) (J ×ˢ univ))
    (u : ℝ → M → ℝ) (hu : ContinuousOn (Function.uncurry u) (J ×ˢ univ))
    (c : ℝ → ℝ) (hc : ContinuousOn c J) :
    ContinuousOn (fun r => ∫ x, u r x * normSq0S (g r) x 2
      (metricRicciAt (g r) x +
        hessianSec (metricCov (g r)) (metricCov_smooth (g r)) (f r) (f r).contMDiff x -
          c r • metricTensor0S (g r) x)
      ∂riemannianVolumeMeasure (I := I) (M := M) (g r)) J := by
  have hH := hessianSec_family_continuousOn g hJ hg f hf
  have hC : Continuous (fun q : {r : ℝ // r ∈ J} × M => -c q.1.1) :=
    ((continuousOn_iff_continuous_domRestrict.mp hc).comp continuous_fst).neg
  have hshift := tensor0SFamilyContinuousOnSet.smul (f := fun r (_ : M) => -c r) hC hmetric
  have hsum := (hRic.add hH).add hshift
  have hsum' : tensor0SFamilyContinuousOnSet 2 J (fun r x =>
      metricRicciAt (g r) x +
        hessianSec (metricCov (g r)) (metricCov_smooth (g r)) (f r) (f r).contMDiff x -
          c r • metricTensor0S (g r) x) := by
    apply hsum.congr
    intro r _ x
    have he : metricTensorField (g r) x = metricTensor0S (g r) x := by
      ext v
      rw [metricTensorField_apply, metricTensor0S_apply]
    rw [he, neg_smul, sub_eq_add_neg]
  have hn := continuous_normSq0S_family g _ hmetric hsum'
  have hn' : ContinuousOn (fun p : ℝ × M => normSq0S (g p.1) p.2 2
      (metricRicciAt (g p.1) p.2 +
        hessianSec (metricCov (g p.1)) (metricCov_smooth (g p.1))
          (f p.1) (f p.1).contMDiff p.2 - c p.1 • metricTensor0S (g p.1) p.2))
      (J ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let pull : {p : ℝ × M // p ∈ J ×ˢ univ} → {r : ℝ // r ∈ J} × M :=
      fun p => (⟨p.1.1, p.2.1⟩, p.1.2)
    have hpull : Continuous pull :=
      ((continuous_fst.comp continuous_subtype_val).subtype_mk
        (fun p => p.2.1)).prodMk (continuous_snd.comp continuous_subtype_val)
    have hz := hn.comp hpull
    exact hz
  exact continuousOn_integral_riemannianVolumeMeasure_of_compact_support g
    (fun α i j => (chartGramMatrix_joint_contMDiffOn g J hg α i j).continuousOn)
    _ (hu.mul hn') isCompact_univ (fun _ _ _ h => (h (mem_univ _)).elim)
end DifferentialGeometry.PDE.RicciFlow.Entropy
