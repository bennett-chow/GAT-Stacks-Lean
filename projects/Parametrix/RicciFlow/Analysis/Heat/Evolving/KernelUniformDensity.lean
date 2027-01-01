/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.Kernel
import RicciFlow.Analysis.Heat.Evolving.KernelUniformDensityInnerProduct
import RicciFlow.Analysis.Heat.Evolving.UniformDensityModelTransport

/-!
# Full compact-parameter density control in the original normed model

The exact original general normed-model contracts are conclusions. One full
kernel carries all seven analytic fields, and uniqueness uses precisely the
original positive-time-gap domain. The actual original metric, evolving
measure and canonical exponential remain unchanged.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open RicciFlow.Geometry.Metric
open scoped ContDiff Manifold
namespace RicciFlow.Analysis.Heat.Evolving
open Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- Every full kernel has the global density envelope and Gaussian limits
uniform over compact terminal parameters in the original normed model, without
adding an inner-product, connectedness or nonemptiness hypothesis. -/
theorem IsEvolvingHeatKernel.uniformClosedDensityControl
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K)
    (hg : MetricFamilyLocallySmoothOn g a b) : UniformClosedDensityControl g K a b := by
  by_cases hab : a < b
  · let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
    have hdim : Module.finrank ℝ E = Module.finrank ℝ F := by simp [F]
    let e : E ≃L[ℝ] F := (LinearEquiv.ofFinrankEq E F hdim).toContinuousLinearEquiv
    let J := I.transContinuousLinearEquiv e
    let : J.Boundaryless := boundaryless_modelChange e
    let : NeZero (Module.finrank ℝ F) := ⟨by rw [← hdim]; exact NeZero.ne _⟩
    let G : ℝ → SmoothRiemannianMetric J M := fun t => modelChangeMetric e (g t)
    let Φ : M ≃ₘ⟮I, J⟯ M := e.toTransContinuousLinearEquiv I M
    have hG : MetricFamilyLocallySmoothOn G a b := modelChangeMetric_locallySmooth e hab hg
    have hKG : IsEvolvingHeatKernel G a b K :=
      hK.identity_model_pullback hab hg Φ.symm (fun _ => rfl)
    have hA := hKG.uniformClosedDensityControl_innerProduct hG
    have hback := hA.identity_model_pullback Φ (fun _ => rfl) hdim.symm
    have heq : (fun r => Diffeomorph.pullbackMetricCross (G r) Φ) = g := by
      funext r
      exact modelChangeMetric_pullback e (g r)
    rwa [heq] at hback
  · refine ⟨⟨0, le_rfl, 1, zero_lt_one, ?_⟩, ?_⟩
    · intro T hT
      exact (hab (hT.1.trans_le hT.2)).elim
    · intro S _ hSab R _ ε _
      exact Filter.Eventually.of_forall (fun _ T hT =>
        (hab ((hSab hT).1.trans_le (hSab hT).2)).elim)

end RicciFlow.Analysis.Heat.Evolving
