/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelModelTransport
import RicciFlow.Analysis.Heat.Evolving.KernelConstruction

/-!
# The original closed evolving heat-kernel existence and uniqueness theorem

An actual linear change of model permits the Euclidean construction. The
identity diffeomorphism transports all original fields back to the original
metric, normed model, time slab, evolving measure and uniqueness domain.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open scoped ContDiff Manifold
open RicciFlow.Geometry.Metric
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]

/-- The full original closed evolving-kernel theorem, with an arbitrary
finite-dimensional normed model and only the original local metric hypothesis.
Uniqueness is on the exact original positive-gap domain. -/
theorem exists_unique_evolving_heat_kernel
    (a b : ℝ) (hab : a < b) (g : ℝ → SmoothRiemannianMetric I M)
    (hg : MetricFamilyLocallySmoothOn g a b) : CompactEvolvingHeatKernelConclusion g a b := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hdim : Module.finrank ℝ E = Module.finrank ℝ F := by simp [F]
  let e : E ≃L[ℝ] F := (LinearEquiv.ofFinrankEq E F hdim).toContinuousLinearEquiv
  let J := I.transContinuousLinearEquiv e
  let : J.Boundaryless := boundaryless_modelChange e
  let : NeZero (Module.finrank ℝ F) := ⟨by rw [← hdim]; exact NeZero.ne _⟩
  let G : ℝ → SmoothRiemannianMetric J M := fun t => modelChangeMetric e (g t)
  have hG : MetricFamilyLocallySmoothOn G a b := modelChangeMetric_locallySmooth e hab hg
  obtain ⟨K, hK, _⟩ := compactEvolvingHeatKernelConclusion_of_innerProduct G hab hG
  let Φ : M ≃ₘ⟮I, J⟯ M := e.toTransContinuousLinearEquiv I M
  have hback := hK.identity_model_pullback hab hG Φ (fun _ => rfl)
  have heq : (fun r => Diffeomorph.pullbackMetricCross (G r) Φ) = g := by
    funext r
    exact modelChangeMetric_pullback e (g r)
  rw [heq] at hback
  exact ⟨K, hback, fun _ hL => hback.unique hL⟩

end RicciFlow.Analysis.Heat.Evolving
