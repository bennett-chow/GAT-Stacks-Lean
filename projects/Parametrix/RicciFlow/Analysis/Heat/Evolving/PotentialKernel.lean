/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelModelTransport
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelCoreExistence

/-!
# Classical general-potential kernel existence in the original normed model

The same actual scalar potential passes through an identity model change.
The metric, moving measure, exact potential solution class and uniqueness
domain return to the original manifold without an auxiliary inner-product norm.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open scoped ContDiff Manifold
open RicciFlow.Geometry.Metric RicciFlow.Analysis.Parabolic
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

/-- Locally smooth actual metric and potential coefficients on a closed slab
construct a unique classical potential kernel in any finite-dimensional normed
model. The domain, measures and continuous-data class are the original ones.
Connectedness and nonemptiness are not needed for this nonnegative core. -/
theorem exists_unique_classical_potential_kernel
    (a b : ℝ) (hab : a < b) (g : ℝ → SmoothRiemannianMetric I M)
    (hg : MetricFamilyLocallySmoothOn g a b) (Q : ℝ → M → ℝ)
    (hQ : PotentialLocallySmoothOn (I := I) Q a b) :
    ∃ K : KernelFunction M, IsClassicalPotentialKernelCore g Q a b K ∧
      ∀ K' : KernelFunction M, IsClassicalPotentialKernelCore g Q a b K' →
        EqOn (kernelUncurry K') (kernelUncurry K) (kernelDomain M a b) := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hdim : Module.finrank ℝ E = Module.finrank ℝ F := by simp [F]
  let e : E ≃L[ℝ] F := (LinearEquiv.ofFinrankEq E F hdim).toContinuousLinearEquiv
  let J := I.transContinuousLinearEquiv e
  let : J.Boundaryless := boundaryless_modelChange e
  let : NeZero (Module.finrank ℝ F) := ⟨by rw [← hdim]; exact NeZero.ne _⟩
  let G : ℝ → SmoothRiemannianMetric J M := fun t => modelChangeMetric e (g t)
  have hG : MetricFamilyLocallySmoothOn G a b := modelChangeMetric_locallySmooth e hab hg
  let Φ : M ≃ₘ⟮I, J⟯ M := e.toTransContinuousLinearEquiv I M
  have hQJ : PotentialLocallySmoothOn (I := J) Q a b :=
    (potentialLocallySmoothOn_identity_model_iff Φ (fun _ => rfl) Q a b).mp hQ
  obtain ⟨K, hK, _⟩ := exists_classicalPotentialKernelCore_innerProduct G hab.le hG Q hQJ
  have hback := hK.identity_model_pullback Φ (fun _ => rfl)
  have heq : (fun r => Diffeomorph.pullbackMetricCross (G r) Φ) = g := by
    funext r
    exact modelChangeMetric_pullback e (g r)
  rw [heq] at hback
  exact ⟨K, hback, fun _ hL => hback.unique hL⟩

end RicciFlow.Analysis.Heat.Evolving
