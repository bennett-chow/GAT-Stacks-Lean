/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelFullModelTransport
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelCompletion
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelCoreExistence

/-!
# Full general-potential kernel existence in the original normed model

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

variable [ConnectedSpace M]

/-- Every actual potential core on a connected closed manifold is a full
potential kernel in its original finite-dimensional normed model. -/
theorem IsClassicalPotentialKernelCore.isEvolvingPotentialKernel
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ}
    {a b : ℝ} {K : KernelFunction M} (hK : IsClassicalPotentialKernelCore g Q a b K)
    (hab : a < b) (hg : MetricFamilyLocallySmoothOn g a b)
    (hQ : PotentialLocallySmoothOn (I := I) Q a b) : IsEvolvingPotentialKernel g Q a b K := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hdim : Module.finrank ℝ E = Module.finrank ℝ F := by simp [F]
  let e : E ≃L[ℝ] F := (LinearEquiv.ofFinrankEq E F hdim).toContinuousLinearEquiv
  let J := I.transContinuousLinearEquiv e
  let : J.Boundaryless := boundaryless_modelChange e
  let : NeZero (Module.finrank ℝ F) := ⟨by rw [← hdim]; exact NeZero.ne _⟩
  let G : ℝ → SmoothRiemannianMetric J M := fun t => modelChangeMetric e (g t)
  let Φ : M ≃ₘ⟮I, J⟯ M := e.toTransContinuousLinearEquiv I M
  have hG : MetricFamilyLocallySmoothOn G a b := modelChangeMetric_locallySmooth e hab hg
  have hQG : PotentialLocallySmoothOn (I := J) Q a b :=
    (potentialLocallySmoothOn_identity_model_iff Φ (fun _ => rfl) Q a b).mp hQ
  have hKG : IsClassicalPotentialKernelCore G Q a b K :=
    hK.identity_model_pullback Φ.symm (fun _ => rfl)
  have hfull := hKG.isEvolvingPotentialKernel_innerProduct hG hQG
  have hback := hfull.identity_model_pullback hab hG Φ (fun _ => rfl)
  have heq : (fun r => Diffeomorph.pullbackMetricCross (G r) Φ) = g := by
    funext r
    exact modelChangeMetric_pullback e (g r)
  rwa [heq] at hback

/-- Actual local metric and scalar-potential coefficients construct one full
positive evolving potential kernel, unique on the original positive-gap domain.
The model is an arbitrary positive finite-dimensional normed space. -/
theorem exists_unique_evolving_potential_kernel
    (a b : ℝ) (hab : a < b) (g : ℝ → SmoothRiemannianMetric I M)
    (hg : MetricFamilyLocallySmoothOn g a b) (Q : ℝ → M → ℝ)
    (hQ : PotentialLocallySmoothOn (I := I) Q a b) :
    ∃ K : KernelFunction M, IsEvolvingPotentialKernel g Q a b K ∧
      ∀ L : KernelFunction M, IsEvolvingPotentialKernel g Q a b L →
        EqOn (kernelUncurry L) (kernelUncurry K) (kernelDomain M a b) := by
  obtain ⟨K, hK, _⟩ := exists_unique_classical_potential_kernel a b hab g hg Q hQ
  have hfull := hK.isEvolvingPotentialKernel hab hg hQ
  exact ⟨K, hfull, fun _ hL => hfull.unique hL⟩

end RicciFlow.Analysis.Heat.Evolving
