/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialKernel
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelJointSmooth
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelCoreAdjoint

/-!
# General-potential kernel regularity in the original normed model

Every supplied classical potential core has genuine joint smooth extensions
through both outer faces and the exact endpoint-safe potential adjoint PDE.
The actual density and scalar potential are unchanged by model transport.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open scoped ContDiff Manifold Topology
open RicciFlow.Geometry.Metric RicciFlow.Geometry.Manifold RicciFlow.Analysis.Parabolic
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

/-- Every classical potential core has exact joint closed-face smoothness and
its actual adjoint equation, in the original arbitrary normed model. -/
theorem IsClassicalPotentialKernelCore.regularity
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ}
    {a b : ℝ} {K : KernelFunction M} (hK : IsClassicalPotentialKernelCore g Q a b K)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hQ : PotentialLocallySmoothOn (I := I) Q a b) :
    KernelSmoothOn (I := I) K a b ∧
      ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x y,
        HasDerivWithinAt (fun r => K x t y r)
          (-sliceLaplacian g s (fun v => K x t v s) y -
            volumeRateWithin g a b s y * K x t y s + Q s y * K x t y s) (Icc a t) s := by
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
    have hQG : PotentialLocallySmoothOn (I := J) Q a b :=
      (potentialLocallySmoothOn_identity_model_iff Φ (fun _ => rfl) Q a b).mp hQ
    have hKG : IsClassicalPotentialKernelCore G Q a b K :=
      hK.identity_model_pullback Φ.symm (fun _ => rfl)
    have heq : (fun r => Diffeomorph.pullbackMetricCross (G r) Φ) = g := by
      funext r
      exact modelChangeMetric_pullback e (g r)
    refine ⟨(hKG.kernelSmoothOn_innerProduct hG hQG).identity_model_transport
      Φ (fun _ => rfl), ?_⟩
    intro s t has hst htb x y
    have hd := hKG.adjoint_innerProduct hG hQG s t has hst htb x y
    have hs := hKG.earlier_spatial_smooth_innerProduct hG hQG s t has hst htb x
    have hΔ := sliceLaplacian_identity_model_pullback Φ (fun _ => rfl) G s (x := y)
      (hs.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contMDiffAt
    have hrate := volumeRateWithin_identity_model_pullback Φ (fun _ => rfl) hG hab
      ⟨has, hst.le.trans htb⟩ y
    rw [heq] at hΔ hrate
    rw [← hΔ, ← hrate] at hd
    exact hd
  · refine ⟨?_, ?_⟩
    · intro p hp
      exact (hab (hp.1.trans_lt (hp.2.1.trans_le hp.2.2))).elim
    · intro s t has hst htb
      exact (hab (has.trans_lt (hst.trans_le htb))).elim

/-- The genuine smooth-extension field for any actual potential core. -/
theorem IsClassicalPotentialKernelCore.kernelSmoothOn
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ}
    {a b : ℝ} {K : KernelFunction M} (hK : IsClassicalPotentialKernelCore g Q a b K)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hQ : PotentialLocallySmoothOn (I := I) Q a b) : KernelSmoothOn (I := I) K a b :=
  (hK.regularity hg hQ).1

/-- The exact potential adjoint equation includes the oldest time face and
uses the original within-slab volume rate, without off-slab assumptions. -/
theorem IsClassicalPotentialKernelCore.adjoint
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ}
    {a b : ℝ} {K : KernelFunction M} (hK : IsClassicalPotentialKernelCore g Q a b K)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hQ : PotentialLocallySmoothOn (I := I) Q a b)
    (s t : ℝ) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x y : M) :
    HasDerivWithinAt (fun r => K x t y r)
      (-sliceLaplacian g s (fun v => K x t v s) y -
        volumeRateWithin g a b s y * K x t y s + Q s y * K x t y s) (Icc a t) s :=
  (hK.regularity hg hQ).2 s t has hst htb x y

end RicciFlow.Analysis.Heat.Evolving
