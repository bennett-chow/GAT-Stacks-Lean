/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Chart.TransverseLevel
import RicciFlow.Analysis.Calculus.MapConvergence.UniqueImplicitBranch
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Gradient

/-! # Regular spherical sections and their uniquely selected angular graphs -/
noncomputable section
open Set Filter Function Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "S" => Metric.sphere (0 : Euc 4) 1
local notation "P" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T2Space M]

/-- A marked transverse collar contains an embedded spherical level section of
the actual potential, with nonzero gradient at every point of the section.
Its graph is the unique root on every angular line of the collar. -/
theorem exists_regular_spherical_section (g : SmoothRiemannianMetric I₄ M)
    (Φ : PartialDiffeomorph P I₄ (S × ℝ) M ∞) (f : C^∞⟮I₄, M; ℝ⟯) {l r c : ℝ} (hlr : l < r)
    (hband : ∀ θ : S, ∀ s ∈ Icc l r, (θ, s) ∈ Φ.source)
    (haxis : ∀ θ : S, ∀ s ∈ Ioo l r, 0 < deriv (fun t => f (Φ (θ, t))) s)
    (hends : ∀ θ : S, f (Φ (θ, l)) < c ∧ c < f (Φ (θ, r))) :
    ∃ h : S → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ h ∧ (∀ θ, h θ ∈ Ioo l r) ∧
      let i (θ : S) := Φ (θ, h θ)
      IsSmoothEmbedding (𝓡 3) I₄ ∞ i ∧ (∀ θ, f (i θ) = c) ∧
        (∀ θ, gradFun g f (i θ) ≠ 0) ∧
        ∀ θ, ∀ s ∈ Ioo l r, f (Φ (θ, s)) = c ↔ s = h θ := by
  obtain ⟨h, hs, hmem, hi, hc, _⟩ := exists_sphericalSection_of_transverse_neck Φ f hlr
    hband haxis hends
  refine ⟨h, hs, hmem, hi, hc, ?_, ?_⟩
  · intro θ hzero
    let γ (t : ℝ) := Φ (θ, t)
    have him := hband θ (h θ) (Ioo_subset_Icc_self (hmem θ))
    have hdγ : MDifferentiableAt 𝓘(ℝ) I₄ γ (h θ) :=
      (Φ.mdifferentiableAt (by simp) him).comp _
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    have hd : mfderiv I₄ 𝓘(ℝ) f (γ (h θ)) = 0 := by
      ext v
      rw [← gradFun_metricDual g f]
      change g.inner _ (gradFun g f (Φ (θ, h θ))) v = 0
      rw [hzero]
      simp
    apply (haxis θ (h θ) (hmem θ)).ne'
    have hval : mfderiv 𝓘(ℝ) 𝓘(ℝ) (f ∘ γ) (h θ) 1 = 0 := by
      rw [mfderiv_comp _ (f.contMDiff.mdifferentiableAt (by simp)) hdγ, hd]
      rfl
    rw [mfderiv_eq_fderiv] at hval
    exact hval
  · intro θ s hst
    have hcont : ContinuousOn (fun t => f (Φ (θ, t))) (Icc l r) :=
      (f.contMDiff.continuous.comp_continuousOn Φ.contMDiffOn.continuousOn).comp
        (continuous_const.prodMk continuous_id).continuousOn (hband θ)
    have hm := strictMonoOn_of_deriv_pos (convex_Icc l r) hcont
      (fun t ht => haxis θ t (by simpa only [interior_Icc] using ht))
    exact ⟨fun hv => hm.injOn (Ioo_subset_Icc_self hst) (Ioo_subset_Icc_self (hmem θ))
      (hv.trans (hc θ).symm), fun he => he ▸ hc θ⟩

end BryantBlueprint
