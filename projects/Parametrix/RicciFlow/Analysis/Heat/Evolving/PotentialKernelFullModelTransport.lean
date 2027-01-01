/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelContract
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelModelTransport

/-! # Exact transport of all full potential-kernel fields -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry
open RicciFlow.Geometry.Manifold
namespace RicciFlow.Analysis.Heat.Evolving
variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [IsManifold J ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every field of the full original kernel contract transfers to the actual
identity pullback metric, on the same slab and for the same density. -/
theorem IsEvolvingPotentialKernel.identity_model_pullback
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingPotentialKernel g Q a b K) (hab : a < b)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (Φ : M ≃ₘ⟮J, I⟯ M) (hΦ : ∀ x, Φ x = x) :
    IsEvolvingPotentialKernel (fun r => Diffeomorph.pullbackMetricCross (g r) Φ) Q a b K := by
  let Ψ := timeModelDiffeomorph Φ
  have hΨ (q : ℝ × M) : Ψ q = q := identity_diffeomorph_time_product Φ hΦ q
  have hear (s t : ℝ) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x : M) :
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => K x t y s) := by
    have hm : ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞ (fun y : M => (s, y)) :=
      contMDiff_const.prodMk contMDiff_id
    exact contMDiffOn_univ.mp ((hK.smooth.contMDiffOn_fixed_pole htb x).comp hm.contMDiffOn
      (fun _ _ => ⟨⟨has, hst⟩, mem_univ _⟩))
  refine ⟨hK.toIsClassicalPotentialKernelCore.identity_model_pullback Φ hΦ,
    hK.smooth.identity_model_transport Φ hΦ, hK.positive, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t has hst htb x y
    rw [sliceLaplacian_identity_model_pullback Φ hΦ g s
      ((hear s t has hst htb x).of_le (by simp)).contMDiffAt,
      volumeRateWithin_identity_model_pullback Φ hΦ hg hab ⟨has, hst.le.trans htb⟩ y]
    exact hK.adjoint s t has hst htb x y
  · intro s hs φ hφ
    rw [kernelEvolution_identity_model_pullback Φ hΦ g K s φ]
    exact (contMDiffOn_iff_of_identity_diffeomorph Ψ hΨ le_rfl).mpr
      (hK.smoothPositiveTimeData s hs φ hφ)
  · intro s hs φ hφ
    rw [kernelEvolution_identity_model_pullback Φ hΦ g K s φ]
    exact (contMDiffOn_iff_of_identity_diffeomorph Ψ hΨ le_rfl).mpr
      (hK.smoothInitial s hs φ ((contMDiff_iff_of_identity_diffeomorph Φ hΦ le_rfl).mp hφ))
  · intro t ht x φ hφ
    simpa only [sliceVolume_identity_model_pullback Φ hΦ g] using hK.weakEarlier t ht x φ hφ
  · intro s hs y φ hφ
    simpa only [sliceVolume_identity_model_pullback Φ hΦ g] using hK.weakLater s hs y φ hφ

end RicciFlow.Analysis.Heat.Evolving
