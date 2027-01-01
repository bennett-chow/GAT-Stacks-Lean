/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityConsumerLemmas
import RicciFlow.Analysis.Heat.Evolving.KernelSmoothConsumer
import RicciFlow.Analysis.Entropy.SlicePerelmanScaling

/-!
# Exact original Ricci Perelman-v rescaling endpoint

The metric identity in the original contract identifies the actual rescaled
metric slice. The same explicitly rescaled kernel supplies the scalar density.
The original kernel gives positive smooth earlier slices, so actual metric
Laplacian, gradient and scalar-curvature scaling prove the exact v identity.
No second kernel or rescaled flow solution is selected.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Entropy DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

omit [T2Space M] [CompactSpace M] in
private theorem terminalV_slice {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (K : KernelFunction M) (p : M) (T τ : ℝ) :
    terminalV S K p T τ =
      slicePerelmanV (S.base.metric (T - τ)) (terminalDensity K p T τ) τ :=
  (slicePerelmanV_eq_perelmanV (reverseFamily (flowG S) T)
    (terminalDensity K p T) τ rfl).symm

/-- The unchanged original Ricci-v rescaling headline is proved in the
general normed model. Its supplied metric identity and kernel contract are
exactly the original inputs; no additional analytic output is assumed. -/
theorem ricci_v_rescaling {D Dhat : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Shat : SolutionOn (I := I) (M := M) Dhat)
    (K : KernelFunction M) (a b scale : ℝ) (hscale : 0 < scale) (t₀ : ℝ) :
    ricciVRescalingStatement S Shat K a b scale hscale t₀ := by
  intro hK he T hT p τ hτ y
  have has : a ≤ T - τ := by linarith [hτ.2]
  have hst : T - τ < T := by linarith [hτ.1]
  have hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (terminalDensity K p T τ) := by
    have hm : ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞ (fun z : M => (T - τ, z)) :=
      contMDiff_const.prodMk contMDiff_id
    exact contMDiffOn_univ.mp ((hK.smooth.contMDiffOn_fixed_pole hT.2 p).comp hm.contMDiffOn
      (fun _ _ => ⟨⟨has, hst⟩, mem_univ _⟩))
  have hp : ∀ z, 0 < terminalDensity K p T τ z :=
    hK.positive (T - τ) T has hst hT.2 p
  have hg : Shat.base.metric (scale * (T - t₀) - scale * τ) =
      scaleMetric scale hscale (S.base.metric (T - τ)) := by
    rw [he]
    dsimp only [rescaledMetricFamily]
    congr 2
    field_simp
    ring
  have hd : terminalDensity (rescaledKernel (Module.finrank ℝ E) K scale t₀)
      p (scale * (T - t₀)) (scale * τ) =
      fun z => scale ^ (-(Module.finrank ℝ E : ℝ) / 2) * terminalDensity K p T τ z :=
    funext fun z => terminalDensity_rescaledKernel _ K hscale t₀ T τ p z
  rw [terminalV_slice, terminalV_slice, hg, hd]
  exact slicePerelmanV_scaled_density (S.base.metric (T - τ)) hu hp hscale hτ.1 y

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
