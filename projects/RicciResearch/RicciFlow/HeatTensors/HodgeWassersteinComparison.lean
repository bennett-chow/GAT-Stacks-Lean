/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeWeightedPairing
import RicciFlow.Analysis.Heat.Evolving.HodgePropagatorEstimates
import RicciFlow.HeatTensors.WassersteinForm
import RicciFlow.Geometry.Metric.Family.ClosedSlabLocalExtension

/-! Comparison of the actual weighted Poisson tensor with the actual
Hodge heat energy form. Testing on the constructed Poisson potential proves
the comparison directly, before the smooth bundle-kernel representation. -/

noncomputable section
open Set Bundle MeasureTheory DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.HeatTensors

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable (g : ℝ → SmoothRiemannianMetric I M) {s t : ℝ} (hst : s < t)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc s t))
  (hflow : ∀ r ∈ Icc s t, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc s t) r)
  {K : KernelFunction M} (hK : IsEvolvingHeatKernel g s t K)
  (hlocal : MetricFamilyLocallySmoothOn g s t)
  (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
    -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)

/-- The weighted Poisson tensor is bounded by the energy form of the actual
Hodge heat propagator. Both forms use the same scalar kernel and time slices. -/
theorem kernelWassersteinForm_le_hodgeHeatEnergyForm (x : M) (v : TangentSpace I x) :
    kernelWassersteinForm hK le_rfl hst le_rfl hlocal hSR x v v ≤
      hodgeHeatEnergyForm g hst hg hflow hK x v v := by
  let φ := kernelPotential hK le_rfl hst le_rfl hlocal hSR x v
  let W := kernelWassersteinForm hK le_rfl hst le_rfl hlocal hSR x v v
  let A := hodgeHeatEnergyForm g hst hg hflow hK x v v
  have heval : oneFormHeatMap g hst hg hflow (duSec φ φ.contMDiff) x (fun _ => v) = W := by
    rw [oneFormHeatMap_differential g hst hg hflow hK,
      differential1FormFun_apply_eq_mvfderiv]
    change mfderiv I 𝓘(ℝ, ℝ) (kernelEvolution g K s φ t) x v = W
    rw [← kernelPotential_weak hK le_rfl hst le_rfl hlocal hSR x v φ]
    exact (kernelWassersteinForm_apply hK le_rfl hst le_rfl hlocal hSR x v v).symm
  have henergy : (∫ y, normSq0S (g s) y 1 (duSec φ φ.contMDiff y)
      ∂conjugateKernelMeasure g K t x s) = W := by
    dsimp only [W]
    rw [kernelWassersteinForm_apply]
    apply integral_congr_ae
    filter_upwards [] with y
    rw [duSec_apply, normSq0S_eq_inner, inner0S_differential1FormFun_pair_eq_grad_inner]
    rfl
  have h := oneFormHeatMap_directional_sq_le g hst hg hflow hK x v (duSec φ φ.contMDiff)
  rw [heval, henergy] at h
  have hW : 0 ≤ W := kernelWassersteinForm_nonneg hK le_rfl hst le_rfl hlocal hSR x v
  have hA : 0 ≤ A := (hodgeHeatEnergyForm_bounds g hst hg hflow hK x v).1
  change W ≤ A
  by_cases hz : W = 0
  · rw [hz]
    exact hA
  · have hp : 0 < W := lt_of_le_of_ne hW (Ne.symm hz)
    change W ^ 2 ≤ A * W at h
    nlinarith


/-- For a smooth Ricci flow, the local endpoint regularity and super-Ricci
hypotheses in the Poisson construction follow from the given metric family
and its equation. Thus the actual Wasserstein tensor is bounded by the
actual Hodge energy tensor without additional analytic assumptions. -/
theorem kernelWassersteinForm_le_hodgeHeatEnergyForm_of_ricciFlow
    (x : M) (v : TangentSpace I x) :
    let localSmooth : MetricFamilyLocallySmoothOn g s t :=
      RicciFlow.Geometry.Metric.Family.locallySmoothOn_of_jointContMDiffOn_closed g hst
        (hg.comp (contMDiffOn_snd.prodMk contMDiffOn_fst) (fun _ hp => ⟨hp.2, hp.1⟩))
    let superRicci : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
        -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r :=
      fun r hr y V => ((hflow r ⟨hr.1.le, hr.2.le⟩ y V V).hasDerivAt
        (Icc_mem_nhds hr.1 hr.2)).deriv.ge
    kernelWassersteinForm hK le_rfl hst le_rfl localSmooth superRicci x v v ≤
      hodgeHeatEnergyForm g hst hg hflow hK x v v := by
  exact kernelWassersteinForm_le_hodgeHeatEnergyForm g hst hg hflow hK _ _ x v

end RicciFlow.HeatTensors
