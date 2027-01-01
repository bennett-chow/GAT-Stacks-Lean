/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.HeatTensors.KernelPotentialRegularity
import RicciFlow.HeatTensors.WassersteinForm

/-! # Smooth source coefficients of the transport energy tensor

This establishes regularity of the existing potential-energy form. Its
identification with quadratic Wasserstein metric speed is a separate assertion.
-/

noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.HeatTensors

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
  (hg : MetricFamilyLocallySmoothOn g a b)
  (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
    -2 * ricciTensor (g q) y V V ≤ deriv (fun r => (g r).inner y V V) q)

/-- The original energy tensor is exactly the actual Sobolev Dirichlet pairing
of the embedded smooth potentials. -/
theorem kernelWassersteinForm_eq_dirichletH1 (x : M) (v w : TangentSpace I x) :
    kernelWassersteinForm hK has hst htb hg hSR x v w =
      weightedDirichletForm (g s) (kernelDensity hK has hst htb x)
        (kernelPotentialH1 hK has hst htb hg hSR x v)
        (kernelPotentialH1 hK has hst htb hg hSR x w) := by
  rw [kernelWassersteinForm_apply, kernelPotentialH1, kernelPotentialH1,
    kernelDensity_eq_expNeg, weightedDirichletForm_expNeg_smooth,
    weightedVolume_kernelLogWeight]

/-- At fixed positive time gap the actual transport energy tensor has smooth
coefficients in every preferred source coordinate chart. -/
theorem kernelWassersteinForm_contDiffOn_chart (p : M) (v w : E) :
    ContDiffOn ℝ ∞ (fun z => kernelWassersteinForm hK has hst htb hg hSR
      ((extChartAt I p).symm z)
      (TensorLieDeriv.tangentConstInChart p v ((extChartAt I p).symm z))
      (TensorLieDeriv.tangentConstInChart p w ((extChartAt I p).symm z)))
      (extChartAt I p).target := by
  have hρ : ContMDiffOn (𝓘(ℝ, E).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : E × M => kernelDensity hK has hst htb ((extChartAt I p).symm z.1) z.2)
      ((extChartAt I p).target ×ˢ univ) :=
    (hK.smooth.contMDiff_spatial has hst htb).comp_contMDiffOn
      (((contMDiffOn_extChartAt_symm p).comp contMDiffOn_fst
        (fun _ hz => hz.1)).prodMk contMDiffOn_snd)
  have hc := ContinuousMap.contDiffOn_of_joint_contMDiff (isOpen_extChartAt_target p)
    (fun z => (kernelDensity hK has hst htb ((extChartAt I p).symm z) : C(M, ℝ))) hρ
  have hd := (continuousWeightDirichletForm (g s)).contDiff.comp_contDiffOn hc
  have hv := kernelPotentialH1_contDiffOn_chart hK has hst htb hg hSR p v
  have hw := kernelPotentialH1_contDiffOn_chart hK has hst htb hg hSR p w
  apply ((hd.clm_apply hv).clm_apply hw).congr
  intro z _
  simp only [Function.comp_apply, continuousWeightDirichletForm_smooth]
  exact kernelWassersteinForm_eq_dirichletH1 hK has hst htb hg hSR _ _ _

end RicciFlow.HeatTensors
