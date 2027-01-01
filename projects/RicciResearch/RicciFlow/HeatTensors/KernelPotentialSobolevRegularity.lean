/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Elliptic.WeightedSpectralParameter
import RicciFlow.HeatTensors.KernelSpectralInverse
import RicciFlow.HeatTensors.KernelDensityVariation

/-! Smooth source dependence of the actual heat-weighted inverse and transport
potential at every integer Sobolev order. Both times and the metric are fixed. -/

noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Score
open scoped Manifold ContDiff

namespace RicciFlow.HeatTensors

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
  (hg : MetricFamilyLocallySmoothOn g a b)
  (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
    -2 * ricciTensor (g q) y V V ≤ deriv (fun r => (g r).inner y V V) q)

include hg hSR in
/-- The actual normalized heat-weighted inverse varies smoothly in source
coordinates in the operator norm from `H^k` to `H^(k+2)`. -/
theorem kernelPoissonHs_inverse_contDiffOn_chart (p : M) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun z => ContinuousLinearMap.inverse
      (weightedPoissonHsOperator (g s)
        (kernelLogWeight hK has hst htb ((extChartAt I p).symm z)) k))
      (extChartAt I p).target := by
  let : Nonempty M := ⟨p⟩
  apply contDiffOn_weightedPoissonHsOperator_inverse (g s) (isOpen_extChartAt_target p)
    (fun z => kernelLogWeight hK has hst htb ((extChartAt I p).symm z))
  · have hk := (hK.smooth.contMDiff_spatial has hst htb).comp_contMDiffOn
      (((contMDiffOn_extChartAt_symm p).comp contMDiffOn_fst
        (fun z (hz : z ∈ (extChartAt I p).target ×ˢ (univ : Set M)) => hz.1)).prodMk
          contMDiffOn_snd)
    intro z hz
    exact ((Real.contDiffAt_log.mpr
      (hK.positive s t has hst htb ((extChartAt I p).symm z.1) z.2).ne').comp_contMDiffWithinAt
        (f := fun z : E × M => K ((extChartAt I p).symm z.1) t z.2 s) (x := z)
        (hk z hz)).neg
  · intro z _
    rw [← kernelDensity_eq_expNeg]
    exact kernelDensity_mass hK has hst htb ((extChartAt I p).symm z)
  · intro z _
    rw [← kernelDensity_eq_expNeg]
    exact ⟨2 * (t - s), by positivity,
      kernelDensity_poincare_H1 hK has hst htb hg hSR ((extChartAt I p).symm z)⟩

omit [NeZero (Module.finrank ℝ E)] in
include hK has hst htb in
/-- The source score in a fixed coordinate direction is jointly smooth in
the source coordinates and the earlier target. -/
theorem kernelScore_contMDiffOn_chart (p : M) (v : E) :
    ContMDiffOn (𝓘(ℝ, E).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : E × M => kernelScore (I := I) K t s ((extChartAt I p).symm z.1)
        (TensorLieDeriv.tangentConstInChart p v ((extChartAt I p).symm z.1)) z.2)
      ((extChartAt I p).target ×ˢ univ) := by
  have hk := (hK.smooth.contMDiff_spatial has hst htb).comp_contMDiffOn
    (((contMDiffOn_extChartAt_symm p).comp contMDiffOn_fst
      (fun z (hz : z ∈ (extChartAt I p).target ×ˢ (univ : Set M)) => hz.1)).prodMk
        contMDiffOn_snd)
  have hd := contMDiffOn_kernelDensityVariation_chart hK has hst htb p v
  apply (hd.div₀ hk (fun z _ =>
    (hK.positive s t has hst htb ((extChartAt I p).symm z.1) z.2).ne')).congr
  intro z _
  change kernelScore K t s _ _ z.2 =
    (K ((extChartAt I p).symm z.1) t z.2 s * kernelScore K t s _ _ z.2) /
      K ((extChartAt I p).symm z.1) t z.2 s
  exact (mul_div_cancel_left₀ _
    (hK.positive s t has hst htb ((extChartAt I p).symm z.1) z.2).ne').symm

/-- The existing normalized potential, embedded as the actual smooth
function, varies smoothly with its source in every integer Sobolev norm. -/
theorem kernelPotentialHs_contDiffOn_chart [ConnectedSpace M] (p : M) (v : E) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun z => smoothScalarToHs (g s) (k : ℝ)
      (kernelPotential hK has hst htb hg hSR ((extChartAt I p).symm z)
        (TensorLieDeriv.tangentConstInChart p v ((extChartAt I p).symm z))))
      (extChartAt I p).target := by
  have hi := kernelPoissonHs_inverse_contDiffOn_chart hK has hst htb hg hSR p k
  have hq := contDiffOn_smoothScalarToHs (g s) (isOpen_extChartAt_target p)
    (fun z => (kernelScoreMeanZero hK has hst htb ((extChartAt I p).symm z)
      (TensorLieDeriv.tangentConstInChart p v ((extChartAt I p).symm z))).val)
    (kernelScore_contMDiffOn_chart hK has hst htb p v) k
  let J : TensorHs (g s) 0 0 ((k + 2 : ℕ) : ℝ) →L[ℝ] TensorHs (g s) 0 0 (k : ℝ) :=
    tensorHsInclusion (by exact_mod_cast Nat.le_add_right k 2)
  apply (J.contDiff.comp_contDiffOn (hi.clm_apply hq)).congr
  intro z _
  let x := (extChartAt I p).symm z
  let w : TangentSpace I x := TensorLieDeriv.tangentConstInChart p v x
  let e := kernelPoissonHsEquiv hK has hst htb hg hSR x k
  have he : e.toContinuousLinearMap =
      weightedPoissonHsOperator (g s) (kernelLogWeight hK has hst htb x) k := rfl
  change smoothScalarToHs (g s) (k : ℝ) (kernelPotential hK has hst htb hg hSR x w) =
    J ((weightedPoissonHsOperator (g s) (kernelLogWeight hK has hst htb x) k).inverse
      (smoothScalarToHs (g s) (k : ℝ) (kernelScoreMeanZero hK has hst htb x w).val))
  rw [← he, ContinuousLinearMap.inverse_equiv]
  change smoothScalarToHs (g s) (k : ℝ) (kernelPotential hK has hst htb hg hSR x w) =
    J (e.symm (smoothScalarToHs (g s) (k : ℝ) (kernelScoreMeanZero hK has hst htb x w).val))
  have hpot := kernelPotentialHs_eq_inverse hK has hst htb hg hSR x w k
  change smoothScalarToHs (g s) ((k + 2 : ℕ) : ℝ)
      (kernelPotential hK has hst htb hg hSR x w) =
    e.symm (smoothScalarToHs (g s) (k : ℝ) (kernelScoreMeanZero hK has hst htb x w).val) at hpot
  rw [← hpot]
  exact (tensorHsInclusion_smoothScalarToHs (g s) _ _).symm

end RicciFlow.HeatTensors
