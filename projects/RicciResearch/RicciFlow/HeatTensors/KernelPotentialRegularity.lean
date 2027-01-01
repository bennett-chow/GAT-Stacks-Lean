/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.HeatTensors.KernelPoissonParameter
import RicciFlow.HeatTensors.KernelDensityVariation

/-! # Smooth source dependence of the actual potential in H1

The existing normalized smooth potential is identified with the bounded weak
inverse applied to the actual source density variation. No new solution is
chosen for the parameter theorem.
-/

noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Laplacian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry.Operator RicciFlow.Bamler.Score
open scoped Manifold ContDiff

namespace RicciFlow.HeatTensors

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
  (hg : MetricFamilyLocallySmoothOn g a b)
  (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
    -2 * ricciTensor (g q) y V V ≤ deriv (fun r => (g r).inner y V V) q)

/-- The existing smooth transport potential in the canonical earlier H1 space. -/
def kernelPotentialH1 (x : M) (v : TangentSpace I x) : H1Compl (g s) :=
  smoothToH1Compl (g s) ⟨kernelPotential hK has hst htb hg hSR x v,
    (kernelPotential hK has hst htb hg hSR x v).contMDiff⟩

/-- The actual smooth potential is exactly the fixed-space weak inverse of
its source density load. -/
theorem kernelPotentialH1_eq_inverse (x : M) (v : TangentSpace I x) :
    kernelPotentialH1 hK has hst htb hg hSR x v =
      (weightedPoissonForm (g s) (kernelDensity hK has hst htb x)).inverse
        (continuousWeightMean (g s) (kernelDensityVariation hK has hst htb x v : C(M, ℝ))) := by
  obtain ⟨m, hm, hmin⟩ := kernelDensity_lower_bound hK has hst htb x
  let e := weightedPoissonFormEquiv (g s) (kernelDensity hK has hst htb x)
    (kernelDensity_mass hK has hst htb x) hm hmin (by positivity : 0 ≤ 2 * (t-s))
    (kernelDensity_poincare_H1 hK has hst htb hg hSR x)
  have he : (e : H1Compl (g s) →L[ℝ] StrongDual ℝ (H1Compl (g s))) =
      weightedPoissonForm (g s) (kernelDensity hK has hst htb x) := by
    ext u w
    exact weightedPoissonFormEquiv_apply (g s) (kernelDensity hK has hst htb x)
      (kernelDensity_mass hK has hst htb x) hm hmin (by positivity)
      (kernelDensity_poincare_H1 hK has hst htb hg hSR x) u w
  rw [← he, ContinuousLinearMap.inverse_equiv]
  apply e.injective
  change e _ = e (e.symm _)
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change (e : H1Compl (g s) →L[ℝ] StrongDual ℝ (H1Compl (g s))) _ = _
  rw [he]
  ext w
  have hmean : weightedMean (g s) (kernelDensity hK has hst htb x)
      (kernelPotentialH1 hK has hst htb hg hSR x v) = 0 := by
    rw [kernelPotentialH1, kernelDensity_eq_expNeg, weightedMean_expNeg_smooth,
      weightedVolume_kernelLogWeight]
    exact kernelPotential_centered hK has hst htb hg hSR x v
  rw [weightedPoissonForm_apply, hmean, zero_mul, add_zero, continuousWeightMean_smooth]
  refine UniformSpace.Completion.induction_on
    (p := fun w : H1Compl (g s) =>
      weightedDirichletForm (g s) (kernelDensity hK has hst htb x)
        (kernelPotentialH1 hK has hst htb hg hSR x v) w =
      weightedMean (g s) (kernelDensityVariation hK has hst htb x v) w) w ?_ ?_
  · exact isClosed_eq (ContinuousLinearMap.continuous _)
      (ContinuousLinearMap.continuous _)
  · intro w
    change weightedDirichletForm (g s) (kernelDensity hK has hst htb x)
      (kernelPotentialH1 hK has hst htb hg hSR x v) (smoothToH1Compl (g s) w) =
      weightedMean (g s) (kernelDensityVariation hK has hst htb x v)
        (smoothToH1Compl (g s) w)
    rw [kernelPotentialH1, weightedDirichletForm_symm,
      kernelDensity_eq_expNeg, weightedDirichletForm_expNeg_smooth]
    have hgreen := positiveWeightedLaplacian_green (g s)
      (kernelLogWeight hK has hst htb x) w.toContMDiffMap
      (kernelPotential hK has hst htb hg hSR x v)
    simp only [SmoothScalar.coe_toContMDiffMap] at hgreen
    rw [← hgreen]
    simp_rw [positiveWeightedLaplacian_kernelPotential]
    rw [integral_kernel_weightedVolume, weightedMean_smooth]
    apply integral_congr_ae
    filter_upwards with y
    change K x t y s * (w.toFun y * kernelScore K t s x v y) =
      (K x t y s * kernelScore K t s x v y) * w.toFun y
    ring

/-- In source coordinates the actual potential depends smoothly in the fixed
H1 norm. This assertion does not claim higher Sobolev or joint target regularity. -/
theorem kernelPotentialH1_contDiffOn_chart (p : M) (v : E) :
    ContDiffOn ℝ ∞ (fun z => kernelPotentialH1 hK has hst htb hg hSR
      ((extChartAt I p).symm z)
      (TensorLieDeriv.tangentConstInChart p v ((extChartAt I p).symm z)))
      (extChartAt I p).target := by
  have hi := kernelPoissonForm_inverse_contDiffOn_chart hK has hst htb hg hSR p
  have hv := ContinuousMap.contDiffOn_of_joint_contMDiff (isOpen_extChartAt_target p)
    (fun z => (kernelDensityVariation hK has hst htb ((extChartAt I p).symm z)
      (TensorLieDeriv.tangentConstInChart p v ((extChartAt I p).symm z)) : C(M, ℝ)))
    (contMDiffOn_kernelDensityVariation_chart hK has hst htb p v)
  have hl := (continuousWeightMean (g s)).contDiff.comp_contDiffOn hv
  apply (hi.clm_apply hl).congr
  intro z _
  exact kernelPotentialH1_eq_inverse hK has hst htb hg hSR _ _

end RicciFlow.HeatTensors
