/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketActualSource
import RicciFlow.Geometry.Operator.Gradient.PairingRegularity
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDualForcedIntegral
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDualTensorContinuity
import RicciFlow.Bamler.Entropy.PointedScalarSolitonRegularity
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.SolitonDefectContinuity

/-! # The literal original-row scalar commutator tested by its actual dual

The finite identity retains both source defects. All forcing continuity
and space/time integrability follow from the genuine compact source jets.
The heat equation is used only on the open band, including no endpoint
equation among the hypotheses.
-/
noncomputable section
open Set Filter Bundle MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving _root_.RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An ordinary closed row obeys the exact weak commutator identity with
the same kernel, pole, two time faces and true terminal Doob test. Neither
almost selfsimilarity nor vanishing of either defect is assumed. -/
theorem closedTangent_actual_scalar_commutator_dual_integral
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b c d T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hac : a ≤ c) (hcd : c < d) (hdT : d < T) (hTb : T ≤ b)
    (hcarrier : Icc c d ⊆ J.carrier) (p : M) (W : ℝ)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc c d ×ˢ univ))
    (hheat : ∀ r ∈ Ioo c d, ∀ x,
      HasDerivAt (fun t => u t x) (sliceLaplacian S.base.metric r (u r) x) r) :
    let g := S.base.metric
    let f (r : ℝ) := kernelPotential g K r T p
    let H₀ (r : ℝ) (x : M) := ((Module.finrank ℝ E : ℝ)/2+W)*r+(T-r)*f r x
    let E₀ (r : ℝ) (x : M) := W-perelmanDifferentialBracket (g r) (T-r) (f r) x
    let B₀ (r : ℝ) (x : M) := (T-r)*sliceLaplacian g r (u r) x-
      (g r).inner x (gradientFun (g r) (H₀ r) x) (gradientFun (g r) (u r) x)
    let F (r : ℝ) (x : M) :=
      2*inner0S (g r) x 2 ((T-r) • metricRicciAt (g r) x+
        hessTensorAt (g r) (H₀ r) x-(1/2 : ℝ) • metricTensor0S (g r) x)
        (hessTensorAt (g r) (u r) x)-
      (g r).inner x (gradientFun (g r) (E₀ r) x) (gradientFun (g r) (u r) x)
    let ν (r : ℝ) := conjugateKernelMeasure g K T p r
    let v := closedTangentDoobDualTest g K T p d ψ
    let R (r : ℝ) := ∫ x, F r x*v r x ∂ν r
    (∀ r ∈ Icc c d, Integrable (fun x => F r x*v r x) (ν r)) ∧
      IntervalIntegrable R volume c d ∧
      (∫ x, B₀ d x*ψ x ∂ν d)-(∫ x, B₀ c x*v c x ∂ν c) = ∫ r in c..d, R r := by
  intro g f H₀ E₀ B₀ F ν v R
  have htime : Icc c d ⊆ Ico a T := fun r hr => ⟨hac.trans hr.1,hr.2.trans_lt hdT⟩
  have hm := hg.contMDiffOn.mono (prod_mono
    (show Icc c d ⊆ Icc a b from fun r hr =>
      ⟨(htime hr).1,(htime hr).2.le.trans hTb⟩) Subset.rfl)
  have hf := (kernelPotential_contMDiffOn_earlier hK hTb p).mono
    (prod_mono htime Subset.rfl)
  have hH : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry H₀) (Icc c d ×ˢ univ) :=
    (contMDiffOn_const.mul contMDiffOn_fst).add
      ((contMDiffOn_const.sub contMDiffOn_fst).mul hf)
  have hE : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry E₀) (Icc c d ×ˢ univ) :=
    contMDiffOn_const.sub (kernelPotential_bracket_contMDiffOn_closed_band hK hg hac hdT hTb p)
  have hL := RicciFlow.Geometry.Operator.contMDiffOn_laplacian_of_joint_metric_within_normed
    g hm hu
  have hP := gradient_pairing_contMDiffOn_family g hm H₀ u hH hu
  have hB : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry B₀) (Icc c d ×ˢ univ) :=
    ((contMDiffOn_const.sub contMDiffOn_fst).mul hL).sub hP
  have hmetric : tensor0SFamilyContinuousOnSet 2 (Icc c d)
      (fun r x => metricTensorField (g r) x) :=
    hS.smoothMetric.metricTensor_cont.mono hcarrier
  have hRic : tensor0SFamilyContinuousOnSet 2 (Icc c d)
      (fun r x => metricRicciAt (g r) x) := by
    simpa only [SolutionOn.ricci,SolutionFamily.ricci_apply,SolutionFamily.ricciAt,
      SolutionOn.family] using hS.ricciCont.mono hcarrier
  have hHH := hessTensorAt_family_continuousOn g (uniqueDiffOn_Icc hcd) hm H₀ hH
  have hHu := hessTensorAt_family_continuousOn g (uniqueDiffOn_Icc hcd) hm u hu
  have hage : Continuous (fun q : {r : ℝ // r ∈ Icc c d} × M => T-q.1.1) :=
    continuous_const.sub (continuous_subtype_val.comp continuous_fst)
  have hscaled := tensor0SFamilyContinuousOnSet.smul (f := fun r (_ : M) => T-r) hage hRic
  have hshift := tensor0SFamilyContinuousOnSet.smul
    (f := fun (_ : ℝ) (_ : M) => -(1/2 : ℝ)) continuous_const hmetric
  have hA : tensor0SFamilyContinuousOnSet 2 (Icc c d) (fun r x =>
      (T-r) • metricRicciAt (g r) x+hessTensorAt (g r) (H₀ r) x-
        (1/2 : ℝ) • metricTensor0S (g r) x) := by
    apply ((hscaled.add hHH).add hshift).congr
    intro r _ x
    have heq : metricTensorField (g r) x = metricTensor0S (g r) x := by
      ext z
      rw [metricTensorField_apply,metricTensor0S_apply]
    simp only [heq,neg_smul,sub_eq_add_neg]
  have hpair := closedTangent_tensor_inner_continuousOn g _ _ hmetric hA hHu
  have hgrad := (gradient_pairing_contMDiffOn_family g hm E₀ u hE hu).continuousOn
  have hF : ContinuousOn (Function.uncurry F) (Icc c d ×ˢ univ) :=
    (continuousOn_const.mul hpair).sub hgrad
  have hui := hu.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have heq (r : ℝ) (hr : r ∈ Ioo c d) (x : M) :
      HasDerivAt (fun t => B₀ t x) (sliceLaplacian g r (B₀ r) x+F r x) r := by
    have hd := closedTangent_actual_kernel_scalar_heat_commutator S hS hflow hg hK
      hac hdT hTb hr p W u hui hheat x
    apply hd.congr_deriv
    ring
  exact closedTangent_doob_dual_forced_integral hK hg hac hcd hdT hTb p hψ
    B₀ F (hB.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)) hB.continuousOn hF heq

end RicciFlow.VolumeDichotomy
