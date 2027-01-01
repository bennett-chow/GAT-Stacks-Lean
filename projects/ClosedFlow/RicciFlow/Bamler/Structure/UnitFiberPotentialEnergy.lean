/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SplitStaticCounterexamples
import RicciFlow.Bamler.Structure.SelfsimilarPotentialGradientFourth
import RicciFlow.Geometry.Flow.RicciFlow.HeatKernel

/-! # The actual fourth potential-gradient budget on the slicing band

The normalized four-dimensional selfsimilar/static row gives the uniform
budget 2048 on `[T-2,T-1]` with its original supplied conjugate kernel.
Neither a fourth-moment supplier nor a chosen-fiber energy bound is assumed.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- The actual normalized row supplies a fixed fourth-gradient budget on the
entire macroscopic slicing band. This uses its selfsimilar and static tests,
not an assumed analytic energy decomposition. -/
theorem ClosedUnitRicciSource.potential_gradient_fourth_on_slicing_band
    (hdim : Module.finrank ℝ E = 4) (X : ClosedUnitRicciSource.{u} E)
    {δ : ℝ} (hδ : δ ≤ 1 / 2)
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hss : IsAlmostSelfsimilar X.data.S X.kernel X.time δ 1 X.data.basepoint)
    (hst : X.almostStatic δ) :
    let F := fun t => ∫ x, (X.time - t) ^ 4 *
      normGradSqFun (X.data.S.base.metric t)
        (kernelPotential X.data.S.base.metric X.kernel t X.time X.data.basepoint) x ^ 2
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint t
    IntegrableOn F (Icc (X.time - 2) (X.time - 1)) ∧
      (∫ t in (X.time - 2)..(X.time - 1), F t) ≤ 2048 := by
  let F := fun t => ∫ x, (X.time - t) ^ 4 *
    normGradSqFun (X.data.S.base.metric t)
      (kernelPotential X.data.S.base.metric X.kernel t X.time X.data.basepoint) x ^ 2
    ∂conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint t
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hfull := hss.potential_gradient_fourth_integrable_and_le hst X.data.isSolution
    X.isKernel hg ha le_rfl (Ioo_subset_Icc_self.trans hJ)
    (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1) hδ
  have hi : IntegrableOn F (Icc (X.time - 2) (X.time - 1 / 2)) := by
    convert hfull.1 using 1; norm_num [F, splittingStart, splittingEnd]
  have hb : (∫ t in (X.time - 2)..(X.time - 1 / 2), F t) ≤ 2048 := by
    have hh := hfull.2
    norm_num [splittingStart, splittingEnd, hdim] at hh
    change (∫ t in (X.time - 2)..(X.time - 1 / 2), F t) ≤ _ at hh
    linarith only [hh, hδ]
  have hint : IntervalIntegrable F volume (X.time - 2) (X.time - 1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr hi
  have hpos : 0 ≤ᵐ[volume.restrict (Ioc (X.time - 2) (X.time - 1 / 2))] F :=
    Filter.Eventually.of_forall fun t => integral_nonneg fun x => by positivity
  have hm := intervalIntegral.integral_mono_interval le_rfl (by linarith : X.time - 2 ≤ X.time - 1)
    (by linarith : X.time - 1 ≤ X.time - 1 / 2) hpos hint
  exact ⟨hi.mono_set (Icc_subset_Icc le_rfl (by linarith)), hm.trans hb⟩

end RicciFlow.Bamler.Structure
