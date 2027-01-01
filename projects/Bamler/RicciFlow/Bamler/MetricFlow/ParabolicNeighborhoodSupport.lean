/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConjugateSupportPair
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhoodSlice
import RicciFlow.MeasureTheory.WassersteinOne.IsometryAmbient

/-! # P-star neighborhoods on the actual supports of a conjugate heat flow -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal NNReal
namespace Bamler.MetricFlowPair
open MetricFlow
universe u

/-- Restriction to a conjugate heat flow's actual supports preserves P-star
membership under the original inclusion, including greatest-time Dirac supports. -/
theorem mem_parabolicNeighborhood_ofConjugateHeatFlowSupport_iff
    {J : Set ℝ} {F : MetricFlow.{u} J} (μ : F.ConjugateHeatFlow)
    (x y : SpaceTime (ofConjugateHeatFlowSupport μ).flow)
    (A Tminus Tplus : ℝ≥0) (hbase : (x.time : ℝ) - Tminus ∈ J) :
    y ∈ parabolicNeighborhood (ofConjugateHeatFlowSupport μ).flow x A Tminus Tplus hbase ↔
      (⟨y.time, y.point.val⟩ : SpaceTime F) ∈
        parabolicNeighborhood F ⟨x.time, x.point.val⟩ A Tminus Tplus hbase := by
  let G := (ofConjugateHeatFlowSupport μ).flow
  let s : J := ⟨(x.time : ℝ) - Tminus, hbase⟩
  have hk (t : J) (hst : s ≤ t) (p : G.Slice t) :
      (G.kernelProbability s t hst p).map Subtype.val =
        F.kernelProbability s t hst p.val := by
    apply Subtype.ext
    exact ofConjugateHeatFlowSupport_map_kernel μ s t hst p
  have hw (hy : s ≤ y.time) :
      wassersteinOnePrimal
        (G.kernelProbability s x.time (sub_le_self _ Tminus.coe_nonneg) x.point)
        (G.kernelProbability s y.time hy y.point) =
      wassersteinOnePrimal
        (F.kernelProbability s x.time (sub_le_self _ Tminus.coe_nonneg) x.point.val)
        (F.kernelProbability s y.time hy y.point.val) := by
    rw [← hk x.time _ x.point, ← hk y.time hy y.point]
    exact (wassersteinOnePrimal_map_eq_of_complete_source _ _
      (isometry_subtype_coe : Isometry (Subtype.val : G.Slice s → F.Slice s))).symm
  constructor
  · rintro ⟨hy, ht, hc⟩
    exact ⟨hy, ht, (hw hy) ▸ hc⟩
  · rintro ⟨hy, ht, hc⟩
    exact ⟨hy, ht, (hw hy).symm ▸ hc⟩

/-- The SAME distinguished probability gives exactly the same whole-slice mass
before and after support restriction; no full-support or strict-time premise is needed. -/
theorem measure_parabolicNeighborhood_ofConjugateHeatFlowSupport
    {J : Set ℝ} {F : MetricFlow.{u} J} (μ : F.ConjugateHeatFlow)
    (x : SpaceTime (ofConjugateHeatFlowSupport μ).flow)
    (A Tminus Tplus : ℝ≥0) (hbase : (x.time : ℝ) - Tminus ∈ J) (t : J) :
    ((ofConjugateHeatFlowSupport μ).conjugate.probability t :
        Measure ((ofConjugateHeatFlowSupport μ).flow.Slice t))
      {y | (⟨t, y⟩ : SpaceTime (ofConjugateHeatFlowSupport μ).flow) ∈
        parabolicNeighborhood (ofConjugateHeatFlowSupport μ).flow x A Tminus Tplus hbase} =
      (μ.probability t : Measure (F.Slice t))
        {y | (⟨t, y⟩ : SpaceTime F) ∈
          parabolicNeighborhood F ⟨x.time, x.point.val⟩ A Tminus Tplus hbase} := by
  let G := (ofConjugateHeatFlowSupport μ).flow
  let B := {y : F.Slice t | (⟨t, y⟩ : SpaceTime F) ∈
    parabolicNeighborhood F ⟨x.time, x.point.val⟩ A Tminus Tplus hbase}
  have hB : MeasurableSet B :=
    (F.isOpen_parabolicNeighborhood_slice
      ⟨x.time, x.point.val⟩ A Tminus Tplus hbase t).measurableSet
  have heq : {y : G.Slice t | (⟨t, y⟩ : SpaceTime G) ∈
      parabolicNeighborhood G x A Tminus Tplus hbase} = Subtype.val ⁻¹' B := by
    ext y
    exact mem_parabolicNeighborhood_ofConjugateHeatFlowSupport_iff
      μ x ⟨t, y⟩ A Tminus Tplus hbase
  calc
    _ = ((ofConjugateHeatFlowSupport μ).conjugate.probability t : Measure (G.Slice t))
        (Subtype.val ⁻¹' B) := congrArg _ heq
    _ = (((ofConjugateHeatFlowSupport μ).conjugate.probability t : Measure (G.Slice t)).map
        Subtype.val) B := (Measure.map_apply measurable_subtype_coe hB).symm
    _ = _ := congrArg (fun ν : Measure (F.Slice t) => ν B)
      (ofConjugateHeatFlowSupport_map_probability μ t)

end Bamler.MetricFlowPair
