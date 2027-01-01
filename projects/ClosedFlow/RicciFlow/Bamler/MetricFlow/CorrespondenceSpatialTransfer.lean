/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceCost
import RicciFlow.MeasureTheory.WassersteinOne.AmbientMetric
import RicciFlow.MeasureTheory.WassersteinOne.AmbientMap
import RicciFlow.Bamler.MetricFlow.KernelSpatialTransfer
/-! # Spatial transfer costs in arbitrary correspondence ambients -/
universe u v w q a
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow.Correspondence
/-- Changing an earlier ambient slice through an actual ambient inclusion costs
at most the two actual canonical spatial coupling integrals. The SAME arbitrary
terminal comparison coupling is retained, and both ambients may be nonseparable. -/
theorem lintegral_kernelTransportCost_le_spatial_costs
    {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A : Set ℝ}
    (C : Correspondence.{u, v} F A) (i j : ι) (s r T : C.commonTimes i j)
    (hsr : s ≤ r) (hrT : r ≤ T)
    (e : C.Space ⟨r, C.subset_ambient i r.2.1⟩ →
      C.Space ⟨s, C.subset_ambient i s.2.1⟩) (he : Isometry e)
    (μ : (F i).ConjugateHeatFlow) (ν : (F j).ConjugateHeatFlow)
    {q : Measure ((F i).Slice (C.leftTime i j T) × (F j).Slice (C.rightTime i j T))}
    (hq : q.IsCoupling (μ.probability (C.leftTime i j T))
      (ν.probability (C.rightTime i j T))) :
    (∫⁻ z, C.kernelTransportCost i j s T (hsr.trans hrT) z ∂q) ≤
      (∫⁻ z, ∫⁻ x, edist (C.embedding i ⟨s, s.2.1⟩ x)
        (e (C.embedding i ⟨r, r.2.1⟩ z))
          ∂(F i).kernel (C.leftTime i j s) (C.leftTime i j r) hsr z
          ∂(μ.probability (C.leftTime i j r) : Measure _)) +
      (∫⁻ z, C.kernelTransportCost i j r T hrT z ∂q) +
      ∫⁻ z, ∫⁻ x, edist (C.embedding j ⟨s, s.2.2⟩ x)
        (e (C.embedding j ⟨r, r.2.2⟩ z))
          ∂(F j).kernel (C.rightTime i j s) (C.rightTime i j r) hsr z
          ∂(ν.probability (C.rightTime i j r) : Measure _) := by
  let f := C.embedding i ⟨s, s.2.1⟩
  let g := C.embedding j ⟨s, s.2.2⟩
  let f' := e ∘ C.embedding i ⟨r, r.2.1⟩
  let g' := e ∘ C.embedding j ⟨r, r.2.2⟩
  have hf : Isometry f := C.isometry_embedding i _
  have hg : Isometry g := C.isometry_embedding j _
  have hf' : Isometry f' := he.comp (C.isometry_embedding i _)
  have hg' : Isometry g' := he.comp (C.isometry_embedding j _)
  let a (x : (F i).Slice (C.leftTime i j T)) := wassersteinOnePrimal
    (((F i).kernelProbability (C.leftTime i j s) (C.leftTime i j T)
      (hsr.trans hrT) x).map f)
    (((F i).kernelProbability (C.leftTime i j r) (C.leftTime i j T) hrT x).map f')
  let d (x : (F j).Slice (C.rightTime i j T)) := wassersteinOnePrimal
    (((F j).kernelProbability (C.rightTime i j s) (C.rightTime i j T)
      (hsr.trans hrT) x).map g)
    (((F j).kernelProbability (C.rightTime i j r) (C.rightTime i j T) hrT x).map g')
  let b := C.kernelTransportCost i j r T hrT
  have ha : Measurable a := (F i).measurable_wassersteinOnePrimal_mapped_rows_same_terminal
    (C.leftTime i j s) (C.leftTime i j r) (C.leftTime i j T) (hsr.trans hrT) hrT f f' hf hf'
  have hd : Measurable d := (F j).measurable_wassersteinOnePrimal_mapped_rows_same_terminal
    (C.rightTime i j s) (C.rightTime i j r) (C.rightTime i j T) (hsr.trans hrT) hrT g g' hg hg'
  have hb : Measurable b := C.measurable_kernelTransportCost i j r T hrT
  have hpoint (z) : C.kernelTransportCost i j s T (hsr.trans hrT) z ≤
      a z.1 + b z + d z.2 := by
    let α := (F i).kernelProbability (C.leftTime i j s) (C.leftTime i j T) (hsr.trans hrT) z.1
    let α' := (F i).kernelProbability (C.leftTime i j r) (C.leftTime i j T) hrT z.1
    let β := (F j).kernelProbability (C.rightTime i j s) (C.rightTime i j T) (hsr.trans hrT) z.2
    let β' := (F j).kernelProbability (C.rightTime i j r) (C.rightTime i j T) hrT z.2
    have hmiddle : wassersteinOnePrimal (α'.map f') (β'.map g') = b z :=
      wassersteinOnePrimal_map_comp_isometry α' β' (C.isometry_embedding i _)
        (C.isometry_embedding j _) he
    change wassersteinOnePrimal (α.map f) (β.map g) ≤ _
    calc
      _ ≤ wassersteinOnePrimal (α.map f) (α'.map f') +
          wassersteinOnePrimal (α'.map f') (β.map g) :=
        wassersteinOnePrimal_map_triangle _ _ _ hf hf' hg
      _ ≤ wassersteinOnePrimal (α.map f) (α'.map f') +
          (wassersteinOnePrimal (α'.map f') (β'.map g') +
            wassersteinOnePrimal (β'.map g') (β.map g)) :=
        add_le_add le_rfl (wassersteinOnePrimal_map_triangle _ _ _ hf' hg' hg)
      _ = _ := by rw [hmiddle, wassersteinOnePrimal_map_comm β' β hg' hg, ← add_assoc]
  have heq : (∫⁻ z, a z.1 + b z + d z.2 ∂q) =
      (∫⁻ x, a x ∂(μ.probability (C.leftTime i j T) : Measure _)) +
      (∫⁻ z, b z ∂q) + ∫⁻ y, d y ∂(ν.probability (C.rightTime i j T) : Measure _) := by
    have hsum : Measurable (fun z => a z.1 + b z) := (ha.comp measurable_fst).add hb
    have haf : Measurable (fun z : (F i).Slice (C.leftTime i j T) ×
        (F j).Slice (C.rightTime i j T) => a z.1) := ha.comp measurable_fst
    rw [lintegral_add_left hsum, lintegral_add_left haf]
    rw [← lintegral_map ha measurable_fst, ← lintegral_map hd measurable_snd]
    rw [show q.map Prod.fst = (μ.probability (C.leftTime i j T) : Measure _) from hq.fst_eq,
      show q.map Prod.snd = (ν.probability (C.rightTime i j T) : Measure _) from hq.snd_eq]
  apply ((lintegral_mono hpoint).trans_eq heq).trans
  exact add_le_add (add_le_add
    (μ.lintegral_wassersteinOnePrimal_rows_le_spatial_cost (F i)
      (C.leftTime i j s) (C.leftTime i j r) (C.leftTime i j T) hsr hrT f f' hf hf') le_rfl)
    (ν.lintegral_wassersteinOnePrimal_rows_le_spatial_cost (F j)
      (C.rightTime i j s) (C.rightTime i j r) (C.rightTime i j T) hsr hrT g g' hg hg')
end Bamler.MetricFlow.Correspondence
