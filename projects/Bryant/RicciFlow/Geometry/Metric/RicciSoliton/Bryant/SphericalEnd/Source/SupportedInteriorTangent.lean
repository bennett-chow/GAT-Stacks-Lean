/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorTangentSequence
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OriginalLimitSupport

/-! # A fully defined infinitesimal tangent with its actual original negative-entropy diagonal -/
noncomputable section
open Set Filter MeasureTheory Bamler
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped ENNReal NNReal Topology
universe u

namespace Bamler.MetricFlowPair
/-- A concentrated ancient pair with a terminal vertex has a full future-continuous
support representative which keeps the actual vertex and the same concentration. -/
theorem exists_vertex_support_representative {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} {H : ℝ≥0}
    (hH : Q.flow.IsHConcentrated H) (hz : Q.HasSingletonSlice 0) :
    ∃ (F : MetricFlow.{u} (Iic (0 : ℝ))) (μ : F.ConjugateHeatFlow)
      (e : Q.AEIsometry (ofConjugateHeatFlowSupport μ)), 0 ∈ e.times ∧
      (ofConjugateHeatFlowSupport μ).HasSingletonSlice 0 ∧
      (ofConjugateHeatFlowSupport μ).flow.IsHConcentrated H ∧
      (ofConjugateHeatFlowSupport μ).flow.IsFutureContinuous := by
  have hI : (Iic (0 : ℝ)).OrdConnected := ordConnected_Iic
  have hTC : Iic (0 : ℝ) ⊆ rightLimitClosure Q.times :=
    hI.subset_rightLimitClosure_of_conull_of_top_mem bddAbove_Iic Q.null_compl
      (by rw [csSup_Iic]; exact hz.1)
  obtain ⟨V,hV,hcV,e,he⟩ := Q.exists_full_representative_on_rightLimit_subset hH
    (Subset.rfl : Iic (0 : ℝ) ⊆ Iic 0) hTC (by simp) (Subset.rfl : Q.times ⊆ Q.times) Q.subset
  have he0 := he hz.1
  have hVz := (e.hasSingletonSlice_iff ⟨0,he0⟩).mp hz
  let d (t : Iic (0 : ℝ)) := V.conjugate.meanDistance ⟨t,hV.symm.subset t.2⟩
  obtain ⟨W,hW,hcW,_,hfW,_,_,_,e',he'⟩ :=
    V.exists_futureContinuous_representative_of_continuity_times hcV hI bddAbove_Iic hV
      (fun t => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (variance_le_of_singleton_zero hcV hVz t))
      d (fun _ => rfl)
  have hz' : 0 ∈ e'.times := he' (Or.inr ⟨mem_Iic.mpr le_rfl,by simp⟩)
  let h := hW.symm.subset
  let F := W.flow.restrict h
  let μ := W.conjugate.restrict W.flow h
  let j := fullSupportFlowIsometry μ (fun t => W.fullSupport ⟨t,h t.2⟩)
  let e'' := (e.trans e').trans (W.toFullSupportPairIsometry h)
  have he'' : 0 ∈ e''.times := ⟨⟨he0,hz'⟩,by
    rw [W.toFullSupportPairIsometry_times]
    exact mem_Iic.mpr le_rfl⟩
  refine ⟨F,μ,e'',he'',(e''.hasSingletonSlice_iff ⟨0,he''⟩).mp hz,
    (j.isHConcentrated_iff _).mpr (hcW.restrict W.flow h),?_⟩
  exact fun t => (j.isFutureContinuousAt_iff t).mpr
    (MetricFlow.IsFutureContinuousAt.restrict W.flow h t (hfW _))
end Bamler.MetricFlowPair

namespace BryantBlueprint.PhysicalSourceSlabs
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}

/-- At every interior zero of the radius there is a fully defined future-continuous
tangent with a singleton vertex and a strictly negative original Nash entropy limit. -/
theorem RadiusAtlas.exists_supported_negative_entropy_tangent (D : B.RadiusAtlas p)
    (t : (ofConjugateHeatFlowSupport μ).times) (x : (ofConjugateHeatFlowSupport μ).flow.Slice t)
    (ht : (t : ℝ) < 0) (hz : D.radius ⟨t, x⟩ = 0) :
    ∃ (G : MetricFlow.{u} (Iic (0 : ℝ))) (ν : G.ConjugateHeatFlow),
      let V := ofConjugateHeatFlowSupport ν
      (ofConjugateHeatFlowSupport μ).IsTangentFlowAt t x V ∧ V.HasSingletonSlice 0 ∧
      V.flow.IsHConcentrated (bamlerHn 4) ∧ V.flow.IsFutureContinuous ∧
      ∃ E : InteriorTangentSequence B t V, E.entropy < 0 := by
  obtain ⟨Q,⟨a,ha,hdiv,hq⟩,hH,_,_⟩ := D.exists_negative_entropy_tangent t x ht hz
  obtain ⟨G,ν,e,he,hv,hH',hf⟩ := exists_vertex_support_representative hH hq.1
  let V := ofConjugateHeatFlowSupport ν
  have hAlong := isTangentFlowAlong_iff.mpr ((isTangentFlowAlong_iff.mp hq).of_aeIsometry e he)
  have hQ : (ofConjugateHeatFlowSupport μ).IsTangentFlowAt t x V := ⟨a,ha,hdiv,hAlong⟩
  obtain ⟨ε,hε,h⟩ := D.exists_interiorTangentSequence
  obtain ⟨E,hE⟩ := h t x ht hz _ hQ
  exact ⟨G,ν,hQ,hv,hH',hf,E,hE.trans_lt (neg_neg_of_pos hε)⟩

end BryantBlueprint.PhysicalSourceSlabs
