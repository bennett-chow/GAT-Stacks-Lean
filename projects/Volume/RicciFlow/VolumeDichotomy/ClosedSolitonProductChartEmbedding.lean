/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSolitonProductTopologyOnOriginalBand
import RicciFlow.Bamler.MetricFlow.LeftAccumulationTime

/-! # The open spacetime embedding of a metric model on the original clock -/
noncomputable section
open Set Filter Metric MeasureTheory Bamler Bamler.MetricFlow
open scoped ENNReal NNReal Topology
namespace RicciFlow.VolumeDichotomy
universe u v w
variable {I : Set ℝ} {hI : IsSolitonTimes I} {F : MetricFlow.{u} I}
  {μ : F.ConjugateHeatFlow} {X : Type v} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (A : SolitonModel hI F μ X)

/-- Every open metric model gives an open spacetime chart in fixed soliton
coordinates. Its time and spatial maps are exactly the original ones. -/
theorem soliton_metric_chart_spacetime_openEmbedding
    (o : X) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (drift : ∀ (s t : I) (st : s ≤ t), (s : ℝ) ∈ Icc (-3) (-1) →
      (t : ℝ) ∈ Icc (-2) (-1) → ∀ x : X,
      (∫⁻ z, edist (A.phiInv s x) z ∂F.kernel s t st (A.phiInv t x)) ≤
        ENNReal.ofReal ((a + b * dist o x) * Real.sqrt ((t : ℝ) - s)))
    (inc : Ioo (-2 : ℝ) (-1) ⊆ I) {M : Type w} [TopologicalSpace M]
    (j : M → X) (hj : Topology.IsOpenEmbedding j) :
    Topology.IsOpenEmbedding (fun z : M × Ioo (-2 : ℝ) (-1) =>
      (⟨⟨z.2,inc z.2.2⟩,A.phiInv ⟨z.2,inc z.2.2⟩ (j z.1)⟩ : F.SpaceTime)) := by
  let J := Ioo (-2 : ℝ) (-1)
  let U := {q : F.SpaceTime | (q.time : ℝ) ∈ J}
  have op : IsOpen U := isOpen_Ioo.preimage F.continuous_time
  let t (s : J) : I := ⟨s,inc s.2⟩
  have left (r : I) (hr : (r : ℝ) ∈ J) : IsLeftAccumulationTime I r :=
    isLeftAccumulationTime_of_Ioo_subset hr.1 (fun q h => inc ⟨h.1,h.2.trans hr.2⟩)
  let forward (z : X × J) : F.SpaceTime := ⟨t z.2,A.phiInv (t z.2) z.1⟩
  have cf : Continuous forward := by
    apply continuous_iff_continuousAt.mpr
    intro z
    apply soliton_model_realization_tendsto_of_point_drift A (𝓝 z) (fun w : X × J => t w.2)
      Prod.fst (t z.2) z.1 (left _ z.2.2) z.2.2
      ((continuous_subtype_val.comp continuous_snd).continuousAt) continuous_fst.continuousAt
      (a + b * dist o z.1)
    exact fun s u su hs hu => drift s u su ⟨(by norm_num : (-3 : ℝ) ≤ -2).trans hs.1,hs.2⟩ hu z.1
  have back : Continuous (fun p : U => A.phi p.val.time p.val.point) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (soliton_model_projection_continuousAt_of_affine_drift A o a b ha hb drift p.val
      (left p.val.time p.2) p.2).comp continuous_subtype_val.continuousAt
  let equiv : X × J ≃ₜ U := {
    toFun z := ⟨forward z,z.2.2⟩
    invFun p := (A.phi p.val.time p.val.point,⟨p.val.time,p.2⟩)
    left_inv := fun ⟨x,s⟩ => by simp only [forward,t,A.phi_phiInv]
    right_inv := fun ⟨⟨s,x⟩,hs⟩ => by simp only [forward,t,A.phiInv_phi]
    continuous_toFun := cf.subtype_mk _
    continuous_invFun :=
      back.prodMk ((F.continuous_time.comp continuous_subtype_val).subtype_mk _) }
  exact (op.isOpenEmbedding_subtypeVal.comp equiv.isOpenEmbedding).comp
    (hj.prodMap (Topology.IsOpenEmbedding.id (X := J)))

end RicciFlow.VolumeDichotomy
