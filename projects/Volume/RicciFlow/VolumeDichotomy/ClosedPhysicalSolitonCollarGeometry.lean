/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPointedLocalSolitonCoordinates
import RicciFlow.VolumeDichotomy.ClosedMovingMetricChartOnThePhysicalBand
import RicciFlow.Geometry.RicciFlow

/-! # The geometric fields of the original regular chart on one moving soliton collar -/
noncomputable section
open Set Filter Topology MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness RicciFlow.Geometry
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2

/-- On the actual physical soliton action, the Ricci-flow, metric and
spacetime parts of a native chart hold simultaneously on a fixed collar.
At some time strictly before physical time minus one it contains the specified model
basepoint on its own orbit. -/
theorem original_geometric_chart_on_pointed_soliton_collar
    {I : Set ℝ} {hI : IsSolitonTimes I} {F : MetricFlow.{u} I} {μ : F.ConjugateHeatFlow}
    {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : SolitonModel hI F μ X) (o : X) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (drift : ∀ (s t : I) (st : s ≤ t), (s : ℝ) ∈ Icc (-3) (-1) →
      (t : ℝ) ∈ Icc (-2) (-1) → ∀ x : X,
      (∫⁻ z, edist (A.phiInv s x) z ∂F.kernel s t st (A.phiInv t x)) ≤
        ENNReal.ofReal ((a + b * dist o x) * Real.sqrt ((t : ℝ) - s)))
    (inc : Ioo (-2 : ℝ) (-1) ⊆ I) (M : PointedRiemannianManifold.{u, 0, 0} (𝓡 4))
    (j : M.M → X) (embed : IsOpenEmbedding j)
    (localMetric : ∀ x : M.M, ∃ B ∈ 𝓝 x, ∀ y ∈ B, ∀ z ∈ B,
      edist (j y) (j z) = riemannianEDistOf M.metric y z)
    (potential : X → ℝ) (smooth : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (potential ∘ j))
    (sol : gradientRicciSoliton M.metric ⟨potential ∘ j,smooth⟩ 1) :
    let P := LocalSoliton.pointedLocalSolitonChart M j potential smooth
    let K := Ioo (-2 : ℝ) (-1) ∩ Metric.ball (-1 : ℝ) P.δ
    let time (t : K) : I := ⟨t,inc t.2.1⟩
    let slice (t : K) (x : P.U) := A.phiInv (time t) (j (P.flow t x))
    IsOpen K ∧ K.OrdConnected ∧ IsRicciFlowOn P.metric K ∧
      IsOpenEmbedding (fun z : P.U × K => (⟨time z.2,slice z.2 z.1⟩ : F.SpaceTime)) ∧
      (∀ (t : K) (x : P.U), ∃ B ∈ 𝓝 x, ∀ y ∈ B, ∀ z ∈ B,
        edist (slice t y) (slice t z) = riemannianEDistOf (P.metric t) y z) ∧
      ∃ (t : K) (x : P.U), slice t x = A.phiInv (time t) (j M.basepoint) := by
  intro P K time slice
  have openK : IsOpen K := isOpen_Ioo.inter Metric.isOpen_ball
  have ord : K.OrdConnected := by
    dsimp only [K]
    rw [Real.ball_eq_Ioo]
    infer_instance
  have flow : IsRicciFlowOn P.metric K := {
    locallySmooth := fun c hc d hd _ => MetricFamilyLocallySmoothOn.of_contMDiffOn P.metric_joint
      ((Metric.isOpen_ball.prod isOpen_univ).mem_nhdsSet.mpr
        (prod_mono ((ord.out hc hd).trans inter_subset_right) Subset.rfl))
    equation := fun t ht x v w => (P.ricciFlow sol ht.2 x v w).hasDerivWithinAt }
  have neg (t : K) : (t : ℝ) < 0 := P.time_negative t t.2.2
  let Φ (t : K) := (P.flow t).toHomeomorph
  let args (p : M.M × K) : ℝ × M.M := (p.2.val,p.1)
  have cont : Continuous args := (continuous_subtype_val.comp continuous_snd).prodMk continuous_fst
  have hΦ : Continuous (fun p : M.M × K => Φ p.2 p.1) :=
    continuous_iff_continuousAt.mpr fun p =>
      ((P.flow_joint (neg p.2) p.1).continuousAt.comp (f := args) cont.continuousAt)
  have hiΦ : Continuous (fun p : M.M × K => (Φ p.2).symm p.1) :=
    continuous_iff_continuousAt.mpr fun p =>
      ((P.inverse_joint (neg p.2) p.1).continuousAt.comp (f := args) cont.continuousAt)
  refine ⟨openK,ord,flow,soliton_moving_model_chart_spacetime_openEmbedding A o a b ha hb drift
    inc j embed openK inter_subset_left P.U Φ hΦ hiΦ,?_,?_⟩
  · intro t x
    obtain ⟨B,hB,localDistance⟩ := P.local_edist t.2.2 x
    obtain ⟨D,hD,chart⟩ := localMetric (P.flow t x)
    let k (y : P.U) := P.flow t y
    have ck : Continuous k := (P.flow t).continuous.comp continuous_subtype_val
    refine ⟨Subtype.val ⁻¹' B ∩ k ⁻¹' D,
      inter_mem (continuous_subtype_val.continuousAt.preimage_mem_nhds hB)
        (ck.continuousAt.preimage_mem_nhds hD),?_⟩
    intro y hy z hz
    rw [localDistance y z hy.1 hz.1,← chart (k y) hy.2 (k z) hz.2]
    change edist (A.phiInv (time t) (j (k y))) (A.phiInv (time t) (j (k z))) = _
    rw [edist_dist,A.dist_eq,A.phi_phiInv,A.phi_phiInv,edist_dist,
      ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    rw [solitonScale,Real.coe_sqrt,
      Real.coe_toNNReal (-((time t : I) : ℝ)) (neg_nonneg.mpr (neg t).le)]
  · have near := inter_mem (Metric.ball_mem_nhds (-1 : ℝ) P.δ_pos) P.basepoint_in_image
    have times : ∀ᶠ t in 𝓝[<] (-1 : ℝ), t ∈ K ∧
        M.basepoint ∈ range (fun x : P.U => P.flow t x) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds near,Ioo_mem_nhdsLT (by norm_num : (-2 : ℝ) < -1)]
        with t h atTime
      exact ⟨⟨atTime,h.1⟩,h.2⟩
    obtain ⟨t,ht,x,point⟩ := times.exists
    exact ⟨⟨t,ht⟩,x,congrArg (fun y => A.phiInv (time ⟨t,ht⟩) (j y)) point⟩

end RicciFlow.VolumeDichotomy
