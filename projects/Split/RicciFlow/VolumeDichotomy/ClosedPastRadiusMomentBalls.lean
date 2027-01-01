/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPastRadiusMomentCoarse

/-! # Genuine small P-star balls centered in the original past region -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Transport RicciFlow.Bamler.Volume RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (q : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    IsFiniteMeasure (riemannianVolumeMeasure 𝓘(ℝ, E) M q) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace q

set_option maxHeartbeats 800000 in
-- Unifying the dependent kernel measures at the Dirac face exceeds the default budget.
/-- The actual time-first ball is measurable on its certified physical slab,
including its common earlier Dirac face. -/
theorem closedPast_measurable_ball_timeFirst
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel G a b K) (z : M × ℝ) (ρ : ℝ≥0)
    (hbase : a ≤ z.2 - (ρ : ℝ) ^ 2) (hzb : z.2 ≤ b) :
    MeasurableSet {w : ℝ × M | (w.2,w.1) ∈ kernelParabolicBall hK z ρ} := by
  let δ : ℝ := ((ρ ^ 2 : ℝ≥0) : ℝ)
  have hbase' : a ≤ z.2 - δ := by simpa only [δ,NNReal.coe_pow] using hbase
  have hzt : z.2 - δ ≤ z.2 := sub_le_self _ (by positivity)
  let T := Icc (z.2 - δ) b
  let d := fun w : T × M => conjugateKernelDistance G K hK hbase' hzt hzb
    w.1.2.1 w.1.2.2 z.1 w.2
  have hc := hK.continuous_conjugateKernelDistance (I := 𝓘(ℝ, E))
    (s := z.2 - δ) (t := z.2) hbase' hzt hzb z.1
  have hswap : Continuous (Prod.swap : T × M → M × T) := continuous_swap
  have hd := hc.comp hswap
  simp only [Function.comp_def,Prod.swap] at hd
  change Continuous d at hd
  let A := {w : T × M | (w.1 : ℝ) ≤ z.2 + δ ∧ d w < (ρ : ℝ)}
  have hA : MeasurableSet A :=
    (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const).measurableSet.inter
      (isOpen_lt hd continuous_const).measurableSet
  let i := fun w : T × M => ((w.1 : ℝ),w.2)
  have hi : MeasurableEmbedding i :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).prodMap MeasurableEmbedding.id
  have he : {w : ℝ × M | (w.2,w.1) ∈ kernelParabolicBall hK z ρ} = i '' A := by
    apply Set.ext
    intro w
    constructor
    · rintro ⟨hb,hxb,hy,hyb,hplus,hcost⟩
      refine ⟨(⟨w.1,hy,hyb⟩,w.2),⟨hplus,?_⟩,rfl⟩
      exact hcost
    · rintro ⟨v,⟨hplus,hcost⟩,rfl⟩
      exact ⟨hbase',hzb,v.1.property.1,v.1.property.2,hplus,hcost⟩
  rw [he]
  exact hi.measurableSet_image.mpr hA

/-- Native P-star conventions agree at every supplied center and slice. -/
theorem closedPast_ball_slice_eq_transport
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel G a b K) (P : SlabPoint M a b) (ρ : ℝ≥0) (T : Icc a b) :
    {y | (y,(T:ℝ)) ∈ kernelParabolicBall hK (P.1,(P.2:ℝ)) ρ} =
      {y | (y,T) ∈ transportNeighborhood G K hK P (ρ:ℝ) ((ρ:ℝ)^2) ((ρ:ℝ)^2)} := by
  ext y
  constructor
  · rintro ⟨hbase,_,hy,_,hplus,hcost⟩
    refine ⟨?_,sub_le_self _ (sq_nonneg _),?_,?_,?_⟩
    · simpa only [NNReal.coe_pow] using hbase
    · simpa only [NNReal.coe_pow] using hy
    · simpa only [NNReal.coe_pow] using hplus
    · simpa only [distanceAt,conjugateKernelDistance,NNReal.coe_pow] using hcost
  · rintro ⟨hbase,_,hy,hplus,hcost⟩
    refine ⟨?_,P.2.property.2,?_,T.property.2,?_,?_⟩
    · simpa only [NNReal.coe_pow] using hbase
    · simpa only [NNReal.coe_pow] using hy
    · simpa only [NNReal.coe_pow] using hplus
    · simpa only [distanceAt,conjugateKernelDistance,NNReal.coe_pow] using hcost

/-- Actual small-ball slice volumes use only their own two-radius past buffer.
No entropy lower bound at their moving centers is assumed. -/
theorem closedPast_ball_slice_volume_le
    (hdim : Module.finrank ℝ E = 4)
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b : ℝ} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (P : SlabPoint M a b) (ρ : ℝ≥0) (hρ : 0 < (ρ : ℝ))
    (hbuffer : a ≤ (P.2 : ℝ) - 2 * (ρ : ℝ) ^ 2) (T : Icc a b) :
    riemannianVolumeMeasure 𝓘(ℝ, E) M (S.base.metric T)
      {y | (y,(T:ℝ)) ∈ kernelParabolicBall hK (P.1,(P.2:ℝ)) ρ} ≤
        ENNReal.ofReal (closedPastCoarseVolumeConstant*(ρ:ℝ)^4) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hflow' : Ioo a (P.2:ℝ) ⊆ D.regular := fun t ht =>
    hflow ⟨ht.1,ht.2.trans_le P.2.property.2⟩
  have hcarrier' : Icc a (P.2:ℝ) ⊆ D.carrier :=
    (Icc_subset_Icc le_rfl P.2.property.2).trans hcarrier
  have hN := pointedNashEntropy_nonpos S hS hK hg P.2.property.2 hflow' hcarrier'
    (show (ρ:ℝ)^2 ∈ Ioc (0:ℝ) ((P.2:ℝ)-a) from
      ⟨sq_pos_of_pos hρ,by nlinarith [sq_nonneg (ρ:ℝ)]⟩) P.1
  have hv := volume_transportNeighborhood_slice_le_entropy_of_pos_past S hS hK hg
    hflow hcarrier P (r := (ρ:ℝ)) (A := 1) (Tminus := 1) (Tplus := 1) (α := 1)
    hρ zero_le_one zero_lt_one zero_lt_one (by nlinarith [hbuffer])
    (by omega : 0 < Module.finrank ℝ E) T
  simp only [one_mul] at hv
  have hs := closedPast_ball_slice_eq_transport hK P ρ T
  change {y | (y,(T : ℝ)) ∈ kernelParabolicBall hK (P.1,(P.2 : ℝ)) ρ} =
    {y | (y,T) ∈ transportNeighborhood S.family.metric K hK P (ρ : ℝ)
      ((ρ : ℝ)^2) ((ρ : ℝ)^2)} at hs
  rw [← hs] at hv
  have he : Real.exp (pointedNashEntropy S.base.metric K ((P.2:ℝ)-(ρ:ℝ)^2)
      P.2 P.1) ≤ 1 := Real.exp_le_one_iff.mpr hN
  rw [hdim] at hv
  have hv' := hv.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he closedPastCoarseVolumeConstant_pos.le)
      (pow_nonneg ρ.coe_nonneg 4))
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (mul_nonneg closedPastCoarseVolumeConstant_pos.le (pow_nonneg ρ.coe_nonneg 4))).2
  simp only [mul_one] at hv'
  change (riemannianVolumeMeasure 𝓘(ℝ, E) M (S.base.metric T)
    {y | (y,(T : ℝ)) ∈ kernelParabolicBall hK (P.1,(P.2 : ℝ)) ρ}).toReal ≤
      closedPastCoarseVolumeConstant * (ρ : ℝ)^4 at hv'
  exact hv' 

end RicciFlow.VolumeDichotomy
