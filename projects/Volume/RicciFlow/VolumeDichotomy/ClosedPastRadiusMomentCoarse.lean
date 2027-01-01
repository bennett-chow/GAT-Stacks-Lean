/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPastRadiusMomentRegion
import RicciFlow.VolumeDichotomy.ClosedPastRadiusMomentSpacetime
import RicciFlow.Bamler.Volume.TransportSliceVolume
import RicciFlow.Bamler.Entropy.Signs

/-! # Geometric coarse volume of the actual closed past P-star ball

Bamler I arXiv:2008.07093v3, Theorem9.8 / Thm_parab_time_slice_vol,
with A=Tminus=Tplus=alpha=1, uses exactly the original2r² history.
The actual-Ricci theorem and nonpositivity of pointed Nash entropy prove
the coarse dimension-four volume constant; no volume estimate is assumed.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Volume RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy

def closedPastCoarseVolumeConstant : ℝ := transportSliceVolumeConstant 4 1 1 1 1

theorem closedPastCoarseVolumeConstant_pos : 0 < closedPastCoarseVolumeConstant :=
  zero_lt_one.trans (one_lt_transportSliceVolumeConstant 4 1 1 1 zero_lt_one)

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (q : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    IsFiniteMeasure (riemannianVolumeMeasure 𝓘(ℝ, E) M q) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace q

/-- The two native P-star conventions give the same literal spatial slice. -/
theorem closedPast_slice_eq_transportNeighborhood
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (K : KernelFunction M)
    (R : ℝ≥0) (p : M) (hK : IsEvolvingHeatKernel G (-2 * (R : ℝ) ^ 2) 0 K)
    {t : ℝ} (ht : t ∈ Icc (-(R : ℝ) ^ 2) 0) :
    let P : SlabPoint M (-2*(R:ℝ)^2) 0 := (p,⟨0,by constructor <;> nlinarith [sq_nonneg (R:ℝ)]⟩)
    let T : Icc (-2*(R:ℝ)^2) 0 := ⟨t,by constructor <;> nlinarith [ht.1,ht.2,sq_nonneg (R:ℝ)]⟩
    closedMomentParabolicSlice G K R p t =
      {y | (y,T) ∈ transportNeighborhood G K hK P (R:ℝ) ((R:ℝ)^2) ((R:ℝ)^2)} := by
  intro P T
  ext y
  constructor
  · rintro ⟨_,hbase,hxb,hy,hyb,hplus,hcost⟩
    refine ⟨?_,?_,?_,?_,?_⟩
    · simpa only [P, T, zero_sub,NNReal.coe_pow] using hbase
    · change 0-(R:ℝ)^2 ≤ 0
      nlinarith [sq_nonneg (R:ℝ)]
    · simpa only [P, T, zero_sub,NNReal.coe_pow] using hy
    · simpa only [P, T, zero_add,NNReal.coe_pow] using hplus
    · simpa only [distanceAt,conjugateKernelDistance,NNReal.coe_pow] using hcost
  · rintro ⟨hbase,hsp,hy,hplus,hcost⟩
    refine ⟨hK,?_,le_rfl,?_,ht.2,?_,?_⟩
    · simpa only [P, T, zero_sub,NNReal.coe_pow] using hbase
    · simpa only [P, T, zero_sub,NNReal.coe_pow] using hy
    · simpa only [P, T, zero_add,NNReal.coe_pow] using hplus
    · simpa only [distanceAt,conjugateKernelDistance,NNReal.coe_pow] using hcost

/-- Every actual past slice has a dimension-only ordinary-volume bound. -/
theorem closedPast_slice_volume_le
    (hdim : Module.finrank ℝ E = 4)
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) (hS : IsSolutionOn S)
    (K : KernelFunction M) (R : ℝ≥0) (hR : 0 < (R : ℝ)) (p : M)
    (hK : IsEvolvingHeatKernel S.base.metric (-2 * (R : ℝ) ^ 2) 0 K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric (-2 * (R : ℝ) ^ 2) 0)
    (hflow : Ioo (-2 * (R : ℝ) ^ 2) 0 ⊆ D.regular)
    (hcarrier : Icc (-2 * (R : ℝ) ^ 2) 0 ⊆ D.carrier)
    {t : ℝ} (ht : t ∈ Icc (-(R : ℝ) ^ 2) 0) :
    riemannianVolumeMeasure 𝓘(ℝ, E) M (S.base.metric t)
      (closedMomentParabolicSlice S.base.metric K R p t) ≤
        ENNReal.ofReal (closedPastCoarseVolumeConstant*(R:ℝ)^4) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let P : SlabPoint M (-2*(R:ℝ)^2) 0 :=
    (p,⟨0,by constructor <;> nlinarith [sq_nonneg (R:ℝ)]⟩)
  let T : Icc (-2*(R:ℝ)^2) 0 :=
    ⟨t,by constructor <;> nlinarith [ht.1,ht.2,sq_nonneg (R:ℝ)]⟩
  have hN := pointedNashEntropy_nonpos S hS hK hg (T := 0) le_rfl hflow hcarrier
    (show (R:ℝ)^2 ∈ Ioc (0:ℝ) (0-(-2*(R:ℝ)^2)) from
      ⟨sq_pos_of_pos hR,by nlinarith [sq_nonneg (R:ℝ)]⟩) p
  have hv := volume_transportNeighborhood_slice_le_entropy_of_pos_past S hS hK hg
    hflow hcarrier P (r := (R:ℝ)) (A := 1) (Tminus := 1) (Tplus := 1) (α := 1)
    hR zero_le_one zero_lt_one zero_lt_one (by dsimp [P]; nlinarith)
    (by omega : 0 < Module.finrank ℝ E) T
  simp only [one_mul] at hv
  change (riemannianVolumeMeasure 𝓘(ℝ, E) M (S.base.metric t)).real
      {y | (y,T) ∈ transportNeighborhood S.base.metric K hK P (R:ℝ) ((R:ℝ)^2) ((R:ℝ)^2)} ≤
      transportSliceVolumeConstant (Module.finrank ℝ E) 1 1 1 1 *
        Real.exp (pointedNashEntropy S.base.metric K (0-(R:ℝ)^2) 0 p) *
          (R:ℝ) ^ Module.finrank ℝ E at hv
  have hset := closedPast_slice_eq_transportNeighborhood S.base.metric K R p hK ht
  change closedMomentParabolicSlice S.base.metric K R p t =
    {y | (y,T) ∈ transportNeighborhood S.base.metric K hK P (R:ℝ) ((R:ℝ)^2) ((R:ℝ)^2)} at hset
  rw [← hset, zero_sub] at hv
  have he : Real.exp (pointedNashEntropy S.base.metric K (-(R:ℝ)^2) 0 p) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by simpa only [zero_sub] using! hN)
  rw [hdim] at hv
  have hv' : (riemannianVolumeMeasure 𝓘(ℝ, E) M (S.base.metric t)).real
      (closedMomentParabolicSlice S.base.metric K R p t) ≤
        closedPastCoarseVolumeConstant*(R:ℝ)^4 := by
    apply hv.trans
    change _ * Real.exp (pointedNashEntropy S.base.metric K (-(R:ℝ)^2) 0 p) * _ ≤ _
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
      closedPastCoarseVolumeConstant_pos.le) (pow_nonneg R.coe_nonneg 4)).trans_eq
        (by rw [mul_one])
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (mul_nonneg closedPastCoarseVolumeConstant_pos.le (pow_nonneg R.coe_nonneg 4))).2 hv'

end RicciFlow.VolumeDichotomy
