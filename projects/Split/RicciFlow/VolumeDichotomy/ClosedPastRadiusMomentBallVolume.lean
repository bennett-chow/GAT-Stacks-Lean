/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPastRadiusMomentBalls

/-! # Genuine small P-star balls have their own sixth-power spacetime volume -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Transport
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The portion of an actual small P-star ball seen by the original past band. -/
def closedPastClippedKernelBall {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {K : KernelFunction M} (R : ℝ≥0)
    (hK : IsEvolvingHeatKernel G (-2 * (R : ℝ) ^ 2) 0 K) (z : M × ℝ) (ρ : ℝ≥0) : Set (ℝ × M) :=
  {w | w.1 ∈ Icc (-(R : ℝ) ^ 2) 0 ∧ (w.2, w.1) ∈ kernelParabolicBall hK z ρ}

/-- A half-scale ball centered in the original past band has its own buffer
inside the original 2R² history. The actual time support gives the sixth power;
integrating the slice bound over the whole R² band would lose two powers. -/
theorem closedPast_clipped_ball_volume_le
    (hdim : Module.finrank ℝ E = 4)
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) (hS : IsSolutionOn S)
    {K : KernelFunction M} (R : ℝ≥0)
    (hK : IsEvolvingHeatKernel S.base.metric (-2 * (R : ℝ) ^ 2) 0 K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric (-2 * (R : ℝ) ^ 2) 0)
    (hflow : Ioo (-2 * (R : ℝ) ^ 2) 0 ⊆ D.regular)
    (hcarrier : Icc (-2 * (R : ℝ) ^ 2) 0 ⊆ D.carrier)
    (z : M × ℝ) (hz : z.2 ∈ Icc (-(R : ℝ) ^ 2) 0)
    (ρ : ℝ≥0) (hρ : 0 < (ρ : ℝ)) (hsmall : (ρ : ℝ) ≤ (R : ℝ) / 2) :
    riemannianSpacetimeMeasure (S.base.metric 0) S.base.metric (-(R : ℝ) ^ 2) 0
      (closedPastClippedKernelBall R hK z ρ) ≤
        ENNReal.ofReal (2 * closedPastCoarseVolumeConstant * (ρ : ℝ) ^ 6) := by
  let U := closedPastClippedKernelBall R hK z ρ
  let B := {w : ℝ × M | (w.2, w.1) ∈ kernelParabolicBall hK z ρ}
  let J := Icc (z.2 - (ρ : ℝ) ^ 2) (z.2 + (ρ : ℝ) ^ 2)
  have hbuffer : -2 * (R : ℝ) ^ 2 ≤ z.2 - 2 * (ρ : ℝ) ^ 2 := by
    have hh := pow_le_pow_left₀ ρ.coe_nonneg hsmall 2
    nlinarith [hz.1]
  have hbase : -2 * (R : ℝ) ^ 2 ≤ z.2 - (ρ : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (ρ : ℝ)]
  have hB : MeasurableSet B := closedPast_measurable_ball_timeFirst hK z ρ hbase hz.2
  have hU : MeasurableSet U :=
    (measurableSet_Icc.preimage measurable_fst).inter hB
  let F := U.indicator (fun _ => (1 : ENNReal))
  have hF : Measurable F := measurable_const.indicator hU
  have hab : -(R : ℝ) ^ 2 ≤ 0 := neg_nonpos.mpr (sq_nonneg _)
  have hg' : MetricFamilyLocallySmoothOn S.base.metric (-(R : ℝ) ^ 2) 0 :=
    hg.mono (by nlinarith [sq_nonneg (R : ℝ)]) le_rfl
  have hton := closedPast_lintegral_spacetime_of_locallySmooth
    (S.base.metric 0) S.base.metric hab hg' F hF
  let P : SlabPoint M (-2 * (R : ℝ) ^ 2) 0 :=
    (z.1, ⟨z.2, by constructor <;> nlinarith [hz.1, hz.2, sq_nonneg (R : ℝ)]⟩)
  have hinner (t : ℝ) (ht : t ∈ Icc (-(R : ℝ) ^ 2) 0) :
      (∫⁻ x, F (t, x) ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (S.base.metric t)) ≤
        J.indicator (fun _ => ENNReal.ofReal (closedPastCoarseVolumeConstant * (ρ : ℝ) ^ 4)) t := by
    have hslice : MeasurableSet {x : M | (x, t) ∈ kernelParabolicBall hK z ρ} :=
      hB.preimage (measurable_const.prodMk measurable_id)
    have hid : (∫⁻ x, F (t, x) ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (S.base.metric t)) =
        riemannianVolumeMeasure 𝓘(ℝ, E) M (S.base.metric t)
          {x | (x, t) ∈ kernelParabolicBall hK z ρ} := by
      rw [← lintegral_indicator_one hslice]
      apply lintegral_congr
      intro x
      by_cases hx : (x, t) ∈ kernelParabolicBall hK z ρ
      · simp [F, U, closedPastClippedKernelBall, ht.1, ht.2, hx]
      · simp [F, U, closedPastClippedKernelBall, ht.1, ht.2, hx]
    rw [hid]
    by_cases htJ : t ∈ J
    · rw [indicator_of_mem htJ]
      let T : Icc (-2 * (R : ℝ) ^ 2) 0 :=
        ⟨t, by constructor <;> nlinarith [ht.1, ht.2, sq_nonneg (R : ℝ)]⟩
      exact closedPast_ball_slice_volume_le hdim S hS hK hg hflow hcarrier P ρ hρ hbuffer T
    · rw [indicator_of_notMem htJ]
      have hempty : {x : M | (x, t) ∈ kernelParabolicBall hK z ρ} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        rcases hx with ⟨_, _, hlo, _, hhi, _⟩
        exact htJ ⟨by simpa only [NNReal.coe_pow] using hlo,
          by simpa only [NNReal.coe_pow] using hhi⟩
      simp only [hempty, measure_empty, le_refl]
  change (∫⁻ w, U.indicator 1 w ∂riemannianSpacetimeMeasure
    (S.base.metric 0) S.base.metric (-(R : ℝ) ^ 2) 0) = _ at hton
  rw [lintegral_indicator_one hU] at hton
  change riemannianSpacetimeMeasure (S.base.metric 0) S.base.metric (-(R : ℝ) ^ 2) 0 U ≤ _
  rw [hton]
  calc
    _ ≤ ∫⁻ t in Icc (-(R : ℝ) ^ 2) 0,
        J.indicator (fun _ => ENNReal.ofReal (closedPastCoarseVolumeConstant * (ρ : ℝ) ^ 4)) t :=
      setLIntegral_mono' measurableSet_Icc hinner
    _ ≤ ∫⁻ t, J.indicator
        (fun _ => ENNReal.ofReal (closedPastCoarseVolumeConstant * (ρ : ℝ) ^ 4)) t :=
      setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (closedPastCoarseVolumeConstant * (ρ : ℝ) ^ 4) * volume J := by
      rw [lintegral_indicator measurableSet_Icc, lintegral_const, Measure.restrict_apply_univ]
    _ = ENNReal.ofReal (2 * closedPastCoarseVolumeConstant * (ρ : ℝ) ^ 6) := by
      rw [Real.volume_Icc]
      rw [← ENNReal.ofReal_mul
        (mul_nonneg closedPastCoarseVolumeConstant_pos.le (pow_nonneg ρ.coe_nonneg 4))]
      congr 1
      ring

end RicciFlow.VolumeDichotomy
