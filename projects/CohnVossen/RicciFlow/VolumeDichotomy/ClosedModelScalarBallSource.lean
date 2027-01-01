/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSourceNashEntropy
import RicciFlow.Bamler.Volume.Noncollapse
import RicciFlow.VolumeDichotomy.ScalarBlowupFlow

/-! # Uniform scalar-ball volume on the actual closed source

Bamler I, arXiv:2008.07093v3, Theorem 6.1 (`Thm_NLC`), applied
with the one genuine interior kernel. The past-time restriction is essential:
this does not assert all-scale noncollapse of a compact time slice.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [SigmaCompactSpace N] [T2Space N] [ConnectedSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
namespace ClosedBlowupSource

/-- One coefficient works at every source center, time and admitted radius.
The reference time is fixed before all three quantifiers. -/
theorem exists_uniform_scalar_ball_volume (B : ClosedBlowupSource (E := E) (N := N))
    {a : ℝ} (ha : a ∈ Ioo 0 B.T) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (t r : ℝ), 0 < r → a ≤ t - r ^ 2 → t < B.T → ∀ x : N,
      (∀ y ∈ riemannianBallOf (B.flow.family.metric t) x r,
        metricScalarAt (B.flow.family.metric t) y ≤ (r⁻¹) ^ 2) →
      κ * r ^ Module.finrank ℝ E ≤
        (riemannianVolumeMeasure 𝓘(ℝ, E) N (B.flow.family.metric t)).real
          (riemannianBallOf (B.flow.family.metric t) x r) := by
  let : CompactSpace N := ⟨B.closed⟩
  obtain ⟨L,hL⟩ := B.interiorKernel_nash_lower ha
  refine ⟨noncollapseVolumeConstant (Module.finrank ℝ E) * Real.exp L,
    mul_pos (noncollapseVolumeConstant_pos _) (Real.exp_pos _), ?_⟩
  intro t r hr hpast ht x hR
  have hat : a < t := by nlinarith [sq_pos_of_pos hr]
  have hreg : Icc a t ⊆ Ioo 0 B.T := fun _ hs => ⟨ha.1.trans_le hs.1,hs.2.trans_lt ht⟩
  have hK := B.interiorKernel_spec a ha t ⟨ha.1.trans hat,ht⟩ hat.le
  have hgo := nativeRicciFlowOn_of_solutionOn_regular_subset B.flow B.isSolution hreg
  have hg := hgo.locallySmooth a ⟨le_rfl,hat.le⟩ t ⟨hat.le,le_rfl⟩ hat.le
  have hflow : Ioo a t ⊆ (RealTimeInterval.closedOpen 0 B.T B.T_pos).regular :=
    Ioo_subset_Icc_self.trans hreg
  have hcarrier : Icc a t ⊆ (RealTimeInterval.closedOpen 0 B.T B.T_pos).carrier :=
    hreg.trans Ioo_subset_Ico_self
  have hN := hL (t - r ^ 2) t hpast (by nlinarith [sq_pos_of_pos hr]) ht x
  have hv := volume_ball_ge_entropy_of_scalar_le B.flow B.isSolution hK hg hflow hcarrier
    hr hpast le_rfl (show 0 < Module.finrank ℝ E by rw [B.dimension]; norm_num) x hR
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hN)
      (noncollapseVolumeConstant_pos _).le) (pow_pos hr _).le).trans hv

omit [SigmaCompactSpace N] [ConnectedSpace N] in
/-- Every fixed comparison time and squared comparison radius is eventually
admitted on the physical source, after any fixed positive reference time.
In particular use `d = (r / 4) ^ 2` for the smaller chart comparison ball. -/
theorem eventually_scalar_ball_past (B : ClosedBlowupSource (E := E) (N := N))
    {a : ℝ} (ha : a < B.T) (t d : ℝ) :
    ∀ᶠ i in atTop, a ≤ B.time i + t / B.scale i - d / B.scale i := by
  have hc : Tendsto (fun i => (t - d) / B.scale i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop B.scale_limit
  have hlim : Tendsto (fun i => B.time i + (t - d) / B.scale i) atTop (𝓝 B.T) := by
    simpa using B.time_limit.add hc
  filter_upwards [hlim.eventually_const_lt ha] with i hi
  have heq : B.time i + t / B.scale i - d / B.scale i =
      B.time i + (t - d) / B.scale i := by ring
  rw [heq]
  exact hi.le
/-- On every fixed ancient comparison ball, all sufficiently late physical
source rows have the same positive volume coefficient, uniformly over centers.
The physical radius is exactly `r / sqrt(scale)`; the row threshold may depend
on the comparison time and radius. -/
theorem exists_eventual_rescaled_scalar_ball_volume
    (B : ClosedBlowupSource (E := E) (N := N)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (t r : ℝ), t ≤ 0 → 0 < r →
      ∀ᶠ i in atTop, ∀ x : N,
        let b := B.time i + t / B.scale i
        let ρ := r / Real.sqrt (B.scale i)
        (∀ y ∈ riemannianBallOf (B.flow.family.metric b) x ρ,
          metricScalarAt (B.flow.family.metric b) y ≤ (ρ⁻¹) ^ 2) →
        κ * ρ ^ Module.finrank ℝ E ≤
          (riemannianVolumeMeasure 𝓘(ℝ, E) N (B.flow.family.metric b)).real
            (riemannianBallOf (B.flow.family.metric b) x ρ) := by
  obtain ⟨κ,hκ,hv⟩ := B.exists_uniform_scalar_ball_volume
    (show B.T / 2 ∈ Ioo 0 B.T from ⟨half_pos B.T_pos,half_lt_self B.T_pos⟩)
  refine ⟨κ,hκ,?_⟩
  intro t r ht hr
  filter_upwards [B.eventually_scalar_ball_past (half_lt_self B.T_pos) t (r ^ 2)] with i hi
  intro x
  dsimp only
  have hρ : 0 < r / Real.sqrt (B.scale i) := div_pos hr (Real.sqrt_pos.mpr (B.scale_pos i))
  have hsquare : (r / Real.sqrt (B.scale i)) ^ 2 = r ^ 2 / B.scale i := by
    rw [div_pow,Real.sq_sqrt (B.scale_pos i).le]
  apply hv _ _ hρ
  · rwa [hsquare]
  · exact (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg ht
      (B.scale_pos i).le)).trans_lt (B.time_mem i).2
/-- The actual time-zero parabolic source slices satisfy the desired bound
at every fixed radius eventually, with one coefficient and all centers at once.
The quantifier order is intentionally radius before source-row threshold. -/
theorem exists_eventual_scaled_scalar_ball_volume
    (B : ClosedBlowupSource (E := E) (N := N)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ r : ℝ, 0 < r → ∀ᶠ i in atTop, ∀ x : N,
      let G := scaleMetric (B.scale i) (B.scale_pos i) (B.flow.family.metric (B.time i))
      (∀ y ∈ riemannianBallOf G x r, metricScalarAt G y ≤ (r⁻¹) ^ 2) →
      ENNReal.ofReal (κ * r ^ Module.finrank ℝ E) ≤
        riemannianVolumeMeasure 𝓘(ℝ, E) N G (riemannianBallOf G x r) := by
  obtain ⟨κ,hκ,hv⟩ := B.exists_eventual_rescaled_scalar_ball_volume
  refine ⟨κ,hκ,?_⟩
  intro r hr
  filter_upwards [hv 0 r le_rfl hr] with i hi
  intro x
  dsimp only
  intro hscalar
  let Q := B.scale i
  have hQ : 0 < Q := B.scale_pos i
  let ρ := r / Real.sqrt Q
  have hs := Real.sqrt_pos.mpr hQ
  have hr' : Real.sqrt Q * ρ = r := by dsimp [ρ]; field_simp
  have hb : riemannianBallOf (scaleMetric Q hQ (B.flow.family.metric (B.time i))) x r =
      riemannianBallOf (B.flow.family.metric (B.time i)) x ρ := by
    rw [← hr',riemannianBallOf_scaleMetric]
  have hphysical : ∀ y ∈ riemannianBallOf (B.flow.family.metric (B.time i)) x ρ,
      metricScalarAt (B.flow.family.metric (B.time i)) y ≤ (ρ⁻¹) ^ 2 := by
    intro y hy
    have hy' := hscalar y (hb.symm ▸ hy)
    rw [metricScalarAt_scaleMetric] at hy'
    have hi' : metricScalarAt (B.flow.family.metric (B.time i)) y ≤ Q * (r⁻¹) ^ 2 := by
      calc
        _ = Q * (Q⁻¹ * metricScalarAt (B.flow.family.metric (B.time i)) y) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hy' hQ.le
    convert hi' using 1
    simp [ρ,div_eq_mul_inv,mul_pow,Real.sq_sqrt hQ.le]
  have hreal := hi x
  simp only [zero_div,add_zero] at hreal
  have hlow : ENNReal.ofReal (κ * ρ ^ Module.finrank ℝ E) ≤
      riemannianVolumeMeasure 𝓘(ℝ, E) N (B.flow.family.metric (B.time i))
        (riemannianBallOf (B.flow.family.metric (B.time i)) x ρ) :=
    ENNReal.ofReal_le_of_le_toReal (hreal hphysical)
  change ENNReal.ofReal (κ * r ^ Module.finrank ℝ E) ≤
    riemannianVolumeMeasure 𝓘(ℝ, E) N (scaleMetric Q hQ (B.flow.family.metric (B.time i))) _
  rw [hb,volume_scale_apply]
  calc
    ENNReal.ofReal (κ * r ^ Module.finrank ℝ E) =
        ENNReal.ofReal (Real.sqrt Q) ^ Module.finrank ℝ E *
          ENNReal.ofReal (κ * ρ ^ Module.finrank ℝ E) := by
      rw [← ENNReal.ofReal_pow hs.le,← ENNReal.ofReal_mul (pow_nonneg hs.le _),← hr',mul_pow]
      ring_nf
    _ ≤ _ := mul_le_mul_right hlow _
end ClosedBlowupSource
end RicciFlow.VolumeDichotomy
