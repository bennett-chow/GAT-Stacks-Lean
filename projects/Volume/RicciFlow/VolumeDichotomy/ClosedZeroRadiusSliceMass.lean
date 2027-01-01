/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLimitSliceStarMass
import RicciFlow.VolumeDichotomy.RegularSliceTransitionMass
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Full slice mass of the positive original-radius locus

The dimension premise concerns the zero set of the very same radius used
for the cutoffs. Bamler III v2, Theorem `Thm_SS_dimension_bound_limit`,
parts (a) and (b), distinguishes this set from the intrinsic singular set.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry Bamler Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- A power bound for the zero locus of this radius, together with the
proved fixed-slice estimate on the closed presentation, gives positive radius
almost everywhere for the distinguished row and every later transition. -/
theorem ClosedNoncollapsedLimitPresentation.strictPast_ae_positive_radius
    {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h)
    {H : ℝ≥0} (hH : Q.flow.IsHConcentrated H)
    (R : (closedLimitStrictPast Q full).SpaceTime → ℝ≥0∞)
    (hzero : (closedLimitStrictPast Q full).starMinkowskiDim {z | R z = 0} ≤ 2)
    (s : Iio h) :
    let ι : Iio h ⊆ Q.times := by rw [full]; exact Iio_subset_Iic_self
    let F := Q.flow.restrict ι
    let μ := Q.conjugate.restrict Q.flow ι
    (∀ᵐ x ∂(μ.probability s : Measure (F.Slice s)), 0 < R ⟨s,x⟩) ∧
      ∀ t : Iio h, ∀ hst : s < t, ∀ y : F.Slice t,
        ∀ᵐ x ∂F.kernel s t hst.le y, 0 < R ⟨s,x⟩ := by
  intro ι F μ
  let r₀ : F.SpaceTime → ℝ≥0∞ := R
  let S := {z | r₀ z = 0}
  obtain ⟨C, hC, hball⟩ := P.strictPast_slice_star_mass hdim full hH s.2
  have hHaus : F.starHausdorffDim S < (4 : ℝ≥0) :=
    ((IsHConcentrated.restrict Q.flow hH ι).starHausdorffDim_le_starMinkowskiDim S).trans_lt
      (hzero.trans_lt (by norm_num))
  have hm := slice_measure_le_starHausdorffMeasure (F := F) (t := s)
    (μ.probability s : Measure (F.Slice s)) (d := 4) (by norm_num : (0 : ℝ≥0) < 1/2) hC hball S
  rw [starHausdorffMeasure_eq_zero_of_starHausdorffDim_lt hHaus, mul_zero] at hm
  have hpos : ∀ᵐ x ∂(μ.probability s : Measure (F.Slice s)), 0 < r₀ ⟨s,x⟩ := by
    rw [ae_iff]
    simpa only [not_lt, nonpos_iff_eq_zero] using! nonpos_iff_eq_zero.mp hm
  exact ⟨hpos, fun t hst y => (closedLine_kernel_absolutelyContinuous_distinguished
    F μ s t hst y).ae_le hpos⟩

/-- For each such actual row, radius cutoffs recover every integrable signed
test. Only the plateau on strictly positive radii enters the limit, including
at points of infinite radius. -/
theorem integral_radius_cutoffs_of_ae_positive {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (R : X → ℝ≥0∞) (hpos : ∀ᵐ x ∂μ, 0 < R x)
    (r : ℕ → ℝ≥0∞) (hr : Tendsto r atTop (𝓝 0)) (η : ℕ → X → ℝ)
    (hmeas : ∀ n, AEStronglyMeasurable (η n) μ) (hb : ∀ n x, η n x ∈ Icc 0 1)
    (hplateau : ∀ n x, r n < R x → η n x = 1) (f : X → ℝ) (hf : Integrable f μ) :
    Tendsto (fun n => ∫ x, η n x * f x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    (fun n => (hmeas n).mul hf.aestronglyMeasurable) hf.norm
  · intro n
    apply ae_of_all
    intro x
    change ‖η n x * f x‖ ≤ ‖f x‖
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hb n x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb n x).2
  · filter_upwards [hpos] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [hr.eventually (Iio_mem_nhds hx)] with n hn
    change f x = η n x * f x
    rw [hplateau n x hn, one_mul]

end RicciFlow.VolumeDichotomy
