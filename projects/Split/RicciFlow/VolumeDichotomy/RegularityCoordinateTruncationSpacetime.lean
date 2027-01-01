/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityCoordinateTruncationIntegral

/-! # A bounded coordinate with arbitrarily small additional integrated unit error -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]

omit [I.Boundaryless] in
/-- On any finite spacetime measure supported in the test band, a literal heat
coordinate admits a bounded smooth value truncation whose actual integrated
heat-residual plus Gram error exceeds the original defect by arbitrarily little.
Only coordinate measurability and integrable gradient energy are used; neither
joint smoothness nor an L² bound on the coordinate is assumed. -/
theorem exists_regularityValueTruncation_integrated_error
    {A : Type*} [MeasurableSpace A] (time : A → ℝ)
    (G : ℝ → SmoothRiemannianMetric I M) (u : ℝ → M → ℝ)
    (J : Set ℝ) (hJ : UniqueDiffOn ℝ J)
    (hu : ∀ t ∈ J, ContMDiff I 𝓘(ℝ) ∞ (u t))
    (hheat : ∀ t ∈ J, ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (G t)) (G t) (u t) x) t)
    (μ : Measure (A × M)) [IsFiniteMeasure μ]
    (hband : ∀ᵐ z ∂μ, (time z.1) ∈ J)
    (hmeas : AEStronglyMeasurable (fun z : A × M => u (time z.1) z.2) μ)
    (henergy : Integrable (fun z : A × M => normGradSqFun (G (time z.1)) (u (time z.1)) z.2) μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℝ, 0 < m ∧
      (∀ t x, |regularityValueTruncation m (u t x)| ≤ m * (Real.pi / 2)) ∧
      let error := fun z : A × M =>
        |derivWithin (fun s => regularityValueTruncation m (u s z.2)) J (time z.1) -
          laplacian (LeviCivita (G (time z.1))) (G (time z.1))
            (fun x => regularityValueTruncation m (u (time z.1) x)) z.2| +
        |normGradSqFun (G (time z.1))
          (fun x => regularityValueTruncation m (u (time z.1) x)) z.2 - 1|
      Integrable error μ ∧
      (∫ z, error z ∂μ) ≤
        (∫ z : A × M, |normGradSqFun (G (time z.1)) (u (time z.1)) z.2 - 1| ∂μ) + ε := by
  let energy := fun z : A × M => normGradSqFun (G (time z.1)) (u (time z.1)) z.2
  have hdefect : Integrable (fun z => |energy z - 1|) μ :=
    (henergy.sub (integrable_const (1 : ℝ))).abs
  have hconv := integral_regularityValueTruncationLoss_tendsto_zero hmeas henergy
  obtain ⟨n, hn⟩ := (hconv.eventually (gt_mem_nhds hε)).exists
  let m : ℝ := (n : ℝ) + 1
  have hm : 0 < m := by positivity
  refine ⟨m, hm, fun t x => regularityValueTruncation_abs_le hm (u t x), ?_⟩
  intro error
  let loss := fun z : A × M => regularityValueTruncationLoss m (u (time z.1) z.2) * energy z
  have hloss : Integrable loss μ := regularityValueTruncationLoss_integrable hmeas henergy n
  have hbound : ∀ᵐ z ∂μ, error z ≤ |energy z - 1| + loss z := by
    filter_upwards [hband] with z hz
    exact regularityValueTruncation_error_le (G (time z.1)) (hu (time z.1) hz) (hheat (time z.1) hz)
      (hJ (time z.1) hz) hm z.2
  have heq : error =ᵐ[μ] fun z =>
      |regularityValueTruncationSecond m (u (time z.1) z.2)| * energy z +
        |(regularityValueTruncationSlope m (u (time z.1) z.2))^2 * energy z - 1| := by
    filter_upwards [hband] with z hz
    dsimp only [error]
    rw [regularityValueTruncation_heat_residual (G (time z.1))
      (hu (time z.1) hz) (hheat (time z.1) hz)
      (hJ (time z.1) hz) hm z.2,
      regularityValueTruncation_gradient (G (time z.1))
        ((hu (time z.1) hz).mdifferentiable (by simp) z.2) hm,
      abs_mul, abs_neg, abs_of_nonneg (normGradSqFun_nonneg (G (time z.1)) (u (time z.1)) z.2)]
  have hsecond := (regularityValueTruncationSecond_continuous m).comp_aestronglyMeasurable hmeas
  have hslope : AEStronglyMeasurable
      (fun z : A × M => regularityValueTruncationSlope m (u (time z.1) z.2)) μ :=
    (continuous_iff_continuousAt.mpr fun x =>
      (regularityValueTruncationSlope_hasDerivAt m x).continuousAt).comp_aestronglyMeasurable hmeas
  have herrmeas : AEStronglyMeasurable error μ :=
    (((continuous_abs.comp_aestronglyMeasurable hsecond).mul henergy.aestronglyMeasurable).add
      (continuous_abs.comp_aestronglyMeasurable
        (((hslope.pow 2).mul henergy.aestronglyMeasurable).sub
          aestronglyMeasurable_const))).congr heq.symm
  have herr : Integrable error μ := (hdefect.add hloss).mono' herrmeas (by
    filter_upwards [hbound] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ error z by dsimp [error]; positivity)]
    exact hz)
  refine ⟨herr, ?_⟩
  have hi := integral_mono_ae herr (hdefect.add hloss) hbound
  change (∫ z, error z ∂μ) ≤ ∫ z, |energy z - 1| + loss z ∂μ at hi
  rw [integral_add hdefect hloss] at hi
  exact hi.trans (add_le_add le_rfl (show (∫ z, loss z ∂μ) ≤ ε from hn.le))

omit [I.Boundaryless] in
/-- Separate time continuity and smooth spatial slices give measurability on
the time-band subtype. No joint smoothness or joint continuity is assumed. -/
theorem measurable_heat_coordinate_on_band [BorelSpace M]
    (G : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) (u : ℝ → M → ℝ)
    (hspace : ∀ t ∈ J, ContMDiff I 𝓘(ℝ) ∞ (u t))
    (hheat : ∀ t ∈ J, ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (G t)) (G t) (u t) x) t) :
    Measurable (fun z : J × M => u z.1.val z.2) := by
  change Measurable (Function.uncurry (fun (t : J) (x : M) => u t.val x))
  apply measurable_uncurry_of_continuous_of_measurable
  · intro x
    have hc : ContinuousOn (fun t => u t x) J :=
      fun t ht => (hheat t ht x).continuousAt.continuousWithinAt
    exact hc.comp_continuous continuous_subtype_val (fun t => t.property)
  · intro t
    exact (hspace t.val t.property).continuous.measurable

end RicciFlow.VolumeDichotomy
