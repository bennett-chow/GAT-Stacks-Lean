/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSupportedIntrinsicTests
import RicciFlow.VolumeDichotomy.ClosedSliceDistanceFromHeatTests

/-! # Recovering the intrinsic distance of an open regular slice from heat comparisons

A finite ambient distance also rules out different intrinsic components. Thus
the argument applies before knowing whether the regular slice is connected.
-/
noncomputable section
open Set Filter Function MeasureTheory Topology DifferentialGeometry
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Operator Bamler
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace RicciFlow.VolumeDichotomy
universe u

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- Smooth observations supported in intrinsic balls suffice to bound the full
extended distance. Both the error of approximation and the slope loss tend to zero. -/
theorem closedSlice_intrinsic_distance_le_of_supported_observations
    (g : SmoothRiemannianMetric I M) {X : Type*} [MetricSpace X] (e : M → X) (p y : M)
    (compare : ∀ (R : ℝ≥0) (δ : ℝ), 0 < δ → ∀ v : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ v →
      (∃ B : ℝ, ∀ x, |v x| ≤ B) → (∀ x, (R : ℝ≥0∞) ≤ riemannianEDistOf g p x → v x = 0) →
      (∀ x, Real.sqrt (normGradSqFun g v x) ≤ 1 + δ) →
      |v p - v y| ≤ (1 + δ) * dist (e p) (e y)) :
    riemannianEDistOf g p y ≤ edist (e p) (e y) := by
  by_contra! gap
  obtain ⟨R,above,below⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp gap
  let d := dist (e p) (e y)
  have hd : 0 ≤ d := dist_nonneg
  have hR : d < (R : ℝ) := by
    rw [edist_nndist, ENNReal.coe_lt_coe] at above
    exact above
  let δ := ((R : ℝ) - d) / (2 * (d + 1))
  have hδ : 0 < δ := div_pos (sub_pos.mpr hR) (by positivity)
  have gapEq : δ * (2 * (d + 1)) = (R : ℝ) - d := by
    exact div_mul_cancel₀ _ (by positivity : 2 * (d + 1) ≠ 0)
  let f (x : M) := (R : ℝ) - (min (R : ℝ≥0∞) (riemannianEDistOf g p x)).toReal
  obtain ⟨v,sv,near,zero,slope⟩ := closedSlice_exists_supported_smooth_distance_test g p R hδ hδ
  have bound (x : M) : |v x| ≤ (R : ℝ) + δ := by
    have pos : 0 ≤ f x := sub_nonneg.mpr ((ENNReal.toReal_mono ENNReal.coe_ne_top
      (min_le_left (R : ℝ≥0∞) (riemannianEDistOf g p x))).trans_eq (ENNReal.coe_toReal R))
    have cap : f x ≤ R := sub_le_self _ ENNReal.toReal_nonneg
    have approx : |v x - f x| ≤ δ := near x
    rw [abs_le] at approx ⊢
    constructor <;> linarith [R.coe_nonneg]
  have boundAt := compare R δ hδ v sv ⟨_,bound⟩ zero slope
  have atBase : |v p - (R : ℝ)| ≤ δ := by simpa [riemannianEDistOf_self] using near p
  rw [zero y below.le,sub_zero,abs_le] at boundAt
  nlinarith [(abs_le.mp atBase).1, mul_pos hδ (show 0 < d + 1 by linarith)]

/-- On an actual future-continuous slice, the intrinsic metric bound follows
from heat comparison for the zero extensions of the bounded smooth tests. -/
theorem closedSlice_intrinsic_distance_le_of_later_kernel_comparison
    (g : SmoothRiemannianMetric I M) {J : Set ℝ} (F : MetricFlow.{u} J) {H₀ : ℝ≥0}
    (conc : F.IsHConcentrated H₀) (s T : J) (hsT : s < T) (future : F.IsFutureContinuousAt s)
    (t : ℕ → J) (lower : ∀ n, s ≤ t n) (upper : ∀ n, t n ≤ T)
    (time : Tendsto (fun n => (t n : ℝ)) atTop (𝓝 (s : ℝ))) (w : F.Slice T)
    (e : M → F.Slice s) (he : IsOpenEmbedding e) (p y : M)
    (hp : e p ∈ F.sliceSupport s) (hy : e y ∈ F.sliceSupport s)
    (later : ∀ (R : ℝ≥0) (δ : ℝ), 0 < δ → ∀ v : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ v →
      (∃ B : ℝ, ∀ x, |v x| ≤ B) → (∀ x, (R : ℝ≥0∞) ≤ riemannianEDistOf g p x → v x = 0) →
      (∀ x, Real.sqrt (normGradSqFun g v x) ≤ 1 + δ) →
      let f := e.extend (fun z => v z / (1 + δ)) (fun _ => 0)
      ∀ᶠ n in atTop, ∀ a b : F.Slice (t n),
        |(∫ z, f z ∂F.kernel s (t n) (lower n) a) - ∫ z, f z ∂F.kernel s (t n) (lower n) b| ≤
          dist a b) : riemannianEDistOf g p y ≤ edist (e p) (e y) := by
  apply closedSlice_intrinsic_distance_le_of_supported_observations g e p y
  intro R δ hδ v sv bounded supp slope
  let H (z : M) := v z / (1 + δ)
  let f := e.extend H (fun _ => 0)
  have eqn (z : M) : f (e z) = H z := he.injective.extend_apply _ _ z
  have continuous : Continuous H := sv.continuous.div_const _
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  have meas : Measurable f := he.measurableEmbedding.measurable_extend continuous.measurable
    measurable_const
  have cont (z : M) : ContinuousAt f (e z) := by
    apply he.continuousAt_iff.mp
    simpa only [show f ∘ e = H from funext eqn] using (continuous.continuousAt (x := z))
  obtain ⟨B,bnd⟩ := bounded
  have pos : 0 < 1 + δ := by linarith
  have bound (x : F.Slice s) : |f x| ≤ B / (1 + δ) := by
    by_cases hx : x ∈ range e
    · obtain ⟨z,rfl⟩ := hx
      rw [eqn,show |H z| = |v z| / (1 + δ) by
      change |v z / (1 + δ)| = _
      rw [abs_div, abs_of_pos pos]]
      exact div_le_div_of_nonneg_right (bnd z) pos.le
    · rw [show f x = 0 from extend_apply' _ _ _ hx,abs_zero]
      exact div_nonneg ((abs_nonneg _).trans (bnd p)) pos.le
  have est := closedSlice_distance_bound_of_later_heat_tests F conc s T hsT future t lower upper
    time w f meas _ bound (e p) (e y) hp hy (cont p) (cont y)
    (later R δ hδ v sv ⟨B,bnd⟩ supp slope)
  rw [eqn,eqn,show H p - H y = (v p - v y) / (1 + δ) from (sub_div ..).symm,
    abs_div, abs_of_pos pos] at est
  exact ((div_le_iff₀ pos).mp est).trans_eq (mul_comm _ _)

end RicciFlow.VolumeDichotomy
