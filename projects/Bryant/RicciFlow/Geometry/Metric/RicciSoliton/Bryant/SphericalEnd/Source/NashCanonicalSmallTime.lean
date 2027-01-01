/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashCanonicalTestRow
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashTwoTestTransfer

/-! # Near-Euclidean intrinsic heat-potential tests at every smooth steady pole -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.Soliton DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Integral.Measure Bamler.MetricFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Topology Manifold ContDiff ENNReal
namespace BryantBlueprint.SmoothCylindricalModel
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
    (H : SmoothCylindricalModel g f) {S : ClosedFlowSource.{u}}
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))} (hB : IsFiniteTimeBlowupPair S.flow P)
    (hdom : Iio (0 : ℝ) ⊆ P.times) (e : SliceCoordinates M (P.flow.restrict hdom))
    (he : IsGeometricPresentation e (fun _ => riemannianEDistOf g) (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))
local notation "G" => canonicalMetricFamily g (-f) 0 H.complete H.steady
local notation "Φ" => canonicalFlowDiffeomorph g (-f) 0 H.complete H.steady

private local instance : MeasurableSpace (Euc 4) := borel (Euc 4)
private local instance : BorelSpace (Euc 4) := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

include H hB he in
/-- Every bounded nonnegative potential test passes each threshold strictly below
its Euclidean Gaussian mean at all sufficiently small past gaps, in the actual
metric-flow transition law and its actual intrinsic pointwise heat kernel. -/
theorem eventually_intrinsic_test_gt_gaussian_threshold
    (x : P.flow.SpaceTime) (ψ : BoundedPotentialTest)
    (hψ : ψ.threshold < ∫ v : Euc 4, ψ.test (‖v‖ ^ 2 / 4) ∂euclideanHeatProbability (Euc 4)) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ hs : (x.time : ℝ)-τ ∈ P.times, ∀ hτ : 0 < τ,
      let s : P.times := ⟨(x.time : ℝ)-τ,hs⟩
      let u := fun y : P.flow.Slice s => P.flow.regularPartHeatKernel x ⟨s,y⟩
      ψ.threshold < ∫ y, ψ.test (perelmanPotential 4 τ u y)
        ∂P.flow.kernel s x.time (sub_le_self _ hτ.le) x.point := by
  let : ConnectedSpace M := H.connected
  let T : ℝ := x.time
  let t : Iio (0 : ℝ) := ⟨T,P.subset x.time.property⟩
  let p := (Φ t).symm ((e t).symm x.point)
  let a := T-1
  have ha : a < T := sub_lt_self _ zero_lt_one
  obtain ⟨K,hK,hlead⟩ := H.exists_canonical_leading_gaussian e he ha t.property
  have hc (r : ℝ) : RiemannianMetricComplete (G r) := by
    rw [steady_canonical_metric_pullback]
    exact RiemannianMetricComplete.pullbackCross _ _ H.complete
  let : NeZero (Module.finrank ℝ (Euc 4)) := ⟨by simp⟩
  have ha' : a-1 < T := (sub_lt_self a zero_lt_one).trans ha
  have hgauss := eventually_potential_test_gt_of_leading_gaussian
    H.locallySmoothOn_steady_canonical hc ha' (le_of_lt (lt_add_one T)) hK p (fun R hR => ?_) ψ hψ
  · have h1 : Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [hgauss,h1] with τ hh hτ1
    intro hs hτ s u
    have hsx : s < x.time := sub_lt_self _ hτ
    have hs' : a-1 ≤ s := by
      change T-1-1 ≤ T-τ
      change τ < 1 at hτ1
      linarith
    have hrow := H.intrinsic_test_eq_canonical_integral hB hdom e he hK x s hsx hs'
      (lt_add_one T) ψ
    have ht : (x.time : ℝ)-(s : ℝ) = τ := by dsimp only [s]; ring
    simp only [ht] at hrow
    rw [hrow]
    change ψ.threshold < ∫ y, K p T y (T-τ) *
      ψ.test (perelmanPotential 4 τ (fun z => K p T z (T-τ)) y)
        ∂riemannianVolumeMeasure I₄ M (G (T-τ))
    change ψ.threshold < ∫ y, K p T y (T-τ) *
      ψ.test (perelmanPotential (Module.finrank ℝ (Euc 4)) τ (fun z => K p T z (T-τ)) y)
        ∂riemannianVolumeMeasure I₄ M (G (T-τ)) at hh
    simpa only [finrank_euclideanSpace_fin] using hh
  · simpa only [nhdsWithin_Ioc_eq_nhdsGT (sub_pos.mpr ha),
      nhdsWithin_Ioc_eq_nhdsGT (sub_pos.mpr ha')] using
      hlead T ⟨ha,le_rfl⟩ p R hR

include H hB he in
/-- Two calibrated tests pass at every sufficiently small scale at the pole of the
given smooth steady model. Passing their same thresholds on square-integrable
approximations with variance at most V forces the prescribed near-Euclidean mean. -/
theorem exists_intrinsic_two_test_window (x : P.flow.SpaceTime)
    (V : ℝ) {q : ℝ} (hq₀ : 0 ≤ q) (hq : q < 2) :
    ∃ A B : BoundedPotentialTest, DetectMeanBound.{v} A B V q ∧
      ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ hs : (x.time : ℝ)-τ ∈ P.times, ∀ hτ : 0 < τ,
        let s : P.times := ⟨(x.time : ℝ)-τ,hs⟩
        let u := fun y : P.flow.Slice s => P.flow.regularPartHeatKernel x ⟨s,y⟩
        let μ := P.flow.kernel s x.time (sub_le_self _ hτ.le) x.point
        let w := perelmanPotential 4 τ u
        A.threshold < (∫ y, A.test (w y) ∂μ) ∧ B.threshold < ∫ y, B.test (w y) ∂μ := by
  obtain ⟨hi,heq⟩ := euclideanHeatProbability_mean_potential (E := Euc 4)
  have hv : q < ∫ v : Euc 4, ‖v‖^2/4 ∂euclideanHeatProbability (Euc 4) := by
    rw [heq,finrank_euclideanSpace_fin]
    norm_num
    exact hq
  obtain ⟨A,B,hA,hB',hA',hB'',hforce⟩ := exists_two_bounded_potential_tests.{0,v}
    (euclideanHeatProbability (Euc 4)) (fun v => ‖v‖^2/4) hi V hv
  refine ⟨A,B,⟨hA,hB' hq₀,hforce⟩,?_⟩
  filter_upwards [H.eventually_intrinsic_test_gt_gaussian_threshold hB hdom e he x A hA',
    H.eventually_intrinsic_test_gt_gaussian_threshold hB hdom e he x B hB''] with τ ha hb
  exact fun hs hτ => ⟨ha hs hτ,hb hs hτ⟩

end BryantBlueprint.SmoothCylindricalModel
