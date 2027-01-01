/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Curvature.LocalNoncollapse
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.CompactBalls

/-! # Pointed smooth compactness from scalar noncollapse -/

noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.CheegerGromovCompactness
open Integral.Measure Geometry.Curvature Tensor0SBundle
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

/-- Eventual compact balls, local bounds for every curvature derivative, and
positive scalar noncollapse yield an actual complete connected pointed smooth
limit. Its convergence maps retain canonical pullback metric data and eventually
capture every fixed ball in the approximating spaces. -/
theorem exists_complete_pointed_limit_of_scalar_noncollapse
    (X : PointedRiemannianSeq.{u, uE, uH} I)
    (hcompact : ∀ R : ℝ, 0 < R →
      ∀ᶠ i in atTop, IsCompact (riemannianClosedBallOf (X.obj i).metric (X.obj i).basepoint R))
    (hjets : ∀ R : ℝ, 0 < R → ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ᶠ i in atTop, HasLocalCurvDerivBound (X.obj i) (X.obj i).basepoint R m B)
    {κ : ℝ} (hκ : 0 < κ)
    (hnoncollapse : ∀ i (p : (X.obj i).M) a, 0 < a →
      (∀ y ∈ riemannianBallOf (X.obj i).metric p a,
        metricScalarAt (X.obj i).metric y ≤ (a ^ 2)⁻¹) →
      ENNReal.ofReal (κ * a ^ Module.finrank ℝ E) ≤
        riemannianVolumeMeasure I (X.obj i).M (X.obj i).metric
          (riemannianBallOf (X.obj i).metric p a)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (P : PointedRiemannianManifold.{u, uE, uH} I)
        (F : PointedRiemannianConvergenceMaps X P φ) (C : MetricConvergenceData F),
        (∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i) ∧
        MetricComplete P ∧ ConnectedSpace P.M ∧
        ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
          riemannianClosedBallOf (X.obj (φ i)).metric (X.obj (φ i)).basepoint R ⊆ F.target i := by
  have hvol : ∀ r R : ℝ, 0 < r → r < R → ∀ C : ℝ, 0 ≤ C →
      ∃ a κ' : ℝ, 0 < a ∧ 0 < κ' ∧ r + a ≤ R ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
      ∀ᶠ i in atTop, ∀ x ∈ riemannianClosedBallOf (X.obj i).metric (X.obj i).basepoint r,
        ENNReal.ofReal (κ' * a ^ Module.finrank ℝ E) ≤
          riemannianVolumeMeasure I (X.obj i).M (X.obj i).metric
            (riemannianBallOf (X.obj i).metric x a) := by
    intro r R hr hrR C _hC
    obtain ⟨B, _hB, hb⟩ := hjets R (hr.trans hrR) 0
    have hcurv : ∀ᶠ i in atTop, ∀ y ∈
        riemannianBallOf (X.obj i).metric (X.obj i).basepoint R,
        Real.sqrt (normSq0S (X.obj i).metric y 4 (metricRm04At (X.obj i).metric y)) ≤ B := by
      filter_upwards [hb] with i hi y hy
      exact hi y hy.le
    obtain ⟨a, ha, hra, hac, hv⟩ :=
      X.exists_volume_scale_of_curvature_bound κ hnoncollapse hr.le hrR B hcurv C
    exact ⟨a, κ, ha, hκ, hra, hac, hv⟩
  obtain ⟨φ, hφ, P, F, C, hC, hPc, hPconn, hcapture⟩ :=
    exists_pointed_convergence_on_base_components_of_eventually_compact_balls X hcompact hjets hvol
  let U := fun i => connectedComponentOpen (I := I) (X.obj i).basepoint
  let hp := fun i => (mem_connectedComponent : (X.obj i).basepoint ∈ U i)
  exact ⟨φ, hφ, P, F.liftTargetOpen U hp, C, hC, hPc, hPconn, hcapture⟩

end DifferentialGeometry.CheegerGromovCompactness
