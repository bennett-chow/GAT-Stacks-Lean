/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciFlow.SingularitySolitonLimits
import CheegerColdingNaber.Geometry.RicciLimit.Ends

/-! One-ended complete Ricci-flat second blowups retain the original CFSZ maps. -/
noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness.SmoothAncientBlowup
open Set Filter PDE.RicciFlow PDE.RicciFlow.Soliton
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open Integral.Measure Tensor0SBundle
open scoped _root_.Manifold ContDiff _root_.Topology
universe uM uE' uH'
variable {E : Type uE'} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH'} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T3Space M] [CompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
  {Tmax : ℝ} {hTmax : 0 < Tmax}
  {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 Tmax hTmax)}
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

open DifferentialGeometry.Geometry.Topology

/-- The actual second blowup has one end, with all original normalized
metrics, convergence maps, nonflatness and volume growth retained. -/
theorem steady_exists_one_ended_ricci_flat_blowup
    (B : SmoothAncientBlowup hTmax S) (hdim : Module.finrank ℝ E = 4)
    (f : C^∞⟮I, B.limit.M; ℝ⟯) (hsol : gradientRicciSoliton B.limit.metric f 0)
    (hunbounded : ¬ ∃ C : ℝ, ∀ x : B.limit.M,
      Real.sqrt (normSq0S B.limit.metric x 4 (metricRm04 B.limit.metric x)) ≤ C) :
    let g := B.limit.metric
    let Q : B.limit.M → ℝ := fun z => Real.sqrt (normSq0S g z 4 (metricRm04 g z))
    ∃ κ : ℝ, 0 < κ ∧ ∃ (x : ℕ → B.limit.M) (hx : ∀ n, 0 < Q (x n)),
      Pairwise (fun i j => 3 < (riemannianEDistOf g (x i) (x j)).toReal) ∧
      Tendsto (fun n => Q (x n)) atTop atTop ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (P : PointedRiemannianManifold.{uM, uE', uH'} I)
        (F : PointedRiemannianConvergenceMaps
          ⟨fun i => { B.limit with
            metric := scaleMetric (Q (x i)) (hx i) g
            basepoint := x i }⟩ P ψ) (C : MetricConvergenceData F),
        (∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i) ∧
        MetricComplete P ∧ ConnectedSpace P.M ∧
        (∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
          riemannianClosedBallOf (scaleMetric (Q (x (ψ i))) (hx (ψ i)) g) (x (ψ i)) R ⊆
            F.target i) ∧
        (∀ z : P.M, metricRicciAt P.metric z = 0) ∧
        (∀ z : P.M, metricScalarAt P.metric z = 0) ∧
        Real.sqrt (normSq0S P.metric P.basepoint 4 (metricRm04At P.metric P.basepoint)) = 1 ∧
        metricRm04At P.metric P.basepoint ≠ 0 ∧
        (∀ R : ℝ, 0 < R → ENNReal.ofReal (κ * R ^ 4) ≤
          riemannianVolumeMeasure I P.M P.metric (riemannianBallOf P.metric P.basepoint R)) ∧
        ¬ CompactSpace P.M ∧ HasExactlyEnds P.M 1 := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨κ, hκ, x, hx, hsep, hscale, ψ, hψ, P, F, C,
    hC, hPc, hconn, hcapture, hRic, hscalar, hnorm, hnonflat, hvol, hnoncompact⟩ :=
    steady_exists_ricci_flat_blowup B hdim f hsol hunbounded
  let : ConnectedSpace P.M := hconn
  have hends : HasExactlyEnds P.M 1 :=
    hasExactlyOneEnd_of_ricciFlat_four_nonflat P.metric
      ⟨MetricComplete.complete P hPc⟩ hdim
      (fun z v w => by rw [← metricRicciAt_apply_eq_ricciTensor, hRic z]; rfl)
      hnoncompact P.basepoint hnonflat
  exact ⟨κ, hκ, x, hx, hsep, hscale, ψ, hψ, P, F, C,
    hC, hPc, hconn, hcapture, hRic, hscalar, hnorm, hnonflat, hvol, hnoncompact, hends⟩

/-- The actual second blowup has one end, with all original normalized
metrics, convergence maps, nonflatness and volume growth retained. -/
theorem shrinker_exists_one_ended_ricci_flat_blowup
    (B : SmoothAncientBlowup hTmax S) (hdim : Module.finrank ℝ E = 4)
    (f : C^∞⟮I, B.limit.M; ℝ⟯) (σ : ℝ) (hσ : 0 < σ)
    (hsol : gradientRicciSoliton B.limit.metric f σ)
    (o : B.limit.M) (hunbounded : ¬ ∃ C : ℝ, ∀ x : B.limit.M,
      Real.sqrt (normSq0S B.limit.metric x 4 (metricRm04 B.limit.metric x)) ≤
        C * ((riemannianEDistOf B.limit.metric o x).toReal + 1) ^ 2) :
    let g := B.limit.metric
    let Q : B.limit.M → ℝ := fun z => Real.sqrt (normSq0S g z 4 (metricRm04 g z))
    ∃ κ : ℝ, 0 < κ ∧ ∃ (x : ℕ → B.limit.M) (hx : ∀ n, 0 < Q (x n)),
      Pairwise (fun i j => 3 / Real.sqrt σ < (riemannianEDistOf g (x i) (x j)).toReal) ∧
      Tendsto (fun n => Q (x n)) atTop atTop ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (P : PointedRiemannianManifold.{uM, uE', uH'} I)
        (F : PointedRiemannianConvergenceMaps
          ⟨fun i => { B.limit with
            metric := scaleMetric (Q (x i)) (hx i) g
            basepoint := x i }⟩ P ψ) (C : MetricConvergenceData F),
        (∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i) ∧
        MetricComplete P ∧ ConnectedSpace P.M ∧
        (∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
          riemannianClosedBallOf (scaleMetric (Q (x (ψ i))) (hx (ψ i)) g) (x (ψ i)) R ⊆
            F.target i) ∧
        (∀ z : P.M, metricRicciAt P.metric z = 0) ∧
        (∀ z : P.M, metricScalarAt P.metric z = 0) ∧
        Real.sqrt (normSq0S P.metric P.basepoint 4 (metricRm04At P.metric P.basepoint)) = 1 ∧
        metricRm04At P.metric P.basepoint ≠ 0 ∧
        (∀ R : ℝ, 0 < R → ENNReal.ofReal (κ * R ^ 4) ≤
          riemannianVolumeMeasure I P.M P.metric (riemannianBallOf P.metric P.basepoint R)) ∧
        ¬ CompactSpace P.M ∧ HasExactlyEnds P.M 1 := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨κ, hκ, x, hx, hsep, hscale, ψ, hψ, P, F, C,
    hC, hPc, hconn, hcapture, hRic, hscalar, hnorm, hnonflat, hvol, hnoncompact⟩ :=
    shrinker_exists_ricci_flat_blowup B hdim f σ hσ hsol o hunbounded
  let : ConnectedSpace P.M := hconn
  have hends : HasExactlyEnds P.M 1 :=
    hasExactlyOneEnd_of_ricciFlat_four_nonflat P.metric
      ⟨MetricComplete.complete P hPc⟩ hdim
      (fun z v w => by rw [← metricRicciAt_apply_eq_ricciTensor, hRic z]; rfl)
      hnoncompact P.basepoint hnonflat
  exact ⟨κ, hκ, x, hx, hsep, hscale, ψ, hψ, P, F, C,
    hC, hPc, hconn, hcapture, hRic, hscalar, hnorm, hnonflat, hvol, hnoncompact, hends⟩

end DifferentialGeometry.CheegerGromovCompactness.SmoothAncientBlowup
