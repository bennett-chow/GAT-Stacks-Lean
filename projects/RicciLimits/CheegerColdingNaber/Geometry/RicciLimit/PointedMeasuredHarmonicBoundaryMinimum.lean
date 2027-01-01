/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.PointedMeasuredHarmonicSourceEnergy
import CheegerColdingNaber.Geometry.RicciLimit.HarmonicGramBoundaryMinimum
import CheegerColdingNaber.Geometry.RicciLimit.OriginalB8CoordinateCompositionEnergy
import CheegerColdingNaber.Topology.UniformSpace.VaryingFiniteVector
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Gradient
import CheegerColdingNaber.Analysis.Sobolev.RelaxedCoordinatePolarization

/-! The original pointed limit minimizes the canonical relaxed energy in its boundary classes. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal BigOperators
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature
  Integral.Measure Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- The original pointed harmonic construction retains all prior geometric,
nonlinear-energy and source-energy conclusions. Every unit coordinate combination
also minimizes the canonical extended relaxed energy against every L2 competitor
agreeing almost everywhere outside any strictly inner ball. -/
theorem exists_pointed_measured_harmonic_gram_limit_with_boundary_minimum
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    (κ : ℕ → ℝ) (hκ : ∀ i, 0 ≤ κ i) (hκzero : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 8)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-κ i) / 16))
    {k : ℕ} (u : ∀ i, Fin k → M i → ℝ)
    (hu : ∀ i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u i j) (riemannianBallOf (g i) (o i) 8))
    (hharm : ∀ i j x, x ∈ riemannianBallOf (g i) (o i) 8 →
      laplacian (LeviCivita (g i)) (g i) (u i j) x = 0)
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) 1 → Z)
    (he : ∀ i x y, edist (e i x) (e i y) = riemannianEDistOf (g i) (x : M i) (y : M i))
    (S : TopologicalSpace.NonemptyCompacts Z)
    (hHaus : Tendsto (fun i => Metric.hausdorffDist (range (e i)) (S : Set Z))
      atTop (𝓝 0)) :
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
    let νs := fun i => (riemannianBallProbability (g i) (hg i) (o i) 1
      (by norm_num)).map (e i)
    (∀ i j l, IntegrableOn (fun x =>
      ((g i).inner x (gradFun (g i) (u i j) x) (gradFun (g i) (u i l) x) -
        if j = l then 1 else 0) ^ 2) (riemannianBallOf (g i) (o i) 8)
      (riemannianVolumeMeasure I (M i) (g i))) →
    (∀ i j l, (∫ x in riemannianBallOf (g i) (o i) 8,
      ((g i).inner x (gradFun (g i) (u i j) x) (gradFun (g i) (u i l) x) -
        if j = l then 1 else 0) ^ 2 ∂riemannianVolumeMeasure I (M i) (g i)) ≤
      (κ i) ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
        (riemannianBallOf (g i) (o i) 8)) →
    ∃ O ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : Fin k → Z → ℝ,
      ∃ ν : ProbabilityMeasure Z, Tendsto (νs ∘ φ) atTop (𝓝 ν) ∧
      (ν : Measure Z) (S : Set Z) = 1 ∧
      (ν : Measure Z).support = (S : Set Z) ∧
      (ν : Measure Z) (Metric.ball O 1) = 1 ∧
      IsUnifLocDoublingMeasure ((ν : Measure Z).comap (Subtype.val : S → Z)) ∧
      (∀ z ∈ S, ∀ r s : ℝ, 0 < r → r ≤ s → dist z O + s < 1 →
        (ν : Measure Z) (Metric.closedBall z s) ≤
          ENNReal.ofReal ((s / r) ^ Module.finrank ℝ E) *
            (ν : Measure Z) (Metric.closedBall z r)) ∧
      Tendsto (fun i => e (φ i) ⟨o (φ i), by
        change riemannianEDistOf (g (φ i)) (o (φ i)) (o (φ i)) ≤ ENNReal.ofReal 1
        rw [riemannianEDistOf_self]
        exact bot_le⟩) atTop (𝓝 O) ∧
      (∀ j, F j O = 0) ∧
      (∀ j, LipschitzWith 1 (F j)) ∧
      LipschitzOnWith 1 (fun x => WithLp.toLp 2 (fun j => F j x)) (S : Set Z) ∧
      (∀ c : Fin k → ℝ, (∑ j, c j ^ 2) = 1 →
        LipschitzOnWith 1 (fun x => ∑ j, c j * F j x) (S : Set Z) ∧
        ∀ K : ℝ≥0, LipschitzOnWith K (fun x => ∑ j, c j * F j x) (S : Set Z) →
          1 ≤ (K : ℝ)) ∧
      (∀ c : Fin k → ℝ, (∑ j, c j ^ 2) = 1 →
        (∫ z : S, (Metric.pointwiseLipschitz
          ((fun x => ∑ j, c j * F j x) ∘ (Subtype.val : S → Z)) z).toReal ^ 2
            ∂((ν : Measure Z).comap Subtype.val)) = 1 ∧
        ∀ᵐ z ∂((ν : Measure Z).comap (Subtype.val : S → Z)),
          Metric.pointwiseLipschitz
            ((fun x => ∑ j, c j * F j x) ∘ (Subtype.val : S → Z)) z = 1) ∧
      (∀ᵐ z ∂((ν : Measure Z).comap (Subtype.val : S → Z)), ∀ c : Fin k → ℝ,
        (Metric.pointwiseLipschitz
          ((fun x => ∑ j, c j * F j x) ∘ (Subtype.val : S → Z)) z).toReal ^ 2 =
            ∑ j, c j ^ 2) ∧
      (∀ c : Fin k → ℝ,
        ∀ f : Lp ℝ 2 ((ν : Measure Z).comap (Subtype.val : S → Z)),
        (f =ᵐ[(ν : Measure Z).comap (Subtype.val : S → Z)]
          ((fun x => ∑ j, c j * F j x) ∘ (Subtype.val : S → Z))) →
        IsMinimalRelaxedSlope ((ν : Measure Z).comap (Subtype.val : S → Z)) f
          ((memLp_const (Real.sqrt (∑ j, c j ^ 2))).toLp
            (fun _ : S => Real.sqrt (∑ j, c j ^ 2))) ∧
        relaxedSlopeEnergy ((ν : Measure Z).comap (Subtype.val : S → Z)) f =
          ENNReal.ofReal (∑ j, c j ^ 2) ∧
        ∀ gmin : Lp ℝ 2 ((ν : Measure Z).comap (Subtype.val : S → Z)),
          IsMinimalRelaxedSlope ((ν : Measure Z).comap (Subtype.val : S → Z)) f gmin →
          ∀ A : Set S, (∫ x in A, gmin x ^ 2
            ∂((ν : Measure Z).comap (Subtype.val : S → Z))) =
              (∑ j, c j ^ 2) * ((ν : Measure Z).comap (Subtype.val : S → Z)).real A) ∧
      (∀ j, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
        ∀ x : riemannianClosedBallOf (g (φ i)) (o (φ i)) 1,
          |u (φ i) j x - u (φ i) j (o (φ i)) - F j (e (φ i) x)| < ε) ∧
      (∀ ψ : EuclideanSpace ℝ (Fin k) → ℝ, ContDiff ℝ 1 ψ →
        ∃ f h : Lp ℝ 2 ((ν : Measure Z).comap (Subtype.val : S → Z)),
          (f =ᵐ[(ν : Measure Z).comap (Subtype.val : S → Z)]
            fun x => ψ (WithLp.toLp 2 (fun j => F j x))) ∧
          IsMinimalRelaxedSlope ((ν : Measure Z).comap (Subtype.val : S → Z)) f h ∧
          (h =ᵐ[(ν : Measure Z).comap (Subtype.val : S → Z)]
            fun x => ‖fderiv ℝ ψ (WithLp.toLp 2 (fun j => F j x))‖) ∧
          relaxedSlopeEnergy ((ν : Measure Z).comap (Subtype.val : S → Z)) f =
            ENNReal.ofReal (∫ x : S, ∑ α,
              (fderiv ℝ ψ (WithLp.toLp 2 (fun j => F j x))
                (EuclideanSpace.single α 1)) ^ 2
                  ∂((ν : Measure Z).comap (Subtype.val : S → Z))) ∧
          ∀ A : Set S, (∫ x in A, h x ^ 2
            ∂((ν : Measure Z).comap (Subtype.val : S → Z))) =
              ∫ x in A, ∑ α, (fderiv ℝ ψ (WithLp.toLp 2 (fun j => F j x))
                (EuclideanSpace.single α 1)) ^ 2
                  ∂((ν : Measure Z).comap (Subtype.val : S → Z))) ∧
      (∀ ψ : EuclideanSpace ℝ (Fin k) → ℝ, ContDiff ℝ ∞ ψ →
        ∀ f : Lp ℝ 2 ((ν : Measure Z).comap (Subtype.val : S → Z)),
          (f =ᵐ[(ν : Measure Z).comap (Subtype.val : S → Z)]
            fun x => ψ (WithLp.toLp 2 (fun j => F j x))) →
          Tendsto (fun i => ∫ x : riemannianClosedBallOf (g (φ i)) (o (φ i)) 1,
            (g (φ i)).inner x
              (gradFun (g (φ i))
                (fun y => ψ (WithLp.toLp 2 (fun j => u (φ i) j y - u (φ i) j (o (φ i))))) x)
              (gradFun (g (φ i))
                (fun y => ψ (WithLp.toLp 2 (fun j => u (φ i) j y - u (φ i) j (o (φ i))))) x)
            ∂(riemannianBallProbability (g (φ i)) (hg (φ i)) (o (φ i)) 1
              zero_lt_one : Measure _))
            atTop (𝓝 (relaxedSlopeEnergy
              ((ν : Measure Z).comap (Subtype.val : S → Z)) f).toReal)) ∧
      ∀ c : Fin k → ℝ, (∑ j, c j ^ 2) = 1 →
        ∀ f : Lp ℝ 2 ((ν : Measure Z).comap (Subtype.val : S → Z)),
          ∀ r : ℝ, r < 1 →
          (∀ᵐ z : S ∂((ν : Measure Z).comap (Subtype.val : S → Z)),
            r ≤ dist (z : Z) O → f z = ∑ j, c j * F j z) →
          1 ≤ relaxedSlopeEnergy ((ν : Measure Z).comap (Subtype.val : S → Z)) f := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  dsimp only
  intro hGi hG
  obtain ⟨O, hO, φ, hφ, F, ν, hν, hνS, hsupp, hmass, hdouble, hcomp,
    hpoint, hzero, hF, hvec, hdir, hupper, hquadratic, henergy, happ, hfamily, hsource⟩ :=
    exists_pointed_measured_harmonic_gram_limit_with_source_energy
      M g hg o hn κ hκ hκzero hRic u hu hharm e he S hHaus hGi hG
  refine ⟨O, hO, φ, hφ, F, ν, hν, hνS, hsupp, hmass, hdouble, hcomp,
    hpoint, hzero, hF, hvec, hdir, hupper, hquadratic, henergy, happ, hfamily, hsource, ?_⟩
  intro c hc
  exact (unit_boundary_energy_minimum_of_harmonic_gram_limit
    (fun i => M (φ i)) (fun i => g (φ i)) (fun i => hg (φ i)) (fun i => o (φ i))
    hn (κ ∘ φ) (fun i => hκ (φ i)) (hκzero.comp hφ.tendsto_atTop)
    (fun i => hRic (φ i)) (fun i => u (φ i)) (fun i => hu (φ i))
    (fun i => hharm (φ i)) (fun i => e (φ i)) (fun i => he (φ i)) hF S
    (hHaus.comp hφ.tendsto_atTop) happ ν hνS O hpoint hν
    (fun i => hGi (φ i)) (fun i => hG (φ i)) c hc).2
end DifferentialGeometry
