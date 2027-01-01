/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.PointedMeasuredHarmonicFirstVariation
import CheegerColdingNaber.Geometry.RicciLimit.OriginalCoordinateMixedLimit
import CheegerColdingNaber.Geometry.RicciLimit.OriginalCoordinateGradientRecovery
import CheegerColdingNaber.Geometry.RicciLimit.OriginalCoordinateEnergyMeasures
import CheegerColdingNaber.Geometry.RicciLimit.OriginalCoordinateWeakEnergyLower
import CheegerColdingNaber.Geometry.RicciLimit.OriginalCoordinateLipschitzWeakEnergyLower
import CheegerColdingNaber.Geometry.RicciLimit.OriginalCoordinateH10WeakEnergyLower
import CheegerColdingNaber.Geometry.RicciLimit.OriginalInteriorWeakRecovery
import DifferentialGeometry.Geometry.Comparison.Busemann.Support.SmoothDistanceLaplacian
import CheegerColdingNaber.Analysis.Sobolev.CoordinateBoundaryFirstVariation

/-! Original pointed geometry gives recovery and weak lower energy
for all source H1 zero elements. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal BigOperators
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature
  Integral.Measure Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- The same original B8 construction also builds smooth interior recoveries
of every interior-supported smooth coordinate function. Their actual mixed
gradient tests converge to its ordinary partial derivatives along all indices
of the original pointed subsequence; no additional subsequence or injectivity
hypothesis is introduced. The actual gradient difference from the smooth
coordinate composition tends to zero in energy and the recovery energy tends
to its exact canonical relaxed energy. The actual energy densities converge
in L1 to the source composition densities and all continuous ambient weighted
energies converge. Every bounded scalar-weak compactly supported smooth or
intrinsic Lipschitz competitor sequence, and every arbitrary canonical H1 zero
competitor sequence has the matching energy lower bound, without a supplied
source energy upper bound or uniform Lipschitz bound. Every preceding conclusion is retained. -/
theorem exists_pointed_measured_harmonic_gram_limit_with_interior_h10_weak_energy_lower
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
      (∀ c : Fin k → ℝ, (∑ j, c j ^ 2) = 1 →
        ∀ f : Lp ℝ 2 ((ν : Measure Z).comap (Subtype.val : S → Z)),
          ∀ r : ℝ, r < 1 →
          (∀ᵐ z : S ∂((ν : Measure Z).comap (Subtype.val : S → Z)),
            r ≤ dist (z : Z) O → f z = ∑ j, c j * F j z) →
          1 ≤ relaxedSlopeEnergy ((ν : Measure Z).comap (Subtype.val : S → Z)) f) ∧
      (∀ r : ℝ, r < 1 → ∀ ψ : EuclideanSpace ℝ (Fin k) → ℝ, ContDiff ℝ 1 ψ →
        (∀ᵐ z : S ∂((ν : Measure Z).comap (Subtype.val : S → Z)),
          r ≤ dist (z : Z) O → ψ (WithLp.toLp 2 (fun j => F j z)) = 0) →
        ∀ j : Fin k, (∫ z : S,
          fderiv ℝ ψ (WithLp.toLp 2 (fun α => F α z)) (EuclideanSpace.single j 1)
            ∂((ν : Measure Z).comap (Subtype.val : S → Z))) = 0) ∧
      ∀ ψ : EuclideanSpace ℝ (Fin k) → ℝ, ContDiff ℝ ∞ ψ →
        ∀ r : ℝ, 0 ≤ r → r < 1 →
        (∀ᵐ z : S ∂((ν : Measure Z).comap (Subtype.val : S → Z)),
          r ≤ dist (z : Z) O → ψ (WithLp.toLp 2 (fun j => F j z)) = 0) →
        ∃ f h : Lp ℝ 2 ((ν : Measure Z).comap (Subtype.val : S → Z)),
          (f =ᵐ[(ν : Measure Z).comap (Subtype.val : S → Z)]
            fun z => ψ (WithLp.toLp 2 (fun j => F j z))) ∧
          IsMinimalRelaxedSlope ((ν : Measure Z).comap (Subtype.val : S → Z)) f h ∧
          ∃ v : ∀ i, M (φ i) → ℝ,
            (∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i)) ∧
            (∀ i, HasCompactSupport (v i)) ∧
            (∀ i, tsupport (v i) ⊆ riemannianBallOf (g (φ i)) (o (φ i)) 1) ∧
            (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
              (∫ x in riemannianBallOf (g (φ i)) (o (φ i)) 1,
                normGradSqFun (g (φ i)) (v i) x
                  ∂riemannianVolumeMeasure I (M (φ i)) (g (φ i))) /
                (riemannianVolumeMeasure I (M (φ i)) (g (φ i))).real
                  (riemannianBallOf (g (φ i)) (o (φ i)) 1) ≤ ‖h‖ ^ 2 + ε) ∧
            ∃ b : ∀ i, Lp ℝ 2 (riemannianBallProbability (g (φ i)) (hg (φ i))
                (o (φ i)) 1 zero_lt_one : Measure _),
              (∀ i, b i =ᵐ[(riemannianBallProbability (g (φ i)) (hg (φ i))
                  (o (φ i)) 1 zero_lt_one : Measure _)]
                fun x : riemannianClosedBallOf (g (φ i)) (o (φ i)) 1 => v i x) ∧
              Tendsto (fun i => ‖b i‖) atTop (𝓝 ‖f‖) ∧
              (∀ T : C(Z, ℝ), Tendsto (fun i => ∫ x, b i x * T (e (φ i) x)
                ∂(riemannianBallProbability (g (φ i)) (hg (φ i)) (o (φ i)) 1
                  zero_lt_one : Measure _))
                atTop (𝓝 (∫ z : S, f z * T z
                  ∂((ν : Measure Z).comap (Subtype.val : S → Z))))) ∧
              (∀ α, ∀ T : C(Z, ℝ), Tendsto (fun i =>
                ∫ x : riemannianClosedBallOf (g (φ i)) (o (φ i)) 1,
                  (g (φ i)).inner x (gradFun (g (φ i)) (u (φ i) α) x)
                    (gradFun (g (φ i)) (v i) x) * T (e (φ i) x)
                  ∂(riemannianBallProbability (g (φ i)) (hg (φ i)) (o (φ i)) 1
                    zero_lt_one : Measure _))
                atTop (𝓝 (∫ z, fderiv ℝ ψ (WithLp.toLp 2 (fun j => F j z))
                  (EuclideanSpace.single α 1) * T z ∂(ν : Measure Z)))) ∧
              Tendsto (fun i => ∫ x : riemannianClosedBallOf (g (φ i)) (o (φ i)) 1,
                (g (φ i)).inner x (gradFun (g (φ i)) (v i) x)
                  (gradFun (g (φ i)) (v i) x)
                ∂(riemannianBallProbability (g (φ i)) (hg (φ i)) (o (φ i)) 1
                  zero_lt_one : Measure _)) atTop (𝓝 (‖h‖ ^ 2)) ∧
              (Tendsto (fun i => ∫ x : riemannianClosedBallOf (g (φ i)) (o (φ i)) 1,
                (g (φ i)).inner x
                  (gradFun (g (φ i)) (v i) x - gradFun (g (φ i))
                    (fun y => ψ (WithLp.toLp 2 (fun j =>
                      u (φ i) j y - u (φ i) j (o (φ i))))) x)
                  (gradFun (g (φ i)) (v i) x - gradFun (g (φ i))
                    (fun y => ψ (WithLp.toLp 2 (fun j =>
                      u (φ i) j y - u (φ i) j (o (φ i))))) x)
                ∂(riemannianBallProbability (g (φ i)) (hg (φ i)) (o (φ i)) 1
                  zero_lt_one : Measure _)) atTop (𝓝 0)) ∧
              Tendsto (fun i => ∫ x : riemannianClosedBallOf (g (φ i)) (o (φ i)) 1,
                |(g (φ i)).inner x (gradFun (g (φ i)) (v i) x)
                    (gradFun (g (φ i)) (v i) x) -
                  (g (φ i)).inner x
                    (gradFun (g (φ i)) (fun y => ψ (WithLp.toLp 2 (fun j =>
                      u (φ i) j y - u (φ i) j (o (φ i))))) x)
                    (gradFun (g (φ i)) (fun y => ψ (WithLp.toLp 2 (fun j =>
                      u (φ i) j y - u (φ i) j (o (φ i))))) x)|
                ∂(riemannianBallProbability (g (φ i)) (hg (φ i)) (o (φ i)) 1
                  zero_lt_one : Measure _)) atTop (𝓝 0) ∧
              (∀ T : C(Z, ℝ), Tendsto (fun i =>
                ∫ x : riemannianClosedBallOf (g (φ i)) (o (φ i)) 1,
                  T (e (φ i) x) * (g (φ i)).inner x (gradFun (g (φ i)) (v i) x)
                    (gradFun (g (φ i)) (v i) x)
                  ∂(riemannianBallProbability (g (φ i)) (hg (φ i)) (o (φ i)) 1
                    zero_lt_one : Measure _))
                atTop (𝓝 (∫ z, T z * ∑ α : Fin k,
                  (fderiv ℝ ψ (WithLp.toLp 2 (fun j => F j z))
                    (EuclideanSpace.single α 1)) ^ 2 ∂(ν : Measure Z)))) ∧
              (∀ w : ∀ i, M (φ i) → ℝ,
                (∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (w i)) →
                (∀ i, HasCompactSupport (w i)) →
                (∀ i, tsupport (w i) ⊆ riemannianBallOf (g (φ i)) (o (φ i)) 1) →
                ∀ d : ∀ i, Lp ℝ 2 (riemannianBallProbability (g (φ i)) (hg (φ i))
                    (o (φ i)) 1 zero_lt_one : Measure _),
                  (∀ i, d i =ᵐ[(riemannianBallProbability (g (φ i)) (hg (φ i))
                      (o (φ i)) 1 zero_lt_one : Measure _)]
                    fun x : riemannianClosedBallOf (g (φ i)) (o (φ i)) 1 => w i x) →
                  (∃ B : ℝ, ∀ᶠ i in atTop, ‖d i‖ ≤ B) →
                  (∀ T : C(Z, ℝ), Tendsto (fun i => ∫ x, d i x * T (e (φ i) x)
                    ∂(riemannianBallProbability (g (φ i)) (hg (φ i)) (o (φ i)) 1
                      zero_lt_one : Measure _))
                    atTop (𝓝 (∫ z : S, f z * T z
                      ∂((ν : Measure Z).comap (Subtype.val : S → Z))))) →
                  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
                    ‖h‖ ^ 2 - ε ≤
                    ∫ x : riemannianClosedBallOf (g (φ i)) (o (φ i)) 1,
                      (g (φ i)).inner x (gradFun (g (φ i)) (w i) x)
                        (gradFun (g (φ i)) (w i) x)
                      ∂(riemannianBallProbability (g (φ i)) (hg (φ i)) (o (φ i)) 1
                        zero_lt_one : Measure _)) ∧
              (∀ w : ∀ i, M (φ i) → ℝ,
                ∀ L₀ : ℕ → ℝ≥0,
                (∀ i x y, edist (w i x) (w i y) ≤
                  (L₀ i : ℝ≥0∞) * riemannianEDistOf (g (φ i)) x y) →
                (∀ i, HasCompactSupport (w i)) →
                (∀ i, tsupport (w i) ⊆ riemannianBallOf (g (φ i)) (o (φ i)) 1) →
                ∀ d : ∀ i, Lp ℝ 2 (riemannianBallProbability (g (φ i)) (hg (φ i))
                    (o (φ i)) 1 zero_lt_one : Measure _),
                  (∀ i, d i =ᵐ[(riemannianBallProbability (g (φ i)) (hg (φ i))
                      (o (φ i)) 1 zero_lt_one : Measure _)]
                    fun x : riemannianClosedBallOf (g (φ i)) (o (φ i)) 1 => w i x) →
                  (∃ B : ℝ, ∀ᶠ i in atTop, ‖d i‖ ≤ B) →
                  (∀ T : C(Z, ℝ), Tendsto (fun i => ∫ x, d i x * T (e (φ i) x)
                    ∂(riemannianBallProbability (g (φ i)) (hg (φ i)) (o (φ i)) 1
                      zero_lt_one : Measure _))
                    atTop (𝓝 (∫ z : S, f z * T z
                      ∂((ν : Measure Z).comap (Subtype.val : S → Z))))) →
                  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
                    ‖h‖ ^ 2 - ε ≤
                    ∫ x : riemannianClosedBallOf (g (φ i)) (o (φ i)) 1,
                      (g (φ i)).inner x (gradFun (g (φ i)) (w i) x)
                        (gradFun (g (φ i)) (w i) x)
                      ∂(riemannianBallProbability (g (φ i)) (hg (φ i)) (o (φ i)) 1
                        zero_lt_one : Measure _)) ∧
              ∀ a : ∀ i, TensorH1Compl (g (φ i)) 0 0,
                (∀ i, a i ∈ scalarH10 (g (φ i)) (riemannianBallOf (g (φ i)) (o (φ i)) 1)) →
                ∀ d : ∀ i, Lp ℝ 2 (riemannianBallProbability (g (φ i)) (hg (φ i))
                    (o (φ i)) 1 zero_lt_one : Measure _),
                  (∀ i, d i =ᵐ[(riemannianBallProbability (g (φ i)) (hg (φ i))
                      (o (φ i)) 1 zero_lt_one : Measure _)]
                    fun x : riemannianClosedBallOf (g (φ i)) (o (φ i)) 1 =>
                      tensorH1ScalarLpNoncompact (g (φ i)) (a i) x) →
                  (∃ B : ℝ, ∀ᶠ i in atTop, ‖d i‖ ≤ B) →
                  (∀ T : C(Z, ℝ), Tendsto (fun i => ∫ x, d i x * T (e (φ i) x)
                    ∂(riemannianBallProbability (g (φ i)) (hg (φ i)) (o (φ i)) 1
                      zero_lt_one : Measure _))
                    atTop (𝓝 (∫ z : S, f z * T z
                      ∂((ν : Measure Z).comap (Subtype.val : S → Z))))) →
                  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
                    ‖h‖ ^ 2 - ε ≤ ‖tensorCovGradL2Compl (g (φ i)) 0 0 (a i)‖ ^ 2 /
                      (riemannianVolumeMeasure I (M (φ i)) (g (φ i))).real
                        (riemannianBallOf (g (φ i)) (o (φ i)) 1) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  dsimp only
  intro hGi hG
  obtain ⟨O, hO, φ, hφ, F, ν, hν, hνS, hsupp, hmass, hdouble, hcomp,
    hpoint, hzero, hF, hvec, hdir, hupper, hquadratic, henergy, happ, hfamily,
    hsource, hminimum, hfirst⟩ := exists_pointed_measured_harmonic_gram_limit_with_first_variation
      M g hg o hn κ hκ hκzero hRic u hu hharm e he S hHaus hGi hG
  refine ⟨O, hO, φ, hφ, F, ν, hν, hνS, hsupp, hmass, hdouble, hcomp,
    hpoint, hzero, hF, hvec, hdir, hupper, hquadratic, henergy, happ, hfamily,
    hsource, hminimum, hfirst, ?_⟩
  let q (i : ℕ) (x : M (φ i)) : EuclideanSpace ℝ (Fin k) :=
    WithLp.toLp 2 (fun j => u (φ i) j x - u (φ i) j (o (φ i)))
  let Q (z : Z) : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun j => F j z)
  have hQ : Continuous Q := (PiLp.contDiff_toLp (𝕜 := ℝ) (n := ∞)).continuous.comp
    (continuous_pi fun j => (hF j).continuous)
  have hq (i : ℕ) : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ (q i)
      (riemannianBallOf (g (φ i)) (o (φ i)) 8) := by
    exact (PiLp.contDiff_toLp (𝕜 := ℝ) (n := ∞)).contMDiff.comp_contMDiffOn
      (contMDiffOn_pi_space.mpr fun j => (hu (φ i) j).sub contMDiffOn_const)
  have hclose := Metric.varying_finite_vector_uniform
    (fun i (x : riemannianClosedBallOf (g (φ i)) (o (φ i)) 1) j =>
      u (φ i) j x - u (φ i) j (o (φ i)))
    (fun i x j => F j (e (φ i) x)) happ
  have hU (i : ℕ) : IsOpen (riemannianBallOf (g i) (o i) 8) :=
    isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const
  have hgrad (i : ℕ) (j : Fin k) (x : M (φ i))
      (hx : x ∈ riemannianBallOf (g (φ i)) (o (φ i)) 8) :
      gradFun (g (φ i)) (fun y => q i y j) x = gradFun (g (φ i)) (u (φ i) j) x := by
    change gradFun (g (φ i)) (fun y => u (φ i) j y - u (φ i) j (o (φ i))) x = _
    rw [Geometry.Connection.gradFun_sub (g (φ i))
      (((hu (φ i) j x hx).contMDiffAt ((hU (φ i)).mem_nhds hx)).mdifferentiableAt (by simp))
      mdifferentiableAt_const, Geometry.Connection.gradFun_const, sub_zero]
  have hGi' (i : ℕ) (α β : Fin k) : IntegrableOn (fun x =>
      ((g (φ i)).inner x (gradFun (g (φ i)) (fun y => q i y α) x)
        (gradFun (g (φ i)) (fun y => q i y β) x) - if α = β then 1 else 0) ^ 2)
      (riemannianBallOf (g (φ i)) (o (φ i)) 8)
        (riemannianVolumeMeasure I (M (φ i)) (g (φ i))) := by
    apply (hGi (φ i) α β).congr_fun _ (hU (φ i)).measurableSet
    intro x hx
    dsimp only
    rw [hgrad i α x hx, hgrad i β x hx]
  have hG' (i : ℕ) (α β : Fin k) :
      (∫ x in riemannianBallOf (g (φ i)) (o (φ i)) 8,
        ((g (φ i)).inner x (gradFun (g (φ i)) (fun y => q i y α) x)
          (gradFun (g (φ i)) (fun y => q i y β) x) - if α = β then 1 else 0) ^ 2
          ∂riemannianVolumeMeasure I (M (φ i)) (g (φ i))) ≤
        (κ (φ i)) ^ 2 * (riemannianVolumeMeasure I (M (φ i)) (g (φ i))).real
          (riemannianBallOf (g (φ i)) (o (φ i)) 8) := by
    apply le_trans (le_of_eq ?_) (hG (φ i) α β)
    apply setIntegral_congr_fun (hU (φ i)).measurableSet
    intro x hx
    dsimp only
    rw [hgrad i α x hx, hgrad i β x hx]
  have hec (i : ℕ) : Continuous (e i) := by
    let : LocallyCompactSpace H := I.locallyCompactSpace
    let : LocallyCompactSpace (M i) := ChartedSpace.locallyCompactSpace H (M i)
    let : RegularSpace (M i) := inferInstance
    let : PseudoMetricSpace (M i) := (g i).toPseudoMetricSpace
    exact (show Isometry (e i) from fun x y => he i x y).continuous
  have hHarm (i : ℕ) (α : Fin k) (x : M (φ i))
      (hx : x ∈ riemannianBallOf (g (φ i)) (o (φ i)) 8) :
      laplacian (LeviCivita (g (φ i))) (g (φ i)) (fun y => q i y α) x = 0 := by
    change laplacian (LeviCivita (g (φ i))) (g (φ i))
      (fun y => u (φ i) α y - u (φ i) α (o (φ i))) x = 0
    rw [Geometry.Topology.laplacian_sub_of_contMDiffAt _ _
      ((hu (φ i) α x hx).contMDiffAt ((hU (φ i)).mem_nhds hx)) contMDiffAt_const,
      laplacian_const, sub_zero]
    exact hharm (φ i) α x hx
  let μ := (ν : Measure Z).comap (Subtype.val : S → Z)
  let : CompactSpace S := isCompact_iff_compactSpace.mp S.isCompact
  have hfull : ∀ᵐ z ∂(ν : Measure Z), z ∈ (S : Set Z) := by
    rw [ae_iff, ← hsupp]
    exact (ν : Measure Z).measure_compl_support
  have hmap : MeasurePreserving (Subtype.val : S → Z) μ (ν : Measure Z) := by
    refine ⟨measurable_subtype_coe, ?_⟩
    simpa only [μ] using!
      (map_comap_subtype_coe S.isCompact.measurableSet (ν : Measure Z)).trans
        (Measure.restrict_eq_self_of_ae_mem hfull)
  obtain ⟨δ, hδ, hδzero, hRic2, hGi2, hG2⟩ :=
    exists_original_b8_interior_gram_error_sequence
      (fun i => M (φ i)) (fun i => g (φ i)) (fun i => hg (φ i)) (fun i => o (φ i))
      hn (κ ∘ φ) (fun i => hκ (φ i)) (hκzero.comp hφ.tendsto_atTop)
      (fun i => hRic (φ i)) q hGi' hG'
  have hsub (i : ℕ) : riemannianBallOf (g (φ i)) (o (φ i)) 2 ⊆
      riemannianBallOf (g (φ i)) (o (φ i)) 8 := fun _ hx =>
    hx.trans_le (ENNReal.ofReal_le_ofReal (by norm_num : (2 : ℝ) ≤ 8))
  intro ψ hψ r hr hr1 hvanish
  obtain ⟨f, h, hf, hm, _, _, hdensity⟩ := hfamily ψ (hψ.of_le (by simp))
  have hfzero : ∀ᵐ z : S ∂μ, r < dist O (z : Z) → f z = 0 := by
    filter_upwards [hf, hvanish] with z hz hv
    intro hzr
    rw [hz]
    exact hv (by simpa only [dist_comm] using hzr.le)
  obtain ⟨a, R, K, hR, hRa, ha, v, hv, hvc, hvs, hvenergy,
      b, hb, hbnorm, hbtests, hd, σ, w, hσ, hw, hweak, hgreen⟩ :=
    exists_original_b8_interior_recovery_with_coordinate_green
      (fun i => M (φ i)) (fun i => g (φ i)) (fun i => hg (φ i)) (fun i => o (φ i))
      hn hr (b₀ := (r + 1) / 2) (by linarith) (by linarith)
      (κ ∘ φ) (fun i => hκ (φ i)) (hκzero.comp hφ.tendsto_atTop) (fun i => hRic (φ i))
      q hq hHarm (fun i => e (φ i)) (fun i => he (φ i)) S
      (hHaus.comp hφ.tendsto_atTop) ν hνS O hQ hclose hGi' hG' hν hpoint f h hm hfzero
  have hvs1 (i : ℕ) : tsupport (v i) ⊆ riemannianBallOf (g (φ i)) (o (φ i)) 1 := by
    intro x hx
    exact (hvs i hx).trans_le (ENNReal.ofReal_le_ofReal (by linarith : (r + 1) / 2 ≤ 1))
  refine ⟨f, h, hf, hm, v, hv, hvc, hvs1, hvenergy, b, hb, hbnorm,
    (fun T => hbtests T T.continuous), ?_⟩
  have hnorm : ‖h‖ ^ 2 = ∫ z, ∑ α : Fin k,
      (fderiv ℝ ψ (Q z) (EuclideanSpace.single α 1)) ^ 2 ∂(ν : Measure Z) := by
    rw [Lp.norm_sq_eq_integral_sq]
    have hh := hdensity univ
    simp only [Measure.restrict_univ] at hh
    rw [hh]
    simpa only [μ, Q] using! hmap.integral_comp
      (MeasurableEmbedding.subtype_coe S.isCompact.measurableSet)
        (fun z => ∑ α : Fin k, (fderiv ℝ ψ (Q z) (EuclideanSpace.single α 1)) ^ (2 : ℕ))
  have hbounded : ∃ B : ℝ, ∀ᶠ i in atTop, ‖b i‖ ≤ B := by
    refine ⟨‖f‖ + 1, ?_⟩
    exact (hbnorm.eventually (gt_mem_nhds (by linarith : ‖f‖ < ‖f‖ + 1))).mono
      fun _ hi => hi.le
  have ht := tendsto_original_coordinate_mixed_gradients_all_indices
    (fun i => M (φ i)) (fun i => g (φ i)) (fun i => hg (φ i)) (fun i => o (φ i)) hn k
    δ hδ hδzero hRic2 q v (fun i => (hq i).mono (hsub i))
    (fun i α x hx => hHarm i α x (hsub i hx)) hv hvc hvs1
    (fun i => ⟨e (φ i), hec (φ i)⟩) hQ hclose μ (Subtype.val : S → Z)
    continuous_subtype_val f hmap ⟨O, hO⟩ r (hfirst r hr1) hψ hvanish hf
    hGi2 hG2 hν (fun ε hε => by simpa only [hnorm] using hvenergy ε hε)
    b hb hbounded (fun T => hbtests T T.continuous)
  have hstrong := tendsto_original_coordinate_recovery_gradient_energy
    (fun i => M (φ i)) (fun i => g (φ i)) (fun i => hg (φ i)) (fun i => o (φ i)) k
    δ hδzero hRic2 q v (fun i => (hq i).mono (hsub i))
    (fun i α x hx => hHarm i α x (hsub i hx)) hv hvc hvs1
    (fun i => ⟨e (φ i), hec (φ i)⟩) hQ hclose μ (Subtype.val : S → Z)
    continuous_subtype_val f hmap ⟨O, hO⟩ r (hfirst r hr1) hψ hvanish hf
    hGi2 hG2 hν (fun ε hε => by simpa only [hnorm] using hvenergy ε hε)
    b hb hbounded (fun T => hbtests T T.continuous)
  have hmeasures := tendsto_original_coordinate_recovery_energy_measures
    (fun i => M (φ i)) (fun i => g (φ i)) (fun i => hg (φ i)) (fun i => o (φ i)) k
    δ hδzero hRic2 q v (fun i => (hq i).mono (hsub i))
    (fun i α x hx => hHarm i α x (hsub i hx)) hv hvc hvs1
    (fun i => ⟨e (φ i), hec (φ i)⟩) hQ hclose μ (Subtype.val : S → Z)
    continuous_subtype_val f hmap ⟨O, hO⟩ r (hfirst r hr1) hψ hvanish hf
    hGi2 hG2 hν (fun ε hε => by simpa only [hnorm] using hvenergy ε hε)
    b hb hbounded (fun T => hbtests T T.continuous)
  refine ⟨?_, ?_, hstrong.2, hmeasures.1, hmeasures.2, ?_, ?_, ?_⟩
  · intro α T
    apply (ht α T).congr'
    apply Eventually.of_forall
    intro i
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    have hx : (x : M (φ i)) ∈ riemannianBallOf (g (φ i)) (o (φ i)) 8 :=
      x.property.trans_lt (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
        (zero_le_one : (0 : ℝ) ≤ 1) |>.mpr (by norm_num))
    dsimp only
    rw [hgrad i α x hx]
    rfl
  · simpa only [hnorm] using hstrong.1
  · intro w hw hwc hws d hd hdNorm hdTests
    have hlower := eventually_original_coordinate_weak_energy_ge
      (fun i => M (φ i)) (fun i => g (φ i)) (fun i => hg (φ i)) (fun i => o (φ i)) k
      δ hδzero hRic2 q w (fun i => (hq i).mono (hsub i))
      (fun i α x hx => hHarm i α x (hsub i hx)) hw hwc hws
      (fun i => ⟨e (φ i), hec (φ i)⟩) hQ hclose μ (Subtype.val : S → Z)
      continuous_subtype_val f hmap ⟨O, hO⟩ r (hfirst r hr1) hψ hvanish hf
      hGi2 hG2 hν d hd hdNorm hdTests
    simpa only [hnorm] using hlower
  · intro w L₀ hw hwc hws d hd hdNorm hdTests
    have hlower := eventually_original_coordinate_lipschitz_weak_energy_ge
      (fun i => M (φ i)) (fun i => g (φ i)) (fun i => hg (φ i)) (fun i => o (φ i)) k
      δ hδzero hRic2 q w (fun i => (hq i).mono (hsub i))
      (fun i α x hx => hHarm i α x (hsub i hx)) L₀ hw hwc hws
      (fun i => ⟨e (φ i), hec (φ i)⟩) hQ hclose μ (Subtype.val : S → Z)
      continuous_subtype_val f hmap ⟨O, hO⟩ r (hfirst r hr1) hψ hvanish hf
      hGi2 hG2 hν d hd hdNorm hdTests
    simpa only [hnorm] using hlower
  · intro a ha d hd hdNorm hdTests
    have hlower := eventually_original_coordinate_h10_weak_energy_ge
      (fun i => M (φ i)) (fun i => g (φ i)) (fun i => hg (φ i)) (fun i => o (φ i)) k
      δ hδzero hRic2 q a (fun i => (hq i).mono (hsub i))
      (fun i α x hx => hHarm i α x (hsub i hx)) ha
      (fun i => ⟨e (φ i), hec (φ i)⟩) hQ hclose μ (Subtype.val : S → Z)
      continuous_subtype_val f hmap ⟨O, hO⟩ r (hfirst r hr1) hψ hvanish hf
      hGi2 hG2 hν d hd hdNorm hdTests
    simpa only [hnorm] using hlower
end DifferentialGeometry
