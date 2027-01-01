/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.CoordinateCompositionLaplacianCollar
import CheegerColdingNaber.Geometry.RicciLimit.CoordinateCompositionEnergyCollar
import CheegerColdingNaber.Analysis.Sobolev.CoordinateZeroSet
import CheegerColdingNaber.MeasureTheory.ContinuousMeanSquareCollar
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity
import CheegerColdingNaber.Geometry.Measure.BallProbability
import CheegerColdingNaber.Geometry.Metric.GradientGramDerivative
import CheegerColdingNaber.MeasureTheory.ContinuousCoefficientStrongLimit
import CheegerColdingNaber.MeasureTheory.FiniteMeanSquareSum
import CheegerColdingNaber.Topology.UniformSpace.VaryingProperComposition

/-! Vanishing squared Laplacian mass on moving outer collars. -/

universe v
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory NNReal BoundedContinuousFunction
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry BonnetMyers _root_.Metric Filter _root_.Topology Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]


/-- Scalar vanishing on a limit collar forces vanishing source scalar mass,
gradient energy and squared Laplacian mass on every separated moving collar.
Exact linear relaxed slopes are required only on the compact measure carrier;
first- and second-derivative vanishing are conclusions of locality. -/
theorem tendsto_coordinate_composition_collar_errors_zero
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {R : ℝ} (hR : 0 < R) {k : ℕ}
    (q : ∀ i, M i → EuclideanSpace ℝ (Fin k))
    (hq : ∀ i, ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ (q i)
      (riemannianBallOf (g i) (o i) (2 * R)))
    (hLap : ∀ i α, ∀ x ∈ riemannianBallOf (g i) (o i) (2 * R),
      Geometry.Operator.laplacian (Geometry.Connection.LeviCivita (g i)) (g i)
        (fun y => q i y α) x = 0)
    {Z : Type v} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) R → Z)
    (he : ∀ i, Continuous (e i)) {F : Z → EuclideanSpace ℝ (Fin k)} (hF : Continuous F)
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x : riemannianClosedBallOf (g i) (o i) R, ‖q i x - F (e i x)‖ < ε)
    {ν : ProbabilityMeasure Z} {S : Set Z} (hS : IsCompact S)
    (hfull : ∀ᵐ z ∂(ν : Measure Z), z ∈ S) (hFOn : LipschitzOnWith 1 F S)
:
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ α β, Tendsto (fun i => (∫ x in riemannianBallOf (g i) (o i) R,
      ((g i).inner x (Geometry.Operator.gradFun (g i) (fun y => q i y α) x)
        (Geometry.Operator.gradFun (g i) (fun y => q i y β) x) - if α = β then 1 else 0) ^ 2
        ∂riemannianVolumeMeasure I (M i) (g i)) /
        (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) R))
      atTop (𝓝 0)) →
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) R hR).map
      (show C(riemannianClosedBallOf (g i) (o i) R, Z) from ⟨e i, he i⟩))
      atTop (𝓝 ν) →
    letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
    (∀ ℓ : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ,
      IsMinimalRelaxedSlope ((ν : Measure Z).comap (Subtype.val : S → Z))
        (ContinuousMap.toLp 2 ((ν : Measure Z).comap (Subtype.val : S → Z)) ℝ
          ⟨fun x : S => ℓ (F x), ℓ.continuous.comp hFOn.to_restrict.continuous⟩)
        ((memLp_const ‖ℓ‖).toLp (fun _ : S => ‖ℓ‖))) →
    ∀ (p : Z) (ps : ℕ → Z), Tendsto ps atTop (𝓝 p) →
    ∀ r a : ℝ, r < a →
    ∀ ψ : EuclideanSpace ℝ (Fin k) → ℝ, ContDiff ℝ ∞ ψ →
      (∀ᵐ z ∂(ν : Measure Z), r < dist p z → ψ (F z) = 0) →
      Tendsto (fun i => ∫ x : riemannianClosedBallOf (g i) (o i) R in
        {x | a ≤ dist (ps i) (e i x)}, (ψ (q i x)) ^ 2
          ∂(riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _))
        atTop (𝓝 0) ∧
      Tendsto (fun i => ∫ x : riemannianClosedBallOf (g i) (o i) R in
        {x | a ≤ dist (ps i) (e i x)},
        (g i).inner x (Geometry.Operator.gradFun (g i) (ψ ∘ q i) x)
          (Geometry.Operator.gradFun (g i) (ψ ∘ q i) x)
          ∂(riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _))
        atTop (𝓝 0) ∧
      Tendsto (fun i => ∫ x : riemannianClosedBallOf (g i) (o i) R in
        {x | a ≤ dist (ps i) (e i x)},
        (Geometry.Operator.laplacian (Geometry.Connection.LeviCivita (g i))
          (g i) (ψ ∘ q i) x) ^ 2
          ∂(riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _))
        atTop (𝓝 0) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hGram hμ
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  intro hlinear p ps hp r a hra ψ hψ hzero
  have hlocal := ae_coordinate_derivatives_zero_on_supported_zero_set hS hfull hFOn
    (hψ.of_le (by simp)) hlinear
  have hfirst : ∀ᵐ z ∂(ν : Measure Z), r < dist p z → fderiv ℝ ψ (F z) = 0 := by
    filter_upwards [hzero, hlocal] with z hz hd
    intro hdist
    exact (hd (hz hdist)).1
  have hsecond : ∀ᵐ z ∂(ν : Measure Z), r < dist p z →
      (∑ α, fderiv ℝ (fun w => fderiv ℝ ψ w (EuclideanSpace.single α 1))
        (F z) (EuclideanSpace.single α 1)) = 0 := by
    filter_upwards [hzero, hlocal] with z hz hd
    intro hdist
    exact (hd (hz hdist)).2
  refine ⟨?_, tendsto_coordinate_composition_gradient_energy_collar_zero
    M g hg o hR q hq e he hF hclose hGram hμ p ps hp r a hra ψ hψ hfirst,
    tendsto_coordinate_composition_laplacian_collar_sq_zero
      M g hg o hR q hq hLap e he hF hclose hGram hμ p ps hp r a hra ψ hψ hsecond⟩
  let K (i : ℕ) := riemannianClosedBallOf (g i) (o i) R
  let : ∀ i, CompactSpace (K i) := fun i =>
    isCompact_iff_compactSpace.mp ((hg i).closedEBall_isCompact (o i) R)
  have hKU (i : ℕ) : K i ⊆ riemannianBallOf (g i) (o i) (2 * R) := by
    intro x hx
    exact hx.trans_lt (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hR.le |>.mpr (by linarith))
  let f (i : ℕ) : C(K i, ℝ) := ⟨fun x => ψ (q i x),
    hψ.continuous.comp (((hq i).continuousOn.mono (hKU i)).domRestrict)⟩
  let L : C(Z, ℝ) := ⟨fun z => ψ (F z), hψ.continuous.comp hF⟩
  have hfclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x, |f i x - L (e i x)| < ε := by
    let FB : Z →ᵇ EuclideanSpace ℝ (Fin k) := BoundedContinuousFunction.mkOfCompact ⟨F, hF⟩
    have hh := Filter.eventually_uniformly_close_comp_of_bounded_range
      (fun i (x : K i) => q i x) (fun i x => F (e i x)) 0
      (C := ‖FB‖) (fun i x => by
        have hn := FB.norm_coe_le_norm (e i x)
        change ‖F (e i x)‖ ≤ ‖FB‖ at hn
        simpa only [dist_zero_right] using hn)
      (by simpa only [dist_eq_norm] using hclose) hψ.continuous
    simpa only [Real.dist_eq, f, L, ContinuousMap.coe_mk] using hh
  exact tendsto_collar_integral_sq_zero_of_uniform_approximation
    (fun i => riemannianBallProbability (g i) (hg i) (o i) R hR)
    (fun i => ⟨e i, he i⟩) hμ f L hfclose p ps hp hra hzero
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
