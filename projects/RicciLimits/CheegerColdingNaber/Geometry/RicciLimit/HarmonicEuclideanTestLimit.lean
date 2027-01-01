/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Measure.HarmonicBallEuclideanGreen
import CheegerColdingNaber.MeasureTheory.VaryingContinuousCoefficientTests
import CheegerColdingNaber.Topology.UniformSpace.VaryingProperComposition

/-! Full Euclidean-coordinate harmonic test limits from actual source Gram errors. -/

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


/-- Every smooth weight of the entire coordinate map passes the harmonic
mixed-gradient identity to the limit. All ordinary partial derivatives and
all source cross-Gram errors enter; the weights need not separate coordinates. -/
theorem tendsto_harmonic_euclidean_weight_pairing_of_scalar_tests
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {R : ℝ} (hR : 0 < R) {k : ℕ} (u φ : ∀ i, M i → ℝ)
    (q : ∀ i, M i → EuclideanSpace ℝ (Fin k))
    (hu : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u i) (riemannianBallOf (g i) (o i) (2 * R)))
    (hq : ∀ i, ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ (q i)
      (riemannianBallOf (g i) (o i) (2 * R)))
    (hharm : ∀ i x, x ∈ riemannianBallOf (g i) (o i) R →
      Geometry.Operator.laplacian (Geometry.Connection.LeviCivita (g i)) (g i) (u i) x = 0)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ i))
    (hφc : ∀ i, HasCompactSupport (φ i))
    (hφs : ∀ i, tsupport (φ i) ⊆ riemannianBallOf (g i) (o i) R)
    {Z : Type v} [MetricSpace Z] [CompactSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) R → Z)
    (he : ∀ i, Continuous (e i)) {F : Z → EuclideanSpace ℝ (Fin k)} (hF : Continuous F)
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x : riemannianClosedBallOf (g i) (o i) R, ‖q i x - F (e i x)‖ < ε)
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (j : Y → Z)
    (f : Lp ℝ 2 μ) (c : Fin k → ℝ) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ β, Tendsto (fun i => (∫ x in riemannianBallOf (g i) (o i) R,
      ((g i).inner x (Geometry.Operator.gradFun (g i) (u i) x)
        (Geometry.Operator.gradFun (g i) (fun y => q i y β) x) - c β) ^ 2
        ∂riemannianVolumeMeasure I (M i) (g i)) /
        (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) R))
      atTop (𝓝 0)) →
    ∀ b : ∀ i, Lp ℝ 2 (riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _),
      (∀ i, b i =ᵐ[(riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _)]
        fun x : riemannianClosedBallOf (g i) (o i) R => φ i x) →
      (∃ B : ℝ, ∀ᶠ i in atTop, ‖b i‖ ≤ B) →
      (∀ T : Z → ℝ, Continuous T →
        Tendsto (fun i => ∫ x, b i x * T (e i x)
          ∂(riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _))
          atTop (𝓝 (∫ y, f y * T (j y) ∂μ))) →
      ∀ ψ : EuclideanSpace ℝ (Fin k) → ℝ, ContDiff ℝ ∞ ψ →
        Tendsto (fun i => ∫ x : riemannianClosedBallOf (g i) (o i) R,
          ψ (q i x) * (g i).inner x (Geometry.Operator.gradFun (g i) (u i) x)
            (Geometry.Operator.gradFun (g i) (φ i) x)
          ∂(riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _))
          atTop (𝓝 (-∑ β, c β * ∫ y, f y *
            fderiv ℝ ψ (F (j y)) (EuclideanSpace.single β 1) ∂μ)) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro henergy b hb ⟨B, hB⟩ htests ψ hψ
  let K (i : ℕ) := riemannianClosedBallOf (g i) (o i) R
  let : ∀ i, CompactSpace (K i) := fun i =>
    isCompact_iff_compactSpace.mp ((hg i).closedEBall_isCompact (o i) R)
  let μs (i : ℕ) := riemannianBallProbability (g i) (hg i) (o i) R hR
  let eC (i : ℕ) : C(K i, Z) := ⟨e i, he i⟩
  have hU (i : ℕ) : IsOpen (riemannianBallOf (g i) (o i) (2 * R)) :=
    isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const
  have hKU (i : ℕ) : K i ⊆ riemannianBallOf (g i) (o i) (2 * R) := by
    intro x hx
    exact hx.trans_lt (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hR.le |>.mpr (by linarith))
  have hqc (i : ℕ) (β : Fin k) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => q i y β)
      (riemannianBallOf (g i) (o i) (2 * R)) :=
    (EuclideanSpace.proj β : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).contDiff.contMDiff
      |>.comp_contMDiffOn (hq i)
  let D (β : Fin k) (z : EuclideanSpace ℝ (Fin k)) :=
    fderiv ℝ ψ z (EuclideanSpace.single β 1)
  have hD (β : Fin k) : Continuous (D β) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  let A (β : Fin k) : C(Z, ℝ) := ⟨D β ∘ F, (hD β).comp hF⟩
  let a (β : Fin k) (i : ℕ) : C(K i, ℝ) :=
    ⟨fun x => D β (q i x), (hD β).comp (((hq i).continuousOn.mono (hKU i)).domRestrict)⟩
  let G (β : Fin k) (i : ℕ) : C(K i, ℝ) :=
    ⟨fun x => (g i).inner x (Geometry.Operator.gradFun (g i) (u i) x)
      (Geometry.Operator.gradFun (g i) (fun y => q i y β) x),
      ((contMDiffOn_inner_gradFun (g i) (hU i) (hu i) (hqc i β)).continuousOn.mono
        (hKU i)).domRestrict⟩
  have ha (β : Fin k) : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x, |a β i x - A β (eC i x)| < ε := by
    let FB : Z →ᵇ EuclideanSpace ℝ (Fin k) := BoundedContinuousFunction.mkOfCompact ⟨F, hF⟩
    have hh := Filter.eventually_uniformly_close_comp_of_bounded_range
      (fun i (x : K i) => q i x) (fun i x => F (e i x)) 0
      (C := ‖FB‖) (fun i x => by
        have hn := FB.norm_coe_le_norm (e i x)
        change ‖F (e i x)‖ ≤ ‖FB‖ at hn
        simpa only [dist_zero_right] using hn)
      (by simpa only [dist_eq_norm] using hclose) (hD β)
    change ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x : K i, |D β (q i x) - D β (F (e i x))| < ε
    simpa only [Real.dist_eq] using hh
  have hG (β : Fin k) : Tendsto (fun i => ∫ x, (G β i x - c β) ^ 2
      ∂(μs i : Measure (K i))) atTop (𝓝 0) := by
    have heq (i : ℕ) : (∫ x, (G β i x - c β) ^ 2 ∂(μs i : Measure (K i))) =
        (∫ x in riemannianBallOf (g i) (o i) R,
          ((g i).inner x (Geometry.Operator.gradFun (g i) (u i) x)
            (Geometry.Operator.gradFun (g i) (fun y => q i y β) x) - c β) ^ 2
          ∂riemannianVolumeMeasure I (M i) (g i)) /
          (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) R) := by
      change (∫ x : riemannianClosedBallOf (g i) (o i) R,
        ((g i).inner x (Geometry.Operator.gradFun (g i) (u i) x)
          (Geometry.Operator.gradFun (g i) (fun y => q i y β) x) - c β) ^ 2
          ∂(riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _)) = _
      rw [integral_riemannianBallProbability (g i) (hg i) (o i) R hR
        (fun x => ((g i).inner x (Geometry.Operator.gradFun (g i) (u i) x)
          (Geometry.Operator.gradFun (g i) (fun y => q i y β) x) - c β) ^ 2)]
      simp only [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul,
        ENNReal.toReal_inv, measureReal_def, div_eq_mul_inv, mul_comm]
    simpa only [heq] using henergy β
  have hlimit (β : Fin k) : Tendsto (fun i => ∫ x, φ i x * (a β i x * G β i x)
      ∂(μs i : Measure (K i))) atTop (𝓝 (c β * ∫ y, f y * D β (F (j y)) ∂μ)) := by
    have hh := tendsto_integral_continuous_coefficients_of_scalar_tests
      μs eC (a β) (G β) (A β) (c β) (ha β) (hG β) b μ j f hB
      (fun T => htests T T.continuous)
    apply hh.congr'
    apply Eventually.of_forall
    intro i
    apply integral_congr_ae
    filter_upwards [hb i] with x hx
    rw [hx]
  have hgreen (i : ℕ) : (∫ x : K i, ψ (q i x) * (g i).inner x
      (Geometry.Operator.gradFun (g i) (u i) x) (Geometry.Operator.gradFun (g i) (φ i) x)
      ∂(μs i : Measure (K i))) =
      -∑ β, ∫ x : K i, φ i x * (a β i x * G β i x) ∂(μs i : Measure (K i)) := by
    have hsub : riemannianBallOf (g i) (o i) R ⊆
        riemannianBallOf (g i) (o i) (2 * R) := fun x hx => hKU i
          (show riemannianEDistOf (g i) (o i) x < ENNReal.ofReal R from hx).le
    rw [integral_ballProbability_euclidean_weight_gradFun_eq_of_harmonic
      (g i) (hg i) (o i) hR ((hu i).mono hsub) ((hq i).mono hsub)
      (hharm i) (hφ i) (hφc i) (hφs i) hψ]
    congr 1
    simp_rw [Finset.mul_sum]
    apply integral_finsetSum
    intro β _
    exact ((((hφ i).continuous.comp continuous_subtype_val).mul
      ((a β i).continuous.mul (G β i).continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  have hh := (tendsto_finsetSum Finset.univ fun β _ => hlimit β).neg
  apply hh.congr'
  exact Eventually.of_forall fun i => (hgreen i).symm
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
