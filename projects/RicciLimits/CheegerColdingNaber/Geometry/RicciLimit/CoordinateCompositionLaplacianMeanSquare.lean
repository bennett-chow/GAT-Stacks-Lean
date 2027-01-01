/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Metric.LaplacianEuclideanChain
import CheegerColdingNaber.Geometry.Measure.BallProbability
import CheegerColdingNaber.Geometry.Metric.GradientGramDerivative
import CheegerColdingNaber.MeasureTheory.ContinuousCoefficientStrongLimit
import CheegerColdingNaber.MeasureTheory.FiniteMeanSquareSum
import CheegerColdingNaber.Topology.UniformSpace.VaryingProperComposition

/-! Mean-square convergence of actual energies of smooth coordinate compositions. -/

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


/-- Actual normalized squared Gram convergence for smooth harmonic coordinates
gives mean-square convergence of the Laplacian of every smooth coordinate
composition to the transported ordinary Euclidean Laplacian. -/
theorem tendsto_coordinate_composition_laplacian_mean_square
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
    {Z : Type v} [MetricSpace Z] [CompactSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) R → Z)
    (he : ∀ i, Continuous (e i)) {F : Z → EuclideanSpace ℝ (Fin k)} (hF : Continuous F)
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x : riemannianClosedBallOf (g i) (o i) R, ‖q i x - F (e i x)‖ < ε)
    :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ α β, Tendsto (fun i => (∫ x in riemannianBallOf (g i) (o i) R,
      ((g i).inner x (Geometry.Operator.gradFun (g i) (fun y => q i y α) x)
        (Geometry.Operator.gradFun (g i) (fun y => q i y β) x) - if α = β then 1 else 0) ^ 2
        ∂riemannianVolumeMeasure I (M i) (g i)) /
        (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) R))
      atTop (𝓝 0)) →
    ∀ ψ : EuclideanSpace ℝ (Fin k) → ℝ, ContDiff ℝ ∞ ψ →
      Tendsto (fun i => ∫ x : riemannianClosedBallOf (g i) (o i) R,
        (Geometry.Operator.laplacian (Geometry.Connection.LeviCivita (g i)) (g i) (ψ ∘ q i) x -
          ∑ α, fderiv ℝ (fun z => fderiv ℝ ψ z (EuclideanSpace.single α 1))
            (F (e i x)) (EuclideanSpace.single α 1)) ^ 2
          ∂(riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _))
        atTop (𝓝 0) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hGram ψ hψ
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
  have hqc (i : ℕ) (α : Fin k) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => q i y α)
      (riemannianBallOf (g i) (o i) (2 * R)) :=
    (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).contDiff.contMDiff
      |>.comp_contMDiffOn (hq i)
  let D (α β : Fin k) (z : EuclideanSpace ℝ (Fin k)) :=
    fderiv ℝ (fun w => fderiv ℝ ψ w (EuclideanSpace.single α 1)) z
      (EuclideanSpace.single β 1)
  have hD (α β : Fin k) : Continuous (D α β) :=
    (((hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous_fderiv
      (by simp)).clm_apply continuous_const
  let A (α β : Fin k) : C(Z, ℝ) := ⟨D α β ∘ F, (hD α β).comp hF⟩
  let a (α β : Fin k) (i : ℕ) : C(K i, ℝ) :=
    ⟨fun x => D α β (q i x), (hD α β).comp (((hq i).continuousOn.mono (hKU i)).domRestrict)⟩
  let G (α β : Fin k) (i : ℕ) : C(K i, ℝ) :=
    ⟨fun x => (g i).inner x (Geometry.Operator.gradFun (g i) (fun y => q i y β) x)
      (Geometry.Operator.gradFun (g i) (fun y => q i y α) x),
      ((contMDiffOn_inner_gradFun (g i) (hU i) (hqc i β) (hqc i α)).continuousOn.mono
        (hKU i)).domRestrict⟩
  have ha (α β : Fin k) : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x, |a α β i x - A α β (eC i x)| < ε := by
    let FB : Z →ᵇ EuclideanSpace ℝ (Fin k) := BoundedContinuousFunction.mkOfCompact ⟨F, hF⟩
    have hh := Filter.eventually_uniformly_close_comp_of_bounded_range
      (fun i (x : K i) => q i x) (fun i x => F (e i x)) 0
      (C := ‖FB‖) (fun i x => by
        have hn := FB.norm_coe_le_norm (e i x)
        change ‖F (e i x)‖ ≤ ‖FB‖ at hn
        simpa only [dist_zero_right] using hn)
      (by simpa only [dist_eq_norm] using hclose) (hD α β)
    change ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x : K i, |D α β (q i x) - D α β (F (e i x))| < ε
    simpa only [Real.dist_eq] using hh
  have hG (α β : Fin k) : Tendsto (fun i => ∫ x,
      (G α β i x - if α = β then 1 else 0) ^ 2 ∂(μs i : Measure (K i)))
      atTop (𝓝 0) := by
    have heq (i : ℕ) : (∫ x, (G α β i x - if α = β then 1 else 0) ^ 2
        ∂(μs i : Measure (K i))) =
        (∫ x in riemannianBallOf (g i) (o i) R,
          ((g i).inner x (Geometry.Operator.gradFun (g i) (fun y => q i y β) x)
            (Geometry.Operator.gradFun (g i) (fun y => q i y α) x) -
              if α = β then 1 else 0) ^ 2 ∂riemannianVolumeMeasure I (M i) (g i)) /
          (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) R) := by
      change (∫ x : riemannianClosedBallOf (g i) (o i) R,
        ((g i).inner x (Geometry.Operator.gradFun (g i) (fun y => q i y β) x)
          (Geometry.Operator.gradFun (g i) (fun y => q i y α) x) -
            if α = β then 1 else 0) ^ 2
          ∂(riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _)) = _
      rw [integral_riemannianBallProbability (g i) (hg i) (o i) R hR
        (fun x => ((g i).inner x (Geometry.Operator.gradFun (g i) (fun y => q i y β) x)
          (Geometry.Operator.gradFun (g i) (fun y => q i y α) x) -
            if α = β then 1 else 0) ^ 2)]
      simp only [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul,
        ENNReal.toReal_inv, measureReal_def, div_eq_mul_inv, mul_comm]
    simpa only [heq, eq_comm] using hGram β α
  let err (α β : Fin k) (i : ℕ) : C(K i, ℝ) :=
    a α β i * G α β i - (if α = β then (1 : ℝ) else 0) • (A α β).comp (eC i)
  have herr (α β : Fin k) : Tendsto (fun i => ∫ x, (err α β i x) ^ 2
      ∂(μs i : Measure (K i))) atTop (𝓝 0) := by
    exact tendsto_integral_sq_continuous_product_sub μs eC (a α β) (G α β)
      (A α β) (if α = β then 1 else 0) (ha α β) (hG α β)
  have ht := tendsto_integral_sq_finite_sum_zero μs
    (fun α i => ∑ β, err α β i)
    (fun α => by
      simpa only [ContinuousMap.sum_apply] using!
        tendsto_integral_sq_finite_sum_zero μs (err α) (herr α))
  have hsum (i : ℕ) (x : K i) :
      (∑ α, (∑ β, err α β i) x) =
        Geometry.Operator.laplacian (Geometry.Connection.LeviCivita (g i)) (g i)
          (ψ ∘ q i) x -
          ∑ α, fderiv ℝ (fun z => fderiv ℝ ψ z (EuclideanSpace.single α 1))
            (F (e i x)) (EuclideanSpace.single α 1) := by
    rw [laplacian_comp_euclidean_eq_sum (Geometry.Connection.LeviCivita (g i))
      (g i) (q i) (hU i) (hq i) hψ (hKU i x.property)]
    simp only [hLap i _ x (hKU i x.property), mul_zero, zero_add,
      ContinuousMap.sum_apply]
    change (∑ α, ∑ β, (D α β (q i x) * G α β i x -
      (if α = β then 1 else 0) * D α β (F (e i x)))) = _
    simp only [Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rfl
  simpa only [hsum] using! ht
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
