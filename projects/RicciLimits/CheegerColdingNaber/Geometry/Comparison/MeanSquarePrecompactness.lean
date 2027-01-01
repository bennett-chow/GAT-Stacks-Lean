/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.ApproximationRate
import CheegerColdingNaber.MeasureTheory.MeanSquareCompactness

/-! Actual bounded-energy Ricci functions admit fixed ambient mean-square approximants. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Metric Filter
open scoped Manifold ContDiff ENNReal NNReal ProbabilityTheory Topology
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Integral.Measure BonnetMyers
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Uniformly bounded local C1 functions with a common normalized gradient-energy
bound admit fixed ambient mean-square approximants along one subsequence, through
the original prescribed compact realization. -/
theorem exists_riemannian_function_subseq_mean_square_approximants
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) {q R r₀ ρ B Λ : ℝ}
    (hq : 0 ≤ q) (hR : 0 < R) (hr₀ : 0 < r₀) (hρ : R + 6 * r₀ < ρ)
    (hRic : ∀ i, RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (f : ∀ i, M i → ℝ)
    (hf : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) 1 (f i) (riemannianBallOf (g i) (o i) ρ))
    (hB : 0 ≤ B) (hfB : ∀ i x, x ∈ riemannianBallOf (g i) (o i) ρ → |f i x| ≤ B)
    (hΛ : 0 ≤ Λ)
    {Z : Type*} [PseudoMetricSpace Z] [CompactSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) R → Z)
    (he : ∀ i x y, edist (e i x) (e i y) =
      riemannianEDistOf (g i) (x : M i) (y : M i)) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ i, (∫⁻ y, ENNReal.ofReal ((g i).inner y (Geometry.Operator.gradFun (g i) (f i) y)
      (Geometry.Operator.gradFun (g i) (f i) y))
      ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) (R + 6 * r₀)]) ≤
        ENNReal.ofReal Λ) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G : ℕ → Z → ℝ,
      (∀ m, Continuous (G m)) ∧ (∀ m z, |G m z| ≤ B) ∧
      ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ᶠ i in atTop,
        (∫⁻ x : riemannianClosedBallOf (g (φ i)) (o (φ i)) R,
          ‖f (φ i) x - G m (e (φ i) x)‖ₑ ^ 2
          ∂(riemannianBallProbability (g (φ i)) (hg (φ i)) (o (φ i)) R hR :
            Measure (riemannianClosedBallOf (g (φ i)) (o (φ i)) R))) ≤ ENNReal.ofReal ε := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro henergy
  let d := Module.finrank ℝ E - 1
  let N := (Real.exp (q * (d : ℝ) * (7 * r₀)) * (42 : ℝ) ^ Module.finrank ℝ E) ^ 2
  let D := hyperbolicRadialVolume q d (R + 6 * r₀) / hyperbolicRadialVolume q d R
  let C := 32 * (2 : ℝ) ^ d * Real.exp (q * (d : ℝ) * (4 * r₀)) * N * D ^ 2 * Λ
  have hC : 0 ≤ C := by dsimp only [C, N]; positivity
  let r : ℕ → ℝ := fun m => r₀ / ((m : ℝ) + 1)
  have hr (m : ℕ) : 0 < r m := by dsimp [r]; positivity
  have hrr (m : ℕ) : r m ≤ r₀ := by
    apply div_le_self hr₀.le
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hrlim : Tendsto r atTop (𝓝 0) := by
    simpa only [r, mul_one_div, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r₀
  let δ := fun m => C * (r m) ^ 2
  have hδ (m : ℕ) : 0 ≤ δ m := mul_nonneg hC (sq_nonneg _)
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : 2 ≠ 0), mul_zero] using (hrlim.pow 2).const_mul C
  let μ := fun i => riemannianBallProbability (g i) (hg i) (o i) R hR
  choose A hAL hAB hAE using fun i m =>
    exists_lipschitz_ambient_riemannianBall_approximation_of_energy_bound (g i) (hg i) hn
      hq hR (hr m) (hrr m) hρ (hRic i) (o i) (hf i) hB (hfB i) (henergy i) (e i) (he i)
  obtain ⟨φ, hφ, G, hG, hGB, _, happ⟩ :=
    MeasureTheory.exists_subseq_uniformly_approximable_in_mean_square μ e
      (fun i x => f i x) A hAL hAB hδ hδlim hAE
  exact ⟨φ, hφ, G, fun m => (hG m).continuous, hGB, happ⟩

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
