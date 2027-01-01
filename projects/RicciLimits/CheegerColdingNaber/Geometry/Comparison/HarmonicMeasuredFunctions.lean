/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.HarmonicGradient
import CheegerColdingNaber.Geometry.Comparison.RicciMeasuredFunctions

/-! Measured compactness of actual locally bounded harmonic functions. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal Topology
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry BonnetMyers _root_.Metric Filter _root_.Topology GromovHausdorff
open Geometry.Operator Integral.Measure MeasureTheory
open scoped NNReal ProbabilityTheory
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Actual local harmonicity and uniform oscillation bounds produce a measured
subsequential function limit and its original normalized moments. -/
theorem exists_measured_riemannian_function_subseq_of_harmonic_bound
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {q R ρ A c : ℝ} (hq : 0 ≤ q) (hR : 0 < R) (hρ : 3 * R < ρ) (hA : 0 ≤ A)
    (hRic : ∀ i, RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (f : ∀ i, M i → ℝ)
    (hf : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f i) (riemannianBallOf (g i) (o i) (4 * ρ)))
    (hbound : ∀ i x, x ∈ riemannianBallOf (g i) (o i) (4 * ρ) → |f i x - c| ≤ A)
    (hharm : ∀ i x, x ∈ riemannianBallOf (g i) (o i) (4 * ρ) →
      laplacian (Geometry.Connection.LeviCivita (g i)) (g i) (f i) x = 0) :
    let K : ℝ≥0 := ⟨2 * Real.sqrt (chengYauEnergyConstant (Module.finrank ℝ E)) * A * (ρ⁻¹ + q),
      mul_nonneg (mul_nonneg (by positivity) hA) (add_nonneg (inv_nonneg.mpr
        (le_of_lt (lt_of_le_of_lt (by positivity) hρ))) hq)⟩
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompactSpace Z),
        let : MeasurableSpace Z := borel Z
        let : BorelSpace Z := ⟨rfl⟩
        ∃ (e : ∀ n, riemannianClosedBallOf (g (σ n)) (o (σ n)) R → Z),
          (∀ n x y, edist (e n x) (e n y) =
            riemannianEDistOf (g (σ n)) (x : M (σ n)) (y : M (σ n))) ∧
          ∃ (L : TopologicalSpace.NonemptyCompacts Z) (ν : ProbabilityMeasure Z) (F : Z → ℝ),
            Tendsto (fun n => hausdorffDist (range (e n)) (L : Set Z)) atTop (𝓝 0) ∧
            Tendsto (fun n => (riemannianBallProbability (g (σ n)) (hg (σ n))
              (o (σ n)) R hR).map (e n)) atTop (𝓝 ν) ∧
            (ν : Measure Z) (L : Set Z) = 1 ∧
            LipschitzWith K F ∧ (∀ z, |F z| ≤ K * R) ∧
            (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
              ∀ x : riemannianClosedBallOf (g (σ n)) (o (σ n)) R,
                |f (σ n) x - f (σ n) (o (σ n)) - F (e n x)| < ε) ∧
            Tendsto (fun n => ∫ x, f (σ n) x - f (σ n) (o (σ n))
              ∂(riemannianVolumeMeasure I (M (σ n)) (g (σ n)))[|
                riemannianBallOf (g (σ n)) (o (σ n)) R]) atTop
              (𝓝 (∫ z, F z ∂(ν : Measure Z))) ∧
            Tendsto (fun n => ∫ x, (f (σ n) x - f (σ n) (o (σ n))) ^ 2
              ∂(riemannianVolumeMeasure I (M (σ n)) (g (σ n)))[|
                riemannianBallOf (g (σ n)) (o (σ n)) R]) atTop
              (𝓝 (∫ z, F z ^ 2 ∂(ν : Measure Z))) := by
  have hρpos : 0 < ρ := lt_of_lt_of_le (by positivity : 0 < 3 * R) hρ.le
  let K : ℝ≥0 := ⟨2 * Real.sqrt (chengYauEnergyConstant (Module.finrank ℝ E)) * A * (ρ⁻¹ + q),
    by positivity⟩
  have hsmall (i : ℕ) : riemannianBallOf (g i) (o i) ρ ⊆
      riemannianBallOf (g i) (o i) (4 * ρ) :=
    riemannianBallOf_mono (g i) (o i) (by linarith)
  apply exists_measured_riemannian_function_subseq_of_gradient_bound M g hg o hq hR hρ hRic f
    (fun i => ((hf i).mono (hsmall i)).of_le (by simp)) (K := K)
  intro i x hx
  have hb := normGradSq_le_chengYau_of_harmonic_bound (g i) (hg i) (o i) hρpos hq hA
    (hf i) (hbound i) (hharm i) (fun z _ => hRic i z)
    (show x ∈ riemannianClosedBallOf (g i) (o i) ρ from
      (show riemannianEDistOf (g i) (o i) x < ENNReal.ofReal ρ from hx).le)
  apply Real.sqrt_le_iff.mpr
  refine ⟨K.coe_nonneg, ?_⟩
  change normGradSqFun (g i) (f i) x ≤ (K : ℝ) ^ 2
  apply hb.trans
  have hC := (chengYauEnergyConstant_pos (NeZero.pos (Module.finrank ℝ E))).le
  change _ ≤ (2 * Real.sqrt (chengYauEnergyConstant (Module.finrank ℝ E)) * A * (ρ⁻¹ + q)) ^ 2
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC]
  have hnon : 0 ≤ 8 * chengYauEnergyConstant (Module.finrank ℝ E) * A ^ 2 * ρ⁻¹ * q := by
    positivity
  nlinarith

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
