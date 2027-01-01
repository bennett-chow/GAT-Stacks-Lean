/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.RicciL2Limit
import CheegerColdingNaber.Geometry.Comparison.RicciMeasuredSupport
import CheegerColdingNaber.Geometry.Comparison.ApproximationRate

/-! Actual bounded scalar Rellich compactness with full-support measured realizations. -/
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

/-- Actual bounded local-energy compactness, including construction of the measured realization. -/
theorem exists_measured_riemannian_function_L2_subseq_of_bounded_energy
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
    : let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
      let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
      (∀ i, (∫⁻ y, ENNReal.ofReal ((g i).inner y (Geometry.Operator.gradFun (g i) (f i) y)
        (Geometry.Operator.gradFun (g i) (f i) y))
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) (R + 6 * r₀)]) ≤
          ENNReal.ofReal Λ) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompactSpace Z),
          let : MeasurableSpace Z := borel Z
          let : BorelSpace Z := ⟨rfl⟩
          ∃ (e : ∀ i, riemannianClosedBallOf (g (φ i)) (o (φ i)) R → Z),
            (∀ i x y, edist (e i x) (e i y) =
              riemannianEDistOf (g (φ i)) (x : M (φ i)) (y : M (φ i))) ∧
            ∃ (L : TopologicalSpace.NonemptyCompacts Z) (ν : ProbabilityMeasure Z),
              Tendsto (fun i => hausdorffDist (Set.range (e i)) (L : Set Z)) atTop (𝓝 0) ∧
              Tendsto (fun i => (riemannianBallProbability (g (φ i)) (hg (φ i))
                (o (φ i)) R hR).map (e i)) atTop (𝓝 ν) ∧
              (ν : Measure Z) (L : Set Z) = 1 ∧ (ν : Measure Z).support = (L : Set Z) ∧
              ∃ (G : ℕ → Z → ℝ) (F : Lp ℝ 2 (ν : Measure Z)),
                (∀ m, Continuous (G m)) ∧ (∀ m z, |G m z| ≤ B) ∧
                Tendsto (fun m => eLpNorm (fun z => G m z - F z) 2 (ν : Measure Z))
                  atTop (𝓝 0) ∧
                ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ i in atTop,
                  (∫⁻ x : riemannianClosedBallOf (g (φ i)) (o (φ i)) R,
                    ‖f (φ i) x - G m (e i x)‖ₑ ^ 2
                    ∂(riemannianBallProbability (g (φ i)) (hg (φ i)) (o (φ i)) R hR :
                      Measure (riemannianClosedBallOf (g (φ i)) (o (φ i)) R))) ≤
                        ENNReal.ofReal ε := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro henergy
  obtain ⟨σ, hσ, Z, mZ, cZ, h⟩ :=
    exists_measured_riemannianBall_subseq_with_full_support M g hg o hq hR hRic
  let : MeasurableSpace Z := borel Z
  let : BorelSpace Z := ⟨rfl⟩
  obtain ⟨e, he, L, ν, hL, hν, hνL, hsupp⟩ := h
  obtain ⟨τ, hτ, G, F, hG, hGB, hF, herr⟩ :=
    exists_riemannian_function_subseq_L2_limit_of_bounded_energy
      (fun i => M (σ i)) (fun i => g (σ i)) (fun i => hg (σ i)) (fun i => o (σ i)) hn
      hq hR hr₀ hρ (fun i => hRic (σ i)) (fun i => f (σ i)) (fun i => hf (σ i))
      hB (fun i => hfB (σ i)) hΛ e he ν (fun i => henergy (σ i)) hν
  exact ⟨σ ∘ τ, hσ.comp hτ, Z, mZ, cZ, (fun i => e (τ i)), (fun i => he (τ i)),
    L, ν, hL.comp hτ.tendsto_atTop, hν.comp hτ.tendsto_atTop, hνL, hsupp,
    G, F, hG, hGB, hF, herr⟩

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
end
