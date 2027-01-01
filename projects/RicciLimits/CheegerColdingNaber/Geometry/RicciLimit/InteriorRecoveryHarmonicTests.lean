/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.LocalInteriorRelaxedEnergyRecovery
import CheegerColdingNaber.Geometry.RicciLimit.HarmonicCrossTestLimit

/-! One interior smooth recovery sequence retains all harmonic coordinate tests. -/

universe v
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory NNReal
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry BonnetMyers _root_.Metric Filter _root_.Topology Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Every interior-supported relaxed-domain function has one smooth recovery
sequence on the original manifolds, with exact upper energy and all nonlinear
coordinate cross tests of the original harmonic Gram family. -/
theorem exists_local_ricci_interior_recovery_with_harmonic_tests
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) {R r b₀ : ℝ} (hR : 0 < R)
    (hr : 0 ≤ r) (hrb : r < b₀) (hb₀ : b₀ < R)
    (hRic : ∀ q : ℝ, 0 < q → ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (3 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {Z : Type v} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) R → Z)
    (he : ∀ i x y, edist (e i x) (e i y) =
      riemannianEDistOf (g i) (x : M i) (y : M i))
    (L : TopologicalSpace.NonemptyCompacts Z)
    (hL : Tendsto (fun i => hausdorffDist (range (e i)) (L : Set Z)) atTop (𝓝 0))
    (ν : ProbabilityMeasure Z) (hνL : (ν : Measure Z) (L : Set Z) = 1) (p : Z)
    {k : ℕ} (q : ∀ i, Fin k → M i → ℝ)
    (hq : ∀ i α, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (q i α)
      (riemannianBallOf (g i) (o i) (2 * R)))
    (hharm : ∀ i α x, x ∈ riemannianBallOf (g i) (o i) R →
      Geometry.Operator.laplacian (Geometry.Connection.LeviCivita (g i)) (g i) (q i α) x = 0)
    (Q : Fin k → Z → ℝ) (hQ : ∀ α, Continuous (Q α))
    (hclose : ∀ α, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x : riemannianClosedBallOf (g i) (o i) R, |q i α x - Q α (e i x)| < ε) :
    let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    let μ := (ν : Measure Z).comap (Subtype.val : L → Z)
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) R hR).map (e i))
      atTop (𝓝 ν) →
    Tendsto (fun i => e i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]; exact bot_le⟩) atTop (𝓝 p) →
    (∀ α β, Tendsto (fun i => (∫ x in riemannianBallOf (g i) (o i) R,
      ((g i).inner x (Geometry.Operator.gradFun (g i) (q i α) x)
        (Geometry.Operator.gradFun (g i) (q i β) x) - (if α = β then 1 else 0)) ^ 2
        ∂riemannianVolumeMeasure I (M i) (g i)) /
        (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) R))
      atTop (𝓝 0)) →
    ∀ f gmin : Lp ℝ 2 μ, IsMinimalRelaxedSlope μ f gmin →
    (∀ᵐ (y : L) ∂μ, r < dist p (y : Z) → f y = 0) →
    ∃ (a : ℕ → Lp ℝ 2 μ) (F : ℕ → Z → ℝ) (K : ℕ → ℝ≥0),
      (∀ m, LipschitzWith (K m) (F m)) ∧
      (∀ m, a m =ᵐ[μ] fun x => F m (x : Z)) ∧ Tendsto a atTop (𝓝 f) ∧
      ∃ u : ∀ i, M i → ℝ,
        (∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u i)) ∧ (∀ i, HasCompactSupport (u i)) ∧
        (∀ i, tsupport (u i) ⊆ riemannianBallOf (g i) (o i) b₀) ∧
        (∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
          (∫ x in riemannianBallOf (g i) (o i) R, Geometry.Operator.normGradSqFun (g i) (u i) x
            ∂riemannianVolumeMeasure I (M i) (g i)) /
            (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) R) ≤
              ‖gmin‖ ^ 2 + η) ∧
        ∃ b : ∀ i, Lp ℝ 2
          (riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _),
          (∀ i, b i =ᵐ[(riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _)]
            fun x : riemannianClosedBallOf (g i) (o i) R => u i x) ∧
          Tendsto (fun i => ‖b i‖) atTop (𝓝 ‖f‖) ∧
          (∀ Htest : Z → ℝ, Continuous Htest →
            Tendsto (fun i => ∫ x, b i x * Htest (e i x)
              ∂(riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _))
              atTop (𝓝 (∫ y : L, f y * Htest (y : Z) ∂μ))) ∧
          (∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ i in atTop,
          (∫⁻ x : riemannianClosedBallOf (g i) (o i) R,
            ‖u i x - F m (e i x)‖ₑ ^ 2
              ∂(riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _)) ≤
                ENNReal.ofReal ε) ∧
          ∀ α β, ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ →
            Tendsto (fun i => ∫ x : riemannianClosedBallOf (g i) (o i) R,
              ψ (q i β x) * (g i).inner x
                (Geometry.Operator.gradFun (g i) (q i α) x)
                (Geometry.Operator.gradFun (g i) (u i) x)
              ∂(riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _))
              atTop (𝓝 (-((if α = β then 1 else 0) *
                ∫ y : L, f y * deriv ψ (Q β (y : Z)) ∂μ))) := by
  classical
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hν hp hGram f gmin hmin hfzero
  obtain ⟨a, F, K, hF, hFa, ha, u, hu, huc, hus, henergy, b, hbRep, hbNorm, hbTests, hd⟩ :=
    exists_local_ricci_interior_relaxed_energy_recovery M g hg o hn hR hr hrb hb₀ hRic
      e he L hL ν hνL p hν hp f gmin hmin hfzero
  refine ⟨a, F, K, hF, hFa, ha, u, hu, huc, hus, henergy,
    b, hbRep, hbNorm, hbTests, hd, ?_⟩
  intro α β ψ hψ
  have hecont (i : ℕ) : Continuous (e i) := by
    let : LocallyCompactSpace H := I.locallyCompactSpace
    let : LocallyCompactSpace (M i) := ChartedSpace.locallyCompactSpace H (M i)
    let : RegularSpace (M i) := inferInstance
    let : PseudoMetricSpace (M i) := (g i).toPseudoMetricSpace
    exact (show Isometry (e i) from he i).continuous
  have hs (i : ℕ) : tsupport (u i) ⊆ riemannianBallOf (g i) (o i) R := by
    intro x hx
    exact (hus i hx).trans_le (ENNReal.ofReal_le_ofReal hb₀.le)
  have hbound : ∀ᶠ i in atTop, ‖b i‖ ≤ ‖f‖ + 1 :=
    (hbNorm.eventually (gt_mem_nhds (by linarith : ‖f‖ < ‖f‖ + 1))).mono
      fun _ hi => hi.le
  exact tendsto_nonlinear_harmonic_cross_pairing_of_scalar_tests M g hg o hR
    (fun i => q i α) (fun i => q i β) u (fun i => hq i α) (fun i => hq i β)
    (fun i => hharm i α) hu huc hs e hecont (hQ β) (hclose β)
    ((ν : Measure Z).comap (Subtype.val : L → Z)) (Subtype.val : L → Z) f
    (if α = β then 1 else 0) (hGram α β) b hbRep ⟨‖f‖ + 1, hbound⟩ hbTests ψ hψ
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
