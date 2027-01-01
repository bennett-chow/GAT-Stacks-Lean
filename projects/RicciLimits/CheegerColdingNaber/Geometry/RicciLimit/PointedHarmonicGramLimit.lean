/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.ConstructedHarmonicGramLimit
import CheegerColdingNaber.Topology.MetricSpace.PointedRealizationFamily

/-! Pointed normalization of constructed harmonic coordinate limits. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal BigOperators
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature
  Integral.Measure Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- The original harmonic Gram data construct a common pointed limit with
all coordinates zero at the limiting basepoint. Sharp Euclidean and unit
scalar-direction bounds persist on the same refined subsequence. -/
theorem exists_pointed_optimal_harmonic_gram_realization_limit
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
    {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) 1 → Z)
    (he : ∀ i x y, edist (e i x) (e i y) = riemannianEDistOf (g i) (x : M i) (y : M i))
    (S : TopologicalSpace.NonemptyCompacts Z)
    (hHaus : Tendsto (fun i => Metric.hausdorffDist (range (e i)) (S : Set Z))
      atTop (𝓝 0)) :
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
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
      ∀ j, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
        ∀ x : riemannianClosedBallOf (g (φ i)) (o (φ i)) 1,
          |u (φ i) j x - u (φ i) j (o (φ i)) - F j (e (φ i) x)| < ε := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  intro hGi hG
  obtain ⟨φ, hφ, F, hF, hvec, hdir, happ⟩ :=
    exists_optimal_harmonic_gram_realization_limit M g hg o hn κ hκ hκzero
      hRic u hu hharm e he S hHaus hGi hG
  let oc (i : ℕ) : riemannianClosedBallOf (g i) (o i) 1 := ⟨o i, by
    change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal 1
    rw [riemannianEDistOf_self]
    exact bot_le⟩
  have himage (i : ℕ) : IsCompact (range (e i)) := by
    let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
    let : LocallyCompactSpace H := I.locallyCompactSpace
    let : LocallyCompactSpace (M i) := ChartedSpace.locallyCompactSpace H (M i)
    let : RegularSpace (M i) := inferInstance
    let : PseudoMetricSpace (M i) := (g i).toPseudoMetricSpace
    let : CompactSpace (riemannianClosedBallOf (g i) (o i) 1) :=
      isCompact_iff_compactSpace.mp ((hg i).closedEBall_isCompact (o i) 1)
    have hiso : Isometry (e i) := fun x y => he i x y
    exact isCompact_range hiso.continuous
  obtain ⟨O, hO, ψ, hψ, hpoint, hzero, hclose⟩ :=
    exists_pointed_subseq_of_centered_realization_limits
      (fun i => e (φ i)) (fun i => oc (φ i)) (fun i => himage (φ i)) S
      (hHaus.comp hφ.tendsto_atTop)
      (fun i j x => u (φ i) j x - u (φ i) j (o (φ i))) F
      (fun j => (hF j).continuous) (fun _ _ => sub_self _) happ
  exact ⟨O, hO, φ ∘ ψ, hφ.comp hψ, F, hpoint, hzero, hF, hvec, hdir, hclose⟩
end DifferentialGeometry
