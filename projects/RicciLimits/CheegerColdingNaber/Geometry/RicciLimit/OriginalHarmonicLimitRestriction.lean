/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.OriginalHarmonicLimitSlope
import CheegerColdingNaber.Topology.MetricSpace.LipschitzExtensionNearCompact

/-! The actual compact limit retains a unit lower bound on its Lipschitz constant. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Every Lipschitz constant of the actual restriction to a compact Hausdorff
limit is at least one. The ambient extension need not have the sharp constant;
a new extension with the restriction's constant is constructed and compared
on the actual source images using their Hausdorff distance. -/
theorem one_le_lipschitzOn_of_original_harmonic_hausdorff_limit
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    (κ : ℕ → ℝ) (hκ : ∀ i, 0 ≤ κ i) (hκzero : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 2)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-κ i)))
    (u : ∀ i, M i → ℝ)
    (hu : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u i) (riemannianBallOf (g i) (o i) 2))
    (hharm : ∀ i x, x ∈ riemannianBallOf (g i) (o i) 2 →
      laplacian (LeviCivita (g i)) (g i) (u i) x = 0)
    {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) 1 → Z)
    (he : ∀ i x y, edist (e i x) (e i y) = riemannianEDistOf (g i) (x : M i) (y : M i))
    {F : Z → ℝ} {A K : ℝ≥0} (hF : LipschitzWith A F)
    (S : TopologicalSpace.NonemptyCompacts Z) (hFS : LipschitzOnWith K F (S : Set Z))
    (hHaus : Tendsto (fun i => Metric.hausdorffDist (range (e i)) (S : Set Z))
      atTop (𝓝 0))
    (δ : ℕ → ℝ) (hδzero : Tendsto δ atTop (𝓝 0))
    (hclose : ∀ i x, |F (e i x) - u i x| ≤ δ i) :
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    (∀ i, IntegrableOn (fun x => (normGradSqFun (g i) (u i) x - 1) ^ 2)
      (riemannianBallOf (g i) (o i) 2) (riemannianVolumeMeasure I (M i) (g i))) →
    (∀ i, (∫ x in riemannianBallOf (g i) (o i) 2,
      (normGradSqFun (g i) (u i) x - 1) ^ 2 ∂riemannianVolumeMeasure I (M i) (g i)) ≤
      (κ i) ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
        (riemannianBallOf (g i) (o i) 2)) →
    1 ≤ (K : ℝ) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  intro hGi hG
  obtain ⟨G, hGLip, _, hdist⟩ := hFS.exists_extension_abs_sub_le_infDist
    hF S.isCompact S.nonempty
  let d (i : ℕ) := Metric.hausdorffDist (range (e i)) (S : Set Z)
  have herr : Tendsto (fun i => δ i + ((A : ℝ) + K) * d i) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using hδzero.add (hHaus.const_mul ((A : ℝ) + K))
  apply one_le_lipschitz_of_original_harmonic_realization
    M g hg o hn κ hκ hκzero hRic u hu hharm e he hGLip
    (fun i => δ i + ((A : ℝ) + K) * d i) herr _ hGi hG
  intro i x
  have hne : (range (e i)).Nonempty := ⟨e i x, mem_range_self x⟩
  have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hne S.nonempty
    (isCompact_univ.isBounded.subset (subset_univ _)) S.isCompact.isBounded
  have hd := Metric.infDist_le_hausdorffDist_of_mem (mem_range_self x) hfin
  have hGF : |G (e i x) - F (e i x)| ≤ ((A : ℝ) + K) * d i :=
    (hdist (e i x)).trans (mul_le_mul_of_nonneg_left hd (by positivity))
  calc
    |G (e i x) - u i x| ≤ |G (e i x) - F (e i x)| + |F (e i x) - u i x| :=
      abs_sub_le _ _ _
    _ ≤ ((A : ℝ) + K) * d i + δ i := add_le_add hGF (hclose i x)
    _ = _ := by ring
end DifferentialGeometry
