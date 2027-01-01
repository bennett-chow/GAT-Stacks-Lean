/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedLimitPoint
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedWeakMarking
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedDistance

/-! # Isometric realization of the entire translated product in the original weak slice -/
noncomputable section
open Set Filter Manifold Topology TopologicalSpace Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open scoped Topology Manifold ContDiff
universe u v
namespace BryantBlueprint.SteadyTranslation
variable {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {J : Set ℝ}
  (C : Correspondence.{u, v} F J) (μ : ∀ o, (F o).ConjugateHeatFlow)

/-- A single weak marking for every physical label, with exact global distances.
Every label is recovered by actual measured convergence in the given correspondence. -/
theorem exists_weak_isometric_marking_of_rows {s : ℝ} (hs : ∀ o, s ∈ C.times o)
    (hμ : C.StrictlyConvergesWithin hs (fun o => (μ o).probability (retainedSliceTime C hs o)))
    {X : Type*} [MetricSpace X] [SeparableSpace X]
    (z : ∀ n, X → (F (some n)).Slice (retainedSliceTime C hs (some n)))
    (hrows : ∀ x, TranslatedRowBounds C μ hs (fun n => z n x))
    (hdist : ∀ x y, Tendsto (fun n => dist (z n x) (z n y)) atTop (𝓝 (dist x y))) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ j : X → (F none).Slice (retainedSliceTime C hs none),
      Isometry j ∧ ∀ x, Tendsto (fun n => C.embedding (some (κ n)) ⟨s, hs _⟩ (z (κ n) x))
        atTop (𝓝 (C.embedding none ⟨s, hs none⟩ (j x))) := by
  let G := fun n x => C.embedding (some n) ⟨s, hs _⟩ (z n x)
  let e := C.embedding none ⟨s, hs none⟩
  have hG (x y : X) : Tendsto (fun n => dist (G n x) (G n y)) atTop (𝓝 (dist x y)) := by
    simpa only [G, (C.isometry_embedding _ _).dist_eq] using hdist x y
  have hsub (p : X) (σ : ℕ → ℕ) (hσ : StrictMono σ) :=
    exists_weak_point_of_translated_rows_along C μ hs hμ (fun n => z n p) (hrows p) σ hσ
  obtain ⟨κ, hκ, j, hj, _, _⟩ := exists_locally_isometric_weak_marking e
    (C.isometry_embedding _ _) G hsub (fun p => ⟨1, one_pos, fun x _ y _ => hG x y⟩)
  refine ⟨κ, hκ, j, Isometry.of_dist_eq ?_, hj⟩
  intro x y
  have h := tendsto_nhds_unique ((hj x).dist (hj y)) ((hG x y).comp hκ.tendsto_atTop)
  exact ((C.isometry_embedding none ⟨s,hs none⟩).dist_eq _ _).symm.trans h

/-- The same native marking, starting with genuine physical hypersurface extension
charts, compact-ball metric comparison, and the heat row lower bounds.
Distances through the whole ambient stage come from the compact-ball argument. -/
theorem exists_weak_isometric_marking_of_translated_metrics {s : ℝ} (hs : ∀ o, s ∈ C.times o)
    (hμ : C.StrictlyConvergesWithin hs (fun o => (μ o).probability (retainedSliceTime C hs o)))
    {E E' H H' X M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
    {A : ModelWithCorners ℝ E H} {B : ModelWithCorners ℝ E' H'}
    [MetricSpace X] [SeparableSpace X] [ChartedSpace H X] [IsManifold A ∞ X]
    [PreconnectedSpace X] [TopologicalSpace M] [ChartedSpace H' M] [IsManifold B ∞ M]
    [T2Space M] [PreconnectedSpace M] (g : SmoothRiemannianMetric A X)
    (G : ℕ → SmoothRiemannianMetric B M) (φ : ℕ → PartialDiffeomorph A B X M ∞)
    (hc : ∀ p R, IsCompact (riemannianClosedBallOf g p R))
    (hX : ∀ x y, dist x y = (riemannianEDistOf g x y).toReal)
    (hquad : ∀ K : Set X, IsCompact K → ∀ L : ℝ, 1 < L → ∀ᶠ n in atTop,
      K ⊆ (φ n).source ∧ ∀ x ∈ K, ∀ v : TangentSpace A x,
        let w := mfderiv A B (φ n) x v
        g.inner x v v ≤ L ^ 2 * (G n).inner (φ n x) w w ∧
          (G n).inner (φ n x) w w ≤ L ^ 2 * g.inner x v v)
    (e : ∀ n, M → (F (some n)).Slice (retainedSliceTime C hs (some n)))
    (he : ∀ n x y, dist (e n x) (e n y) = (riemannianEDistOf (G n) x y).toReal)
    (hrows : ∀ x, TranslatedRowBounds C μ hs (fun n => e n (φ n x))) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ j : X → (F none).Slice (retainedSliceTime C hs none),
      Isometry j ∧ ∀ x, Tendsto (fun n =>
        C.embedding (some (κ n)) ⟨s, hs _⟩ (e (κ n) (φ (κ n) x))) atTop
        (𝓝 (C.embedding none ⟨s, hs none⟩ (j x))) := by
  apply exists_weak_isometric_marking_of_rows C μ hs hμ (fun n x => e n (φ n x)) hrows
  intro x y
  simpa only [he, hX] using tendsto_translated_ambient_distance g G φ hc hquad x y

end BryantBlueprint.SteadyTranslation
