/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundZoomLimit
import RicciFlow.Bamler.MetricFlow.PairTimewiseProbability
import RicciFlow.Bamler.MetricFlow.PairTimewiseSubsequenceCompact
import RicciFlow.Bamler.MetricFlow.ChangeOfBasepointCompact
import RicciFlow.MeasureTheory.Measure.SupportConvergence
import RicciFlow.MeasureTheory.WassersteinOne.PrimalTopology

/-! # Euclidean embeddings of supported limits of magnified round slices -/
noncomputable section
open Set Filter Topology Metric MeasureTheory Bamler
open Bamler.MetricFlow Bamler.MetricFlowPair
open scoped ENNReal Topology
universe u v
namespace BryantBlueprint.SphericalEnd

/-- Weak convergence of the actual probability measures supplies approximants to
every point of the full-support limit. No lower bound on source balls is required
for this direction of inclusion. -/
theorem exists_isometry_of_weak_roundZoom_limit
    {X : ℕ → Type*} [∀ n, MetricSpace (X n)] [∀ n, MeasurableSpace (X n)]
    {Y Z : Type*} [MetricSpace Y] [CompleteSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (s : ℕ → Iio (0 : ℝ)) (k : ℕ → ℝ) (hk : ∀ n, 0 < k n)
    (hr : Tendsto (fun n => k n * sliceRadius (s n)) atTop atTop)
    (φ : ∀ n, X n → RoundCylinder)
    (hφ : ∀ n x y, dist x y = k n * roundCylinderLength (s n) (φ n x) (φ n y))
    (g : ∀ n, X n → Z) (hg : ∀ n, Isometry (g n)) (hm : ∀ n, Measurable (g n))
    (e : Y → Z) (he : Isometry e) (ν : ∀ n, ProbabilityMeasure (X n)) (μ : ProbabilityMeasure Y)
    (hfull : (μ : Measure Y).support = univ)
    (hlim : Tendsto (fun n => (ν n).map (g n)) atTop (𝓝 (μ.map e))) :
    ∃ j : Y → Euc 4, Isometry j ∧ IsClosed (range j) := by
  have : Nonempty Y := nonempty_of_isProbabilityMeasure μ.toMeasure
  have hsupp (y : Y) : e y ∈ (μ.map e : Measure Z).support := by
    rw [ProbabilityMeasure.toMeasure_map,Measure.support_map_of_isClosedEmbedding _
      he.isClosedEmbedding,hfull]
    exact ⟨y,mem_univ _,rfl⟩
  choose a ha using fun y => ProbabilityMeasure.exists_tendsto_points_of_mem_support_map_limit
    ν g hm hlim (hsupp y)
  obtain ⟨j,hj⟩ := exists_isometry_of_roundZoom_distances s k hk hr (fun n y => φ n (a y n))
    (fun x y => by
      have h := (ha x).dist (ha y)
      simpa only [(hg _).dist_eq,he.dist_eq,hφ] using h)
  exact ⟨j,hj,hj.isClosedEmbedding.isClosed_range⟩

/-- The same result for a retained time of Bamler's native correspondence. -/
theorem exists_isometry_of_retained_roundZoom
    {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
    {C : Correspondence.{u, v} (fun o => (P o).flow) A}
    (h : ConvergesWithinOnCompacts P C J) {T : ℝ} (hT : ∀ o, T ∈ C.times o) (hJ : T ∈ J)
    [SecondCountableTopology (C.Space ⟨T, C.subset_ambient none (hT _)⟩)]
    (s : ℕ → Iio (0 : ℝ)) (k : ℕ → ℝ) (hk : ∀ n, 0 < k n)
    (hr : Tendsto (fun n => k n * sliceRadius (s n)) atTop atTop)
    (φ : ∀ n, (P (some n)).flow.Slice ⟨T, C.subset_domain (some n) (hT _)⟩ → RoundCylinder)
    (hφ : ∀ n x y, dist x y = k n * roundCylinderLength (s n) (φ n x) (φ n y)) :
    ∃ e : (P none).flow.Slice ⟨T, C.subset_domain none (hT _)⟩ → Euc 4,
      Isometry e ∧ IsClosed (range e) := by
  have hconv := h.strictlyConvergesWithin_probability hT hJ
  let τ (o : Option ℕ) : (P o).times := ⟨T, C.subset_domain o (hT o)⟩
  apply exists_isometry_of_weak_roundZoom_limit
    (X := fun n => (P (some n)).flow.Slice (τ (some n)))
    (Y := (P none).flow.Slice (τ none)) (Z := C.Space ⟨T, C.subset_ambient none (hT _)⟩)
    s k hk hr φ hφ
    (fun n => C.embedding (some n) ⟨T,hT _⟩) (fun n => C.isometry_embedding (some n) _)
    (fun n => C.measurable_embedding (some n) _) (C.embedding none ⟨T,hT _⟩)
    (C.isometry_embedding none _) (fun n => (P (some n)).conjugate.probability (τ (some n)))
    ((P none).conjugate.probability (τ none)) ((P none).fullSupport _)
  exact ProbabilityMeasure.tendsto_of_wassersteinOnePrimal_tendsto_zero hconv

end BryantBlueprint.SphericalEnd
