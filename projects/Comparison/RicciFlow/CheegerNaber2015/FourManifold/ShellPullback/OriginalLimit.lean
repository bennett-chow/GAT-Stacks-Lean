/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ShellEmbedding.Cover
import RicciFlow.CheegerNaber2015.FourManifold.ShellPullback.Compact

/-! Smooth marked embeddings of the positive region of a codimension-four limit. -/
noncomputable section
open Manifold Metric Set Filter MeasureTheory WithLp
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry
open HarmonicRadius Metric.SplitCone Geometry.Riemannian Geometry.Curvature Tensor0SBundle
  Integral.Measure
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} (M : ℕ → Type) [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
  [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
  {Z : Type} [MetricSpace Z] [CompactSpace Z]

/-- On a compact part of the actual cone away from its axis, one sequence of smooth embeddings
captures all bounded original points marked in a fixed neighborhood. Their pullback metrics
converge through their first derivatives in every smooth fixed parameterization. -/
theorem exists_marked_C1_embeddings_off_codimensionFour_axis (hn : 4 ≤ n)
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ᶠ i in atTop, ∀ z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ δ i)
    {v : ℝ} (hv : 0 < v) (b : SplitCone (n - 4) Z) (S : SmoothAngularLink n (n - 4) 3 Z)
    {K : Set (positiveRegion (n - 4) Z)} (hK : IsCompact K) (hne : K.Nonempty) :
    letI := S.regionAtlas
    letI := S.regionManifold
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ᶠ i in atTop, ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 n) (M i) (g i)
      (riemannianBallOf (g i) (p i) 1)) → ∀ C : ExpandingPointedComparisons p b,
      ∃ (σ : ℕ → ℕ) (e : ∀ i, PartialDiffeomorph (𝓡 n) (𝓡 n)
          (positiveRegion (n - 4) Z) (M (σ i)) ∞) (d : ℝ), StrictMono σ ∧ 0 < d ∧
        (∀ i, K ⊆ (e i).source) ∧
        (∀ i, IsMetricApproximation S.regionMetric (g (σ i)) (e i) (1 / ((i:ℝ)+1))) ∧
        HasC1PullbackConvergence S.regionMetric (fun i => g (σ i)) (fun i => e i) K ∧
        TendstoUniformlyOn (fun i z => C.map (σ i) (e i z)) Subtype.val atTop K ∧
        (∀ i, ∀ z ∈ (e i).target, dist ((e i).symm z).val (C.map (σ i) z) < 2 / ((i:ℝ)+1)) ∧
        (∃ B : ℝ, ∀ i, ∀ z ∈ K, (riemannianEDistOf (g (σ i)) (e i z) (p (σ i))).toReal ≤ B) ∧
        ∀ D : ℝ, ∀ᶠ i in atTop, ∀ z, (riemannianEDistOf (g (σ i)) z (p (σ i))).toReal < D →
          C.map (σ i) z ∈ cthickening d (Subtype.val '' K) → z ∈ (e i).target := by
  let := S.regionAtlas
  let := S.regionManifold
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol C
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  let : LocallyCompactSpace (positiveRegion (n - 4) Z) :=
    (positiveRegion (n - 4) Z).isOpen.locallyCompactSpace
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hRic.and (hδ.eventually_lt_const zero_lt_one))
  let f (i : ℕ) := i + N
  have hf : StrictMono f := fun i j h => Nat.add_lt_add_right h _
  have hb i y : Real.sqrt (normSq0S (g (f i)) y 2 (metricRicciAt (g (f i)) y)) ≤ 1 := by
    have he := hN (f i) (Nat.le_add_left N i)
    exact (he.1 y).trans he.2.le
  let W := C.reindex f hf
  obtain ⟨T,σ,R,hσ,H⟩ := exists_regularChartCover_off_codimensionFour_axis
    (fun i => M (f i)) (fun i => g (f i)) hn (fun i => hg _) (fun i => p (f i))
    (hδ.comp hf.tendsto_atTop) (hf.tendsto_atTop.eventually hRic) hv b S
    (hK.image continuous_subtype_val) (by rintro _ ⟨z,_,rfl⟩; exact z.property)
    (hf.tendsto_atTop.eventually hvol) W
  obtain ⟨τ,e,d,hτ,hd,hsrc,hm,hC1,hcomp,hallmark,hbound,hbuf⟩ := H.exists_marked_C1_embeddings
    (fun i => hb (σ i)) (fun i => hg _) hK hne
  exact ⟨f ∘ σ ∘ τ,e,d,hf.comp (hσ.comp hτ),hd,hsrc,hm,hC1,hcomp,hallmark,hbound,hbuf⟩

end DifferentialGeometry
