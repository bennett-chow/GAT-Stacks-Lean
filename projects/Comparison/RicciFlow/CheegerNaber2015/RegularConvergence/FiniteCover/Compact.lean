import RicciFlow.CheegerNaber2015.RegularConvergence.FiniteCover.Assemble

/-! Simultaneous genuine harmonic charts on a compact set of Euclidean-tangent points. -/
noncomputable section
open Manifold Metric Set Filter
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Curvature Tensor0SBundle
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u
variable {n : ℕ} {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (𝓡 n) (M i))]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
  {Y : Type*} [MetricSpace Y] [ProperSpace Y] {U : TopologicalSpace.Opens Y}
  [ChartedSpace (Euc n) U] [IsManifold (𝓡 n) ∞ U]
  [SigmaCompactSpace U] [ConnectedSpace U] [T2Space (TangentBundle (𝓡 n) U)]

/-- Fixed prescribed pointed comparisons on a sequence of complete manifolds with
vanishing Ricci norm supply a simultaneous aligned harmonic-coordinate cover of any
compact set of regular points. The finite net uses the original compact set as marks. -/
theorem exists_regularChartCover_of_euclidean_tangents (hn : 2 ≤ n)
    (q : SmoothRiemannianMetric (𝓡 n) U)
    (hq : ∀ y : U, ∃ V ∈ 𝓝 y, ∀ z ∈ V, ∀ w ∈ V, riemannianEDistOf q z w = edist z w)
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i) {η : ℕ → ℝ}
    (hη : Tendsto η atTop (𝓝 0))
    (hRic : ∀ᶠ i in atTop, ∀ z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ η i)
    (b : Y) {K : Set Y} (hK : IsCompact K) (hU : K ⊆ U)
    (ht : ∀ y ∈ K, IsTangentCone y (0 : Euc n)) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    ∀ C : ExpandingPointedComparisons p b,
      ∃ (T : Finset K) (σ : ℕ → ℕ)
        (R : RegularChartFamily T U (fun i => M (σ i)) (fun i => g (σ i))),
        StrictMono σ ∧ IsRegularChartCover q R (fun i => p (σ i)) (fun i => C.map (σ i)) K := by
  classical
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using (show n ≠ 0 by omega)⟩
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro C
  obtain ⟨τ, hτ, hR⟩ := extraction_forall_of_eventually (fun _ : ℕ =>
    hRic.and (hη.eventually_lt_const zero_lt_one))
  let C₁ := C.reindex τ hτ
  let S (y : K) := (nonempty_movingChartSeed_of_euclidean_tangent hn (fun i => g (τ i))
    (fun i => hg (τ i)) (fun i => p (τ i)) (fun i z => ((hR i).1 z).trans (hR i).2.le)
    b y.val U (hU y.property) (ht _ y.property) C₁).some
  let V (y : K) := ball y.val ((S y).radius / 8192)
  have cov : K ⊆ ⋃ y : K, V y := fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩,
    mem_ball_self (div_pos (S ⟨y, hy⟩).radius_pos (by norm_num))⟩
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover V (fun _ => isOpen_ball) cov
  have hT' : K ⊆ ⋃ j : T, V j.val := by
    intro z hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hT hz)
    obtain ⟨hjT, hv⟩ := mem_iUnion.mp hj
    exact mem_iUnion.mpr ⟨⟨j, hjT⟩, hv⟩
  have hall := eventually_all.mpr (fun j : T => (S j.val).charts)
  obtain ⟨ψ, hψ, hch⟩ := extraction_forall_of_eventually (fun _ : ℕ => hall)
  let α := τ ∘ ψ
  have hα : StrictMono α := hτ.comp hψ
  choose φ H using (fun (j : T) i => hch i j)
  obtain ⟨σ, R, hσ, Hcov⟩ := exists_regularChartCover_of_marked_charts q hq
    (fun i => g (α i)) (fun i => p (α i)) (fun (j : T) i => (S j.val).center (ψ i)) φ
    (hη.comp hα.tendsto_atTop) (fun i => (hR (ψ i)).1) b (fun j : T => j.val.val)
    (fun j => (S j.val).radius) (fun j => (S j.val).radius_pos) (fun j => (S j.val).radius_le)
    (fun j => (S j.val).ball_regular) H hK (fun j => j.val.property) hT' (C.reindex α hα)
    (fun j => hψ.tendsto_atTop.eventually (S j.val).center_bounded)
    (fun j => hψ.tendsto_atTop.eventually (S j.val).center_close)
  exact ⟨T, α ∘ σ, R, hα.comp hσ, Hcov⟩

/-- Ordinary pointed convergence supplies the comparisons as well as the finite cover. -/
theorem exists_regularChartCover_of_pointed_limit (hn : 2 ≤ n)
    (q : SmoothRiemannianMetric (𝓡 n) U)
    (hq : ∀ y : U, ∃ V ∈ 𝓝 y, ∀ z ∈ V, ∀ w ∈ V, riemannianEDistOf q z w = edist z w)
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i) {η : ℕ → ℝ}
    (hη : Tendsto η atTop (𝓝 0))
    (hRic : ∀ᶠ i in atTop, ∀ z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ η i)
    (b : Y) {K : Set Y} (hK : IsCompact K) (hU : K ⊆ U)
    (ht : ∀ y ∈ K, IsTangentCone y (0 : Euc n)) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    TendstoPointedGromovHausdorff M p b →
      ∃ (T : Finset K) (σ : ℕ → ℕ) (C : ExpandingPointedComparisons (fun i => p (σ i)) b)
        (R : RegularChartFamily T U (fun i => M (σ i)) (fun i => g (σ i))),
        StrictMono σ ∧ IsRegularChartCover q R (fun i => p (σ i)) C.map K := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro hlim
  obtain ⟨τ, hτ, ⟨C⟩⟩ := hlim.exists_expandingPointedComparisons
  obtain ⟨T, σ, R, hσ, H⟩ := exists_regularChartCover_of_euclidean_tangents hn q hq
    (fun i => g (τ i)) (fun i => hg (τ i)) (fun i => p (τ i)) (hη.comp hτ.tendsto_atTop)
    (hτ.tendsto_atTop.eventually hRic) b hK hU ht C
  exact ⟨T, τ ∘ σ, C.reindex σ hσ, R, hτ.comp hσ, H⟩

end DifferentialGeometry.HarmonicRadius
