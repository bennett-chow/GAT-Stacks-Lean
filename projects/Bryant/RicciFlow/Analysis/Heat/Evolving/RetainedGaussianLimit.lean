/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CoreGaussianTransfer
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper

/-! # The same retained kernel sequence preserves Gaussian bounds in its limit -/
noncomputable section
open Set Filter Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open RicciFlow.Geometry.Metric
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.Analysis.Heat.Evolving
universe u
variable {E F H H' M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {a b C : ℝ}
attribute [local instance] ClosedKernelCore.topology ClosedKernelCore.charted
  ClosedKernelCore.smooth ClosedKernelCore.t2 ClosedKernelCore.compact ClosedKernelCore.connected
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [J.Boundaryless] in
/-- Completeness and the retained compact exhaustion eventually place both
fixed reference balls, with their centers, inside the original source core. -/
theorem eventually_reference_balls_in_retained_cores
    (L : ℕ → Set M) (A : ∀ i, ClosedKernelCore.{u} J g a b (L i) C)
    (hcover : ∀ Q : Set M, IsCompact Q → ∃ n, ∀ i ≥ n, Q ⊆ interior (L i))
    (σ : ℝ) (hc : RiemannianMetricComplete (g σ)) (x y : M)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i in atTop, x ∈ (A i).source ∧ y ∈ (A i).source ∧
      riemannianBallOf (g σ) x r ⊆ (A i).source ∧
      riemannianBallOf (g σ) y r ⊆ (A i).source := by
  obtain ⟨n, hn⟩ := hcover
    (riemannianClosedBallOf (g σ) x r ∪ riemannianClosedBallOf (g σ) y r)
    ((hc.closedEBall_isCompact x r).union (hc.closedEBall_isCompact y r))
  filter_upwards [eventually_ge_atTop n] with i hi
  have hsub : riemannianClosedBallOf (g σ) x r ∪ riemannianClosedBallOf (g σ) y r ⊆
      (A i).source := fun z hz => (A i).contains (interior_subset (hn i hi hz))
  have hball (p : M) : riemannianBallOf (g σ) p r ⊆ riemannianClosedBallOf (g σ) p r :=
    fun z hz => by
      change riemannianEDistOf (g σ) p z ≤ ENNReal.ofReal r
      exact le_of_lt hz
  have hx : x ∈ riemannianBallOf (g σ) x r := by
    change riemannianEDistOf (g σ) x x < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  have hy : y ∈ riemannianBallOf (g σ) y r := by
    change riemannianEDistOf (g σ) y y < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  exact ⟨hsub (Or.inl (hball x hx)), hsub (Or.inr (hball y hy)),
    fun _ hz => hsub (Or.inl (hball x hz)), fun _ hz => hsub (Or.inr (hball y hz))⟩

/-- A common Gaussian cap estimate passes to the pointwise limit of exactly
the retained kernels. Distances and volumes in the conclusion are those of the
original complete reference slice, with no replacement kernel or mass premise. -/
theorem gaussian_bound_of_retained_core_limit
    (L : ℕ → Set M) (A : ∀ i, ClosedKernelCore.{u} J g a b (L i) C)
    (hcover : ∀ Q : Set M, IsCompact Q → ∃ n, ∀ i ≥ n, Q ⊆ interior (L i))
    (hgeometry : ∀ i, ∃ (j : (A i).N → M × ℝ)
      (hj : IsSmoothEmbedding J (I.prod 𝓘(ℝ, ℝ)) ∞ j) (c : ℝ),
      (∀ x : (A i).source, j ((A i).core x).val = (x.val, c)) ∧
      ∀ v, (A i).metric v = immersionInducedMetric
        ((g v).prod (euclideanMetric (E := ℝ))) hj.isImmersion)
    (σ s t : ℝ) (hc : RiemannianMetricComplete (g σ)) (x y : M)
    {r B D v : ℝ} (hr : 0 < r) (hB : 0 ≤ B) (hD : 0 < D)
    (hlimit : Tendsto (fun i => (A i).pullbackKernel x t y s) atTop (𝓝 v))
    (hcap : ∀ᶠ i in atTop, ∀ (hx : x ∈ (A i).source) (hy : y ∈ (A i).source),
      (A i).kernel ((A i).core ⟨x, hx⟩).val t ((A i).core ⟨y, hy⟩).val s ≤
        B / Real.sqrt
          ((riemannianVolumeMeasure J (A i).N ((A i).metric σ)).real
            (riemannianBallOf ((A i).metric σ) ((A i).core ⟨x, hx⟩).val r) *
          (riemannianVolumeMeasure J (A i).N ((A i).metric σ)).real
            (riemannianBallOf ((A i).metric σ) ((A i).core ⟨y, hy⟩).val r)) *
        Real.exp (-(riemannianEDistOf ((A i).metric σ)
          ((A i).core ⟨x, hx⟩).val ((A i).core ⟨y, hy⟩).val).toReal ^ 2 / D)) :
    v ≤ B / Real.sqrt
      ((riemannianVolumeMeasure I M (g σ)).real (riemannianBallOf (g σ) x r) *
      (riemannianVolumeMeasure I M (g σ)).real (riemannianBallOf (g σ) y r)) *
      Real.exp (-(riemannianEDistOf (g σ) x y).toReal ^ 2 / D) := by
  apply le_of_tendsto hlimit
  filter_upwards [eventually_reference_balls_in_retained_cores L A hcover σ hc x y hr,
    hcap] with i hi hb
  obtain ⟨j, hj, c, hgraph, hinduced⟩ := hgeometry i
  exact (A i).gaussian_bound_on_original_geometry j hj c hgraph hinduced σ s t
    ⟨x, hi.1⟩ ⟨y, hi.2.1⟩ hB hD hi.2.2.1 hi.2.2.2 (hb hi.1 hi.2.1)

end RicciFlow.Analysis.Heat.Evolving
