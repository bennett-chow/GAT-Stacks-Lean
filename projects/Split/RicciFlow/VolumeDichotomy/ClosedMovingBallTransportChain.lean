import RicciFlow.VolumeDichotomy.ClosedMovingBallTransportBounds
import RicciFlow.Bamler.Transport.UniformWorldline
import RicciFlow.Bamler.Transport.Neighborhoods

/-! # Actual closed - flow kernel links at one common early reference time

All kernels in this module are the same supplied evolving heat kernel on one
certified ambient slab. Local curvature control gives individual worldline
links; contraction moves each link to the common reference before chaining.
-/
noncomputable section
open Set Filter Bundle MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Transport
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual kernel distance satisfies finite chaining at a single common
reference time. No change of reference is hidden in this sum. -/
theorem closedMovingBall_common_reference_chain_le
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) {a b s : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s)
    (z : ℕ → SlabPoint M a b) (hz : ∀ i, s ≤ (z i).2.1) (n : ℕ) :
    distanceAt g K hK (z 0) (z n) has (hz 0) (hz n) ≤
      ∑ i ∈ Finset.range n,
        distanceAt g K hK (z i) (z (i + 1)) has (hz i) (hz (i + 1)) := by
  induction n with
  | zero => simp only [distanceAt_self, Finset.range_zero, Finset.sum_empty, le_refl]
  | succ n ih =>
    have ht := distanceAt_triangle g K hK (z 0) (z n) (z (n + 1)) has (hz 0) (hz n) (hz (n + 1))
    rw [Finset.sum_range_succ]
    linarith only [ht, ih]

/-- One genuine local Ricci - controlled strip gives a worldline link at the
common earlier reference. Both local poles and the reference use the same
ambient supplied kernel, so the estimate can be summed across strips. -/
theorem closedMovingBall_worldline_link_le [I.Boundaryless] [NeZero (Module.finrank ℝ E)]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s l u t₀ t v r α K₀ T : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hK₀ : 0 ≤ K₀) (hT : 0 < T)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (has : a ≤ s) (hsl : s ≤ l) (hub : u ≤ b)
    (ht₀ : t₀ ∈ Icc l u) (hgap : u - l ≤ T * r ^ 2)
    (O : M)
    (hRic : ∀ w ∈ Icc l u, ∀ y : M,
      riemannianEDistOf (S.base.metric t₀) O y < ENNReal.ofReal (α * r) →
        Real.sqrt (normSq0S (S.base.metric w) y 2 (S.ricciAt w y)) ≤ K₀ / r ^ 2)
    (kernel : KernelFunction M) (hkernel : IsEvolvingHeatKernel S.base.metric a b kernel)
    (ht : t ∈ Icc l u) (hv : v ∈ Icc l u) :
    conjugateKernelDistance S.base.metric kernel hkernel has (hsl.trans ht.1)
      (ht.2.trans hub) (hsl.trans hv.1) (hv.2.trans hub) O O ≤
      2 * localWorldlineUniformConstant (Module.finrank ℝ E) α K₀ T * r := by
  have hm₁ := kernel_worldline_moment_le_uniform S hS hr hα hK₀ hT
    hslab hreg hg (has.trans hsl) hub ht₀ hgap O hRic kernel hkernel t ht
  have hm₂ := kernel_worldline_moment_le_uniform S hS hr hα hK₀ hT
    hslab hreg hg (has.trans hsl) hub ht₀ hgap O hRic kernel hkernel v hv
  have hlb : l ≤ b := ht₀.1.trans (ht₀.2.trans hub)
  have h₁ : conjugateKernelDistance S.base.metric kernel hkernel (has.trans hsl)
      ht.1 (ht.2.trans hub) le_rfl hlb O O ≤
      localWorldlineUniformConstant (Module.finrank ℝ E) α K₀ T * r := by
    simpa only [conjugateKernelDistance, conjugateKernelProbability_self] using hm₁
  have h₂ : conjugateKernelDistance S.base.metric kernel hkernel (has.trans hsl)
      le_rfl hlb hv.1 (hv.2.trans hub) O O ≤
      localWorldlineUniformConstant (Module.finrank ℝ E) α K₀ T * r := by
    rw [conjugateKernelDistance_comm]
    simpa only [conjugateKernelDistance, conjugateKernelProbability_self] using hm₂
  have htri := conjugateKernelDistance_triangle S.base.metric kernel hkernel (has.trans hsl)
    ht.1 (ht.2.trans hub) le_rfl hlb hv.1 (hv.2.trans hub) O O O
  have hSR : ∀ w ∈ Ioo s l, ∀ y : M, ∀ V : TangentSpace I y,
      -2 * ricciTensor (S.base.metric w) y V V ≤
        deriv (fun z => (S.base.metric z).inner y V V) w := by
    intro w hw y V
    have h := metricDerivAt S hS ⟨w, hreg ⟨has.trans_lt hw.1, hw.2.trans_le hlb⟩⟩ y V V
    change HasDerivAt _ (-2 * metricRicciAt (S.base.metric w) y (vec2 V V)) w at h
    simpa only [DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor,
      SolutionOn.family_metric] using h.deriv.ge
  have hmono := hkernel.conjugateKernelDistance_mono hg has hsl ht.1 (ht.2.trans hub)
    hv.1 (hv.2.trans hub) hSR O O
  linarith only [hmono, htri, h₁, h₂]


/-- Actual Ricci control on finitely many physical strips supplies a complete
worldline transport bound at the same earlier reference. The conclusion is
derived from the strip geometry, not passed in as link - distance hypotheses. -/
theorem closedMovingBall_worldline_chain_of_local_ricci
    [I.Boundaryless] [NeZero (Module.finrank ℝ E)]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s α K₀ T : ℝ} (hα : 0 < α) (hK₀ : 0 ≤ K₀) (hT : 0 < T)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (kernel : KernelFunction M) (hkernel : IsEvolvingHeatKernel S.base.metric a b kernel)
    (has : a ≤ s) (O : M) (τ : ℕ → Icc a b) (hτ : ∀ i, s ≤ (τ i).1)
    (l u t₀ r : ℕ → ℝ) (n : ℕ)
    (hr : ∀ i < n, 0 < r i)
    (hsl : ∀ i < n, s ≤ l i) (hub : ∀ i < n, u i ≤ b)
    (ht₀ : ∀ i < n, t₀ i ∈ Icc (l i) (u i))
    (hgap : ∀ i < n, u i - l i ≤ T * (r i) ^ 2)
    (hends : ∀ i < n, (τ i).1 ∈ Icc (l i) (u i) ∧
      (τ (i + 1)).1 ∈ Icc (l i) (u i))
    (hRic : ∀ i < n, ∀ w ∈ Icc (l i) (u i), ∀ y : M,
      riemannianEDistOf (S.base.metric (t₀ i)) O y < ENNReal.ofReal (α * r i) →
        Real.sqrt (normSq0S (S.base.metric w) y 2 (S.ricciAt w y)) ≤ K₀ / (r i) ^ 2) :
    conjugateKernelDistance S.base.metric kernel hkernel has (hτ 0) (τ 0).2.2
      (hτ n) (τ n).2.2 O O ≤
      (2 * localWorldlineUniformConstant (Module.finrank ℝ E) α K₀ T) *
        ∑ i ∈ Finset.range n, r i := by
  let z : ℕ → SlabPoint M a b := fun i => (O, τ i)
  have hc := closedMovingBall_common_reference_chain_le S.base.metric kernel hkernel
    has z hτ n
  refine hc.trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range n,
        2 * localWorldlineUniformConstant (Module.finrank ℝ E) α K₀ T * r i := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i < n := Finset.mem_range.mp hi
      exact closedMovingBall_worldline_link_le S hS (hr i hi') hα hK₀ hT
        hslab hreg hg has (hsl i hi') (hub i hi') (ht₀ i hi') (hgap i hi') O
        (hRic i hi') kernel hkernel (hends i hi').1 (hends i hi').2
    _ = _ := by rw [Finset.mul_sum]

end RicciFlow.VolumeDichotomy
