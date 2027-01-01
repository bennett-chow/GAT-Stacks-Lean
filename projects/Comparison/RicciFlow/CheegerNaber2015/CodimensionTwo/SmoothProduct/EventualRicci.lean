import RicciFlow.CheegerNaber2015.HarmonicRadius.SmoothLimit.Regularity
import RicciFlow.CheegerNaber2015.CodimensionTwo.ProductAtlas.FiberCharts
import RicciFlow.CheegerNaber2015.CodimensionTwo.MetricAtlas.ModelChart

/-! Smooth the metric coefficients on the already realized pointed chart, allowing
the original curvature control to hold only eventually on bounded moving balls. -/
noncomputable section
open Manifold Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Curvature Tensor0SBundle Tensor.Coordinates
variable {n : ℕ} {r s m L : ℝ} {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Coordinates n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
  {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {o : ∀ i, M i}
  {φ : ∀ i, OpenPartialHomeomorph (Coordinates n) (M i)}
  {h : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i)}
  {σ : ℕ → ℕ} {G : C(coordinateBall n r, MetricCoefficients n)}

private theorem strong_subsequence {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} {v : X → ℝ} (H : StrongL2 μ f v) {ρ : ℕ → ℕ} (hρ : StrictMono ρ) :
    StrongL2 μ (fun i => f (ρ i)) v :=
  ⟨fun i => H.source (ρ i), H.limit, H.tendsto.comp hρ.tendsto_atTop⟩

omit [∀ i, SigmaCompactSpace (M i)] in
/-- A further strict subsequence has the same coefficient limit, including all local
derivative convergence and Hölder seminorms. -/
theorem IsHolderChartLimit.subsequence (H : IsHolderChartLimit h σ G) {ρ : ℕ → ℕ}
    (hρ : StrictMono ρ) : IsHolderChartLimit h (σ ∘ ρ) G where
  strictMono := H.strictMono.comp hρ
  locallyUniform K hK U hU := hρ.tendsto_atTop.eventually (H.locallyUniform K hK U hU)
  lipschitz := H.lipschitz
  symmetric := H.symmetric
  elliptic := H.elliptic
  strong V K hV hK hVK hKU l t := by
    obtain ⟨a, b, c⟩ := H.strong V K hV hK hVK hKU l t
    exact ⟨strong_subsequence a hρ, strong_subsequence b hρ, fun k => strong_subsequence (c k) hρ⟩
  contDiff := H.contDiff
  fderiv_uniform K hK hKU l t U hU :=
    hρ.tendsto_atTop.eventually (H.fderiv_uniform K hK hKU l t U hU)
  holder := H.holder
  seminorm_zero K hK hKU α hα hα' l t :=
    (H.seminorm_zero K hK hKU α hα hα' l t).comp hρ.tendsto_atTop

variable [NeZero (Module.finrank ℝ (Coordinates n))]

theorem IsHolderChartLimit.smooth_covariant_of_eventually (H : IsHolderChartLimit h σ G)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hR : ∀ᶠ i in atTop, ∀ q : coordinateBall n r,
      Real.sqrt (normSq0S (g (σ i)) (φ (σ i) q) 2 (metricRicciAt (g (σ i)) (φ (σ i) q))) ≤ e i)
    (i j : ModelIndex n) : ContDiffOn ℝ ∞ (limitEntry G i j) (ball 0 r) := by
  obtain ⟨ρ, hρ, hgood⟩ := extraction_forall_of_eventually fun _ : ℕ => hR
  exact (H.subsequence hρ).smooth_covariant (he.comp hρ.tendsto_atTop) hgood i j

/-- The ambient chart constructed at an exact source fiber limit is a smooth Ricci-flat
distance model whenever invariant Ricci curvature tends to zero on bounded balls. -/
theorem HasExactFiberCoefficientChartAt.exists_ricciFlat_modelChart
    [∀ i, ConnectedSpace (M i)] {k : ℕ} {a : ℝ} (hs : 0 < s) (hsr : s < r)
    (hm : 0 < m) (hL : 0 ≤ L) (u : ∀ i, M i → Coordinates k) {Z : Type*} [MetricSpace Z]
    {z : Z} (H : HasExactFiberCoefficientChartAt (m := m) (L := L) (a := a) hsr.le g o u z)
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    (∀ B : ℝ, ∀ᶠ i in atTop, ∀ x ∈ ball (o i) B,
      Real.sqrt (normSq0S (g i) x 2 (metricRicciAt (g i) x)) ≤ η i) →
    ∃ A : RiemannianModelChart n z, A.chart z = 0 ∧
      ∀ q ∈ A.chart.target, ricciTensor A.modelMetric q = 0 := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro hRic
  obtain ⟨μ, hμ, x, _, ⟨B, hB⟩, _, ψ, hψ, τ, Q, hQ, hW, ⟨C⟩⟩ := H
  refine C.exists_ricciFlat_modelChart hs hsr hm hQ.symmetric (fun q v => (hQ.elliptic q v).1) ?_ hW
  let D := B + L * r + 1
  refine hQ.smooth_covariant_of_eventually (hη.comp (hμ.comp hQ.strictMono).tendsto_atTop) ?_
  filter_upwards [(hμ.comp hQ.strictMono).tendsto_atTop.eventually (hRic D)] with i hi
  intro q
  apply hi
  have h₀ : (0 : Coordinates n) ∈ ball 0 r := mem_ball_self (hs.trans hsr)
  have hd := (hψ (τ i)).chart.edist_map_le (hψ (τ i)).ellipticity q.property h₀
  rw [(hψ (τ i)).chart.center] at hd
  change edist (ψ (τ i) q) (x (τ i)) ≤ ENNReal.ofReal L * edist (q : Coordinates n) 0 at hd
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (edist_ne_top _ _)) hd
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL, ← dist_edist, ← dist_edist] at hh
  change dist (ψ (τ i) q) (o (μ (τ i))) < B + L * r + 1
  have hq : dist (q : Coordinates n) 0 < r := q.property
  linarith [dist_triangle (ψ (τ i) q) (x (τ i)) (o (μ (τ i))), hB (τ i),
    mul_le_mul_of_nonneg_left hq.le hL]

end DifferentialGeometry.HarmonicRadius
