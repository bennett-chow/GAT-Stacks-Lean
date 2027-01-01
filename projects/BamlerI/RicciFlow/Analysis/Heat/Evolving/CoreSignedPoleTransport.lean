/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.CoreFunctionIntegral
import RicciFlow.Topology.Manifold.CorePullbackTest
import RicciFlow.Topology.Manifold.CoreFamilyTransport
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # Actual signed pole laws through the unchanged geometric core -/
noncomputable section
open Set Function Manifold DifferentialGeometry MeasureTheory Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- The actual compact zero extension is integrable and preserves absolute mass
under the two canonical volume measures. Signed candidates are allowed. -/
theorem core_transport_integrable_absolute_mass
    (g : SmoothRiemannianMetric I M) (G : SmoothRiemannianMetric J N)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞)
    (hmetric : Diffeomorph.pullbackMetricCross (G.restrictOpen V) Φ = g.restrictOpen U)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ U) :
    let q := (Subtype.val : V → N).extend (fun y : V => f (Φ.symm y).val) 0
    Integrable q (riemannianVolumeMeasure J N G) ∧
      (∫ y, |q y| ∂riemannianVolumeMeasure J N G) =
        ∫ x, |f x| ∂riemannianVolumeMeasure I M g := by
  classical
  intro q
  have hq := RicciFlow.Topology.Manifold.smooth_compact_core_test_transport U V Φ hf hc hs
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts G
  refine ⟨hq.1.continuous.integrable_of_hasCompactSupport hq.2.1, ?_⟩
  apply RicciFlow.Geometry.Metric.integral_eq_of_core_values g G U V Φ hmetric
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), abs_zero]
  · intro y hy
    exact (congrArg abs (hq.2.2.2.2 y hy)).trans abs_zero
  · intro x
    exact congrArg abs (hq.2.2.2.1 x)

/-- A signed weak pole tested against actual smooth compact functions transfers
through one fixed core. The metric agreement is needed only on the original
positive-time slab, with no claim about an equation outside that slab. -/
theorem core_transport_signed_weak_pole
    (g : ℝ → SmoothRiemannianMetric I M) (G : ℝ → SmoothRiemannianMetric J N)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞) {s b : ℝ}
    (hmetric : ∀ r ∈ Ioc s b, Diffeomorph.pullbackMetricCross ((G r).restrictOpen V) Φ =
      (g r).restrictOpen U) {u : ℝ → M → ℝ}
    {Q : Set M} (hQ : IsCompact Q) (hQU : Q ⊆ U)
    (hz : ∀ r ∈ Ioc s b, ∀ x ∉ Q, u r x = 0)
    (y : U)
    (hweak : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      Tendsto (fun r => ∫ x, u r x * f x ∂riemannianVolumeMeasure I M (g r))
        (𝓝[Ioc s b] s) (𝓝 (f y.val))) :
    let q := fun r => (Subtype.val : V → N).extend
      (fun z : V => u r (Φ.symm z).val) 0
    ∀ φ : N → ℝ, ContMDiff J 𝓘(ℝ, ℝ) ∞ φ →
      Tendsto (fun r => ∫ z, q r z * φ z ∂riemannianVolumeMeasure J N (G r))
        (𝓝[Ioc s b] s) (𝓝 (φ (Φ y).val)) := by
  classical
  intro q φ hφ
  obtain ⟨f, hf, hc, _, he⟩ :=
    RicciFlow.Topology.Manifold.exists_smooth_compact_core_pullback_test U V Φ
      (hQ.union (isCompact_singleton (x := y.val)))
      (union_subset hQU (singleton_subset_iff.mpr y.property)) hφ
  have hval : f y.val = φ (Φ y).val := he y (Or.inr rfl)
  have hlim := hweak f hf hc
  rw [hval] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  symm
  apply RicciFlow.Geometry.Metric.integral_eq_of_core_values
    (g r) (G r) U V Φ (hmetric r hr)
  · intro x hx
    rw [hz r hr x (fun h => hx (hQU h)), zero_mul]
  · intro z hzV
    have hnot : ¬ ∃ w : V, w.val = z := by
      rintro ⟨w, rfl⟩
      exact hzV w.property
    change (Subtype.val : V → N).extend _ (0 : N → ℝ) z * φ z = 0
    rw [Function.extend_apply' _ _ _ hnot, Pi.zero_apply, zero_mul]
  · intro x
    have hqx : q r (Φ x).val = u r x.val := by
      simp only [q, Subtype.val_injective.extend_apply, Φ.symm_apply_apply]
    rw [hqx]
    by_cases hx : x.val ∈ Q
    · rw [he x (Or.inl hx)]
    · rw [hz r hr x.val hx, zero_mul, zero_mul]

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
