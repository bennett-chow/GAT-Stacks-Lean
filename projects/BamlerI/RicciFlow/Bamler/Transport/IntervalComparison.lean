/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Transport.IntervalOrdinaryComparison
import RicciFlow.Bamler.Transport.IntervalTransportCapComparison

/-!
# One continuous threshold for the interval neighborhood comparisons

The forward theorem retains super-Ricci geometry for the transport-curvature
alternative. Actual Ricci flow is required only for its ordinary-curvature
alternative and for the separate reverse theorem. Every comparison uses the
same numerical threshold, original time domain, source slice and actual kernel.

These are mathematical interfaces. Adoption of any corrected source scope is
recorded separately in the source ledger.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry.Flow
open scoped Topology ContDiff

universe u v w
namespace RicciFlow.Bamler.Transport

/-- A common threshold at identical parameters for both forward alternatives
and the reverse comparison. The two existing families are unchanged. -/
def intervalComparisonThreshold (n : ℕ) (α A k Tm Tp : ℝ) : ℝ :=
  max (ordinaryComparisonContinuousThreshold n α A k Tm Tp)
    (transportCapComparisonThreshold n α A k Tm Tp)

/-- Joint continuity includes zero curvature and both zero-duration faces. -/
theorem continuousOn_intervalComparisonThreshold (n : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
      intervalComparisonThreshold n p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (Ioi 0 ×ˢ (univ ×ˢ (univ ×ˢ (Ici 0 ×ˢ Ici 0)))) := by
  exact (continuousOn_ordinaryComparisonContinuousThreshold n).sup
    ((continuousOn_transportCapComparisonThreshold n).mono fun _ hp => hp.1)

/-- The common threshold is chosen before all geometry. The transport-cap
branch does not require actual Ricci flow. Each cap uses the same `A'` as the
conclusion, with no extra admission of the numerical future endpoint. -/
theorem ordinary_subset_transport_on_of_combined_threshold :
  ∀ n : ℕ, 0 < n →
  ∀ α A k Tm Tp : ℝ, 0 < α → α ≤ A → 0 ≤ k → 0 ≤ Tm → 0 ≤ Tp →
  1 < intervalComparisonThreshold n α A k Tm Tp ∧
  ∀ A' : ℝ, intervalComparisonThreshold n α A k Tm Tp ≤ A' →
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] [PreconnectedSpace M],
    Module.finrank ℝ E = n →
  ∀ {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ},
  ∀ hJ : OrdConnected J, RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J →
    (∀ t ∈ interior J, ∀ x (v : TangentSpace I x),
      -2 * ricciTensor (g t) x v v ≤ deriv (fun s => (g s).inner x v v) t) →
  ∀ (kernel : KernelFunction M) (hkernel : IsEvolvingHeatKernelOn g J kernel)
    (p : TimePoint M J) (r : ℝ), 0 < r → p.2.1 - Tm * r ^ 2 ∈ J →
    ((IsRicciFlowOn g J ∧
        ∀ q ∈ ordinaryNeighborhoodOn g p (A * r) (Tm * r ^ 2) (Tp * r ^ 2),
          Real.sqrt (normSq0S (g q.2.1) q.1 2 (metricRicciAt (g q.2.1) q.1)) ≤ k / r ^ 2) ∨
      (∀ q ∈ transportNeighborhoodOn g kernel hkernel hJ p
          (A' * r) (Tm * r ^ 2) (Tp * r ^ 2),
        Real.sqrt (normSq0S (g q.2.1) q.1 2 (metricRicciAt (g q.2.1) q.1)) ≤ k / r ^ 2)) →
    ordinaryNeighborhoodOn g p (A * r) (Tm * r ^ 2) (Tp * r ^ 2) ⊆
      transportNeighborhoodOn g kernel hkernel hJ p
        (A' * r) (Tm * r ^ 2) (Tp * r ^ 2) := by
  intro n hn α A k Tm Tp hα hαA hk hm hp
  obtain ⟨hC, hordinary⟩ := ordinary_subset_transport_on_of_continuous_threshold
    n hn α A k Tm Tp hα hαA hk hm hp
  refine ⟨hC.trans_le (le_max_left _ _), ?_⟩
  intro A' hA' E _ _ _ H _ I _ M _ _ _ _ _ _ hdim g J hJ hg hSR
    kernel hkernel p r hr hpast hcap
  rcases hcap with ⟨hflow, hRic⟩ | hRic
  · exact hordinary A' ((le_max_left _ _).trans hA')
      hdim hflow hJ kernel hkernel p r hr hpast hRic
  · exact (ordinary_subset_transport_on_of_transport_ricci
      n hn α A k Tm Tp hα hαA hk hm hp).2 A' ((le_max_right _ _).trans hA')
      hdim hJ hg hSR kernel hkernel p r hr hpast hRic

/-- The reverse actual-Ricci comparison uses exactly the same common threshold
as both forward alternatives, without changing its source curvature radius. -/
theorem transport_subset_ordinary_on_of_combined_threshold :
  ∀ n : ℕ, 0 < n →
  ∀ α A k Tm Tp : ℝ, 0 < α → α ≤ A → 0 ≤ k → 0 ≤ Tm → 0 ≤ Tp →
  1 < intervalComparisonThreshold n α A k Tm Tp ∧
  ∀ A' : ℝ, intervalComparisonThreshold n α A k Tm Tp ≤ A' →
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] [PreconnectedSpace M],
    Module.finrank ℝ E = n →
  ∀ {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ},
    IsRicciFlowOn g J → ∀ hJ : OrdConnected J,
  ∀ (kernel : KernelFunction M) (hkernel : IsEvolvingHeatKernelOn g J kernel)
    (p : TimePoint M J) (r : ℝ), 0 < r → p.2.1 - Tm * r ^ 2 ∈ J →
    (∀ q ∈ ordinaryNeighborhoodOn g p (A' * r) (Tm * r ^ 2) (Tp * r ^ 2),
      Real.sqrt (normSq0S (g q.2.1) q.1 2 (metricRicciAt (g q.2.1) q.1)) ≤ k / r ^ 2) →
    transportNeighborhoodOn g kernel hkernel hJ p
        (A * r) (Tm * r ^ 2) (Tp * r ^ 2) ⊆
      ordinaryNeighborhoodOn g p (A' * r) (Tm * r ^ 2) (Tp * r ^ 2) := by
  intro n hn α A k Tm Tp hα hαA hk hm hp
  obtain ⟨hC, hreverse⟩ := transport_subset_ordinary_on_of_continuous_threshold
    n hn α A k Tm Tp hα hαA hk hm hp
  refine ⟨hC.trans_le (le_max_left _ _), ?_⟩
  intro A' hA'
  exact hreverse A' ((le_max_left _ _).trans hA')

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

/-- ONE kernel from the raw metric family before every parameter and pole.
Actual Ricci flow is confined to the ordinary-cap alternative. -/
theorem canonical_forward_comparison_on_of_combined_threshold
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hn : 0 < Module.finrank ℝ E) (hJ : OrdConnected J)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J)
    (hSR : ∀ t ∈ interior J, ∀ x (v : TangentSpace I x),
      -2 * ricciTensor (g t) x v v ≤ deriv (fun s => (g s).inner x v v) t) :
    letI : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
    let kernel := intervalHeatKernel g hJ hg
    let hkernel := isEvolvingHeatKernelOn_intervalHeatKernel g hJ hg
    ∀ α A k Tm Tp A' : ℝ, 0 < α → α ≤ A → 0 ≤ k → 0 ≤ Tm → 0 ≤ Tp →
      intervalComparisonThreshold (Module.finrank ℝ E) α A k Tm Tp ≤ A' →
    ∀ (p : TimePoint M J) (r : ℝ), 0 < r → p.2.1 - Tm * r ^ 2 ∈ J →
      ((IsRicciFlowOn g J ∧
          ∀ q ∈ ordinaryNeighborhoodOn g p (A * r) (Tm * r ^ 2) (Tp * r ^ 2),
            Real.sqrt (normSq0S (g q.2.1) q.1 2 (metricRicciAt (g q.2.1) q.1)) ≤ k / r ^ 2) ∨
        (∀ q ∈ transportNeighborhoodOn g kernel hkernel hJ p
            (A' * r) (Tm * r ^ 2) (Tp * r ^ 2),
          Real.sqrt (normSq0S (g q.2.1) q.1 2 (metricRicciAt (g q.2.1) q.1)) ≤ k / r ^ 2)) →
      ordinaryNeighborhoodOn g p (A * r) (Tm * r ^ 2) (Tp * r ^ 2) ⊆
        transportNeighborhoodOn g kernel hkernel hJ p
          (A' * r) (Tm * r ^ 2) (Tp * r ^ 2) := by
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  dsimp only
  intro α A k Tm Tp A' hα hαA hk hm hp hA' p r hr hpast hcap
  exact (ordinary_subset_transport_on_of_combined_threshold
    (Module.finrank ℝ E) hn α A k Tm Tp hα hαA hk hm hp).2 A' hA'
    rfl hJ hg hSR (intervalHeatKernel g hJ hg)
    (isEvolvingHeatKernelOn_intervalHeatKernel g hJ hg) p r hr hpast hcap

end RicciFlow.Bamler.Transport
