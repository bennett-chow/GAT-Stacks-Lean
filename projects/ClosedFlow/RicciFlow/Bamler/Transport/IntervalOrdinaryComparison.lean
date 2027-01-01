/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Transport.OrdinaryComparisonContinuous
import RicciFlow.Bamler.Transport.IntervalNeighborhood
import RicciFlow.Geometry.Flow.RicciFlow.Interval

/-!
# Reverse neighborhood comparison on the original Ricci-flow interval

The approved actual-Ricci version of Corollary 9.6(b) retains its original
time domain, including absent future endpoints and singleton intervals.
Each positive bracket restricts the SAME actual kernel; a collapsed bracket
uses the explicit Dirac laws. The accepted continuous threshold is unchanged.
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

/-- The same continuous numerical threshold is chosen before all geometry.
Only the original source time is required to be admitted; no future endpoint
or preconstructed analytic solution is a hypothesis. -/
theorem transport_subset_ordinary_on_of_continuous_threshold :
  ∀ n : ℕ, 0 < n →
  ∀ α A K Tm Tp : ℝ, 0 < α → α ≤ A → 0 ≤ K → 0 ≤ Tm → 0 ≤ Tp →
  1 < ordinaryComparisonContinuousThreshold n α A K Tm Tp ∧
  ∀ A' : ℝ, ordinaryComparisonContinuousThreshold n α A K Tm Tp ≤ A' →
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
      Real.sqrt (normSq0S (g q.2.1) q.1 2 (metricRicciAt (g q.2.1) q.1)) ≤ K / r ^ 2) →
    transportNeighborhoodOn g kernel hkernel hJ p
        (A * r) (Tm * r ^ 2) (Tp * r ^ 2) ⊆
      ordinaryNeighborhoodOn g p (A' * r) (Tm * r ^ 2) (Tp * r ^ 2) := by
  intro n hn α A K Tm Tp hα hαA hK hm hp
  refine ⟨one_lt_ordinaryComparisonContinuousThreshold n (hα.trans_le hαA), ?_⟩
  intro A' hA' E _ _ _ H _ I _ M _ _ _ _ _ _ hdim g J hflow hJ
    kernel hkernel p r hr hpast hRic q hq
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; exact Nat.ne_of_gt hn⟩
  have hAA : A < A' := by
    have h : A + 1 ≤ A' :=
      (le_max_left _ _).trans ((le_max_left _ _).trans hA')
    linarith
  obtain ⟨_, hsp, hsq, hqt, hd⟩ := hq
  let a := p.2.1 - Tm * r ^ 2
  let b := max p.2.1 q.2.1
  have hab : a ≤ b := hsp.trans (le_max_left _ _)
  rcases hab.eq_or_lt with heq | hlt
  · have hpa : p.2.1 = a := le_antisymm ((le_max_left _ _).trans heq.ge) hsp
    have hqa : q.2.1 = a := le_antisymm ((le_max_right _ _).trans heq.ge) hsq
    have ht : q.2.1 = p.2.1 := hqa.trans hpa.symm
    have hsource : p.2.1 - Tm * r ^ 2 = p.2.1 := hpa.symm
    have hd' : distanceAtOn g kernel hkernel hJ p q p.2.2 le_rfl
        (le_of_eq ht.symm) < A * r := by
      simpa only [hsource] using hd
    rw [distanceAtOn_same_time g kernel hkernel hJ p q ht] at hd'
    exact ⟨hsq, hqt, hd'.trans_le (mul_le_mul_of_nonneg_right hAA.le hr.le)⟩
  · have hbJ : b ∈ J := by
      rcases le_total p.2.1 q.2.1 with h | h
      · simpa only [b, max_eq_right h] using q.2.2
      · simpa only [b, max_eq_left h] using p.2.2
    have hsub : Icc a b ⊆ J := hJ.out hpast hbJ
    let D := RealTimeInterval.closed a b hlt.le
    let S : SolutionOn (I := I) (M := M) D := { base := { metric := g } }
    have hrestricted : IsRicciFlowOn S.base.metric D.carrier := hflow.mono hsub
    have hS : IsSolutionOn S := hrestricted.isSolutionOn (uniqueDiffOn_Icc hlt)
    have hkc : IsEvolvingHeatKernel g a b kernel := hkernel a b hlt hsub
    let p' : SlabPoint M a b := ⟨p.1, p.2.1, hsp, le_max_left _ _⟩
    let q' : SlabPoint M a b := ⟨q.1, q.2.1, hsq, le_max_right _ _⟩
    have hep : timePointEmbedding hsub p' = p := rfl
    have heq : timePointEmbedding hsub q' = q := rfl
    have hq' : q' ∈ transportNeighborhood g kernel hkc p'
        (A * r) (Tm * r ^ 2) (Tp * r ^ 2) := by
      rw [← transportNeighborhoodOn_preimage g kernel hkernel hJ hsub hkc
        p' (A * r) (Tm * r ^ 2) (Tp * r ^ 2) le_rfl]
      exact ⟨hpast, hsp, hsq, hqt, hd⟩
    have hRic' : ∀ z ∈ ordinaryNeighborhood g p'
        (A' * r) (Tm * r ^ 2) (Tp * r ^ 2),
        Real.sqrt (normSq0S (S.base.metric z.2.1) z.1 2 (S.ricciAt z.2.1 z.1)) ≤
          K / r ^ 2 := by
      intro z hz
      have hz' : timePointEmbedding hsub z ∈ ordinaryNeighborhoodOn g p
          (A' * r) (Tm * r ^ 2) (Tp * r ^ 2) := by
        rw [← hep]
        exact (show z ∈ timePointEmbedding hsub ⁻¹' ordinaryNeighborhoodOn g
          (timePointEmbedding hsub p') (A' * r) (Tm * r ^ 2) (Tp * r ^ 2) from
          (ordinaryNeighborhoodOn_preimage g hsub p' (A' * r)
            (Tm * r ^ 2) (Tp * r ^ 2)).symm ▸ hz)
      exact hRic (timePointEmbedding hsub z) hz'
    have hclosed := (ordinary_transport_neighborhoods_of_continuous_threshold
      n hn α A K Tm Tp hα hαA hK hm hp).2 A' hA' hdim S hS
      (fun _ h => h) (fun _ h => h) (hflow.metric_local_extension.mono hsub)
      kernel hkc p' r hr le_rfl
    have hout := hclosed.2 hRic' hq'
    have hout' : timePointEmbedding hsub q' ∈ ordinaryNeighborhoodOn g
        (timePointEmbedding hsub p') (A' * r) (Tm * r ^ 2) (Tp * r ^ 2) := by
      exact (show q' ∈ timePointEmbedding hsub ⁻¹' ordinaryNeighborhoodOn g
        (timePointEmbedding hsub p') (A' * r) (Tm * r ^ 2) (Tp * r ^ 2) from
        (ordinaryNeighborhoodOn_preimage g hsub p' (A' * r)
          (Tm * r ^ 2) (Tp * r ^ 2)).symm ▸ hout)
    simpa only [hep, heq] using hout'

/-- The ordinary-curvature-cap forward comparison on the original Ricci-flow
time domain, with the same continuous coefficient and actual kernel. -/
theorem ordinary_subset_transport_on_of_continuous_threshold :
  ∀ n : ℕ, 0 < n →
  ∀ α A K Tm Tp : ℝ, 0 < α → α ≤ A → 0 ≤ K → 0 ≤ Tm → 0 ≤ Tp →
  1 < ordinaryComparisonContinuousThreshold n α A K Tm Tp ∧
  ∀ A' : ℝ, ordinaryComparisonContinuousThreshold n α A K Tm Tp ≤ A' →
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] [PreconnectedSpace M],
    Module.finrank ℝ E = n →
  ∀ {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ},
    IsRicciFlowOn g J → ∀ hJ : OrdConnected J,
  ∀ (kernel : KernelFunction M) (hkernel : IsEvolvingHeatKernelOn g J kernel)
    (p : TimePoint M J) (r : ℝ), 0 < r → p.2.1 - Tm * r ^ 2 ∈ J →
    (∀ q ∈ ordinaryNeighborhoodOn g p (A * r) (Tm * r ^ 2) (Tp * r ^ 2),
      Real.sqrt (normSq0S (g q.2.1) q.1 2 (metricRicciAt (g q.2.1) q.1)) ≤ K / r ^ 2) →
    ordinaryNeighborhoodOn g p (A * r) (Tm * r ^ 2) (Tp * r ^ 2) ⊆
      transportNeighborhoodOn g kernel hkernel hJ p
        (A' * r) (Tm * r ^ 2) (Tp * r ^ 2) := by
  intro n hn α A K Tm Tp hα hαA hK hm hp
  refine ⟨one_lt_ordinaryComparisonContinuousThreshold n (hα.trans_le hαA), ?_⟩
  intro A' hA' E _ _ _ H _ I _ M _ _ _ _ _ _ hdim g J hflow hJ
    kernel hkernel p r hr hpast hRic q hq
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; exact Nat.ne_of_gt hn⟩
  have hAA : A < A' := by
    have hh := (le_max_left (A + 1) _).trans ((le_max_left _ _).trans hA')
    linarith
  have hsp : p.2.1 - Tm * r ^ 2 ≤ p.2.1 :=
    sub_le_self _ (mul_nonneg hm (sq_nonneg r))
  obtain ⟨hsq, hqt, hd⟩ := hq
  let a := p.2.1 - Tm * r ^ 2
  let b := max p.2.1 q.2.1
  have hab : a ≤ b := hsp.trans (le_max_left _ _)
  rcases hab.eq_or_lt with heq | hlt
  · have hpa : p.2.1 = a := le_antisymm ((le_max_left _ _).trans heq.ge) hsp
    have hqa : q.2.1 = a := le_antisymm ((le_max_right _ _).trans heq.ge) hsq
    have ht : q.2.1 = p.2.1 := hqa.trans hpa.symm
    have hsource : p.2.1 - Tm * r ^ 2 = p.2.1 := hpa.symm
    refine ⟨hpast, hsp, hsq, hqt, ?_⟩
    have hd' : distanceAtOn g kernel hkernel hJ p q p.2.2 le_rfl
        (le_of_eq ht.symm) < A' * r := by
      rw [distanceAtOn_same_time g kernel hkernel hJ p q ht]
      exact hd.trans_le (mul_le_mul_of_nonneg_right hAA.le hr.le)
    simpa only [hsource] using hd'
  · have hbJ : b ∈ J := by
      rcases le_total p.2.1 q.2.1 with h | h
      · simpa only [b, max_eq_right h] using q.2.2
      · simpa only [b, max_eq_left h] using p.2.2
    have hsub : Icc a b ⊆ J := hJ.out hpast hbJ
    let D := RealTimeInterval.closed a b hlt.le
    let S : SolutionOn (I := I) (M := M) D := { base := { metric := g } }
    have hrestricted : IsRicciFlowOn S.base.metric D.carrier := hflow.mono hsub
    have hS : IsSolutionOn S := hrestricted.isSolutionOn (uniqueDiffOn_Icc hlt)
    have hkc : IsEvolvingHeatKernel g a b kernel := hkernel a b hlt hsub
    let p' : SlabPoint M a b := ⟨p.1, p.2.1, hsp, le_max_left _ _⟩
    let q' : SlabPoint M a b := ⟨q.1, q.2.1, hsq, le_max_right _ _⟩
    have hep : timePointEmbedding hsub p' = p := rfl
    have heq : timePointEmbedding hsub q' = q := rfl
    have hq' : q' ∈ ordinaryNeighborhood g p'
        (A * r) (Tm * r ^ 2) (Tp * r ^ 2) := ⟨hsq, hqt, hd⟩
    have hRic' : ∀ z ∈ ordinaryNeighborhood g p'
        (A * r) (Tm * r ^ 2) (Tp * r ^ 2),
        Real.sqrt (normSq0S (S.base.metric z.2.1) z.1 2 (S.ricciAt z.2.1 z.1)) ≤
          K / r ^ 2 := by
      intro z hz
      have hz' : timePointEmbedding hsub z ∈ ordinaryNeighborhoodOn g p
          (A * r) (Tm * r ^ 2) (Tp * r ^ 2) := by
        rw [← hep]
        exact (show z ∈ timePointEmbedding hsub ⁻¹' ordinaryNeighborhoodOn g
          (timePointEmbedding hsub p') (A * r) (Tm * r ^ 2) (Tp * r ^ 2) from
          (ordinaryNeighborhoodOn_preimage g hsub p' (A * r)
            (Tm * r ^ 2) (Tp * r ^ 2)).symm ▸ hz)
      exact hRic (timePointEmbedding hsub z) hz'
    have hclosed := (ordinary_transport_neighborhoods_of_continuous_threshold
      n hn α A K Tm Tp hα hαA hK hm hp).2 A' hA' hdim S hS
      (fun _ h => h) (fun _ h => h) (hflow.metric_local_extension.mono hsub)
      kernel hkc p' r hr le_rfl
    have hout := hclosed.1 (Or.inl hRic') hq'
    have hout' : timePointEmbedding hsub q' ∈ transportNeighborhoodOn g
        kernel hkernel hJ (timePointEmbedding hsub p')
        (A' * r) (Tm * r ^ 2) (Tp * r ^ 2) := by
      exact (show q' ∈ timePointEmbedding hsub ⁻¹' transportNeighborhoodOn g
        kernel hkernel hJ (timePointEmbedding hsub p')
        (A' * r) (Tm * r ^ 2) (Tp * r ^ 2) from
        (transportNeighborhoodOn_preimage g kernel hkernel hJ hsub hkc p'
          (A' * r) (Tm * r ^ 2) (Tp * r ^ 2) le_rfl).symm ▸ hout)
    simpa only [hep, heq] using hout'

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

/-- Raw original-domain Ricci geometry constructs one actual kernel before all
parameters, poles, scales and admissible target times. Singleton domains and
both zero-duration faces are included. -/
theorem canonical_transport_subset_ordinary_on
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hn : 0 < Module.finrank ℝ E) (hJ : OrdConnected J) (hflow : IsRicciFlowOn g J) :
    letI : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
    let kernel := intervalHeatKernel g hJ hflow.metric_local_extension
    let hkernel := isEvolvingHeatKernelOn_intervalHeatKernel g hJ hflow.metric_local_extension
    ∀ α A K Tm Tp A' : ℝ, 0 < α → α ≤ A → 0 ≤ K → 0 ≤ Tm → 0 ≤ Tp →
      ordinaryComparisonContinuousThreshold (Module.finrank ℝ E) α A K Tm Tp ≤ A' →
    ∀ (p : TimePoint M J) (r : ℝ), 0 < r → p.2.1 - Tm * r ^ 2 ∈ J →
      (∀ q ∈ ordinaryNeighborhoodOn g p (A' * r) (Tm * r ^ 2) (Tp * r ^ 2),
        Real.sqrt (normSq0S (g q.2.1) q.1 2 (metricRicciAt (g q.2.1) q.1)) ≤ K / r ^ 2) →
      transportNeighborhoodOn g kernel hkernel hJ p (A * r) (Tm * r ^ 2) (Tp * r ^ 2) ⊆
        ordinaryNeighborhoodOn g p (A' * r) (Tm * r ^ 2) (Tp * r ^ 2) := by
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  dsimp only
  intro α A K Tm Tp A' hα hαA hK hm hp hA' p r hr hpast hRic
  exact (transport_subset_ordinary_on_of_continuous_threshold
    (Module.finrank ℝ E) hn α A K Tm Tp hα hαA hK hm hp).2 A' hA' rfl hflow hJ
    (intervalHeatKernel g hJ hflow.metric_local_extension)
    (isEvolvingHeatKernelOn_intervalHeatKernel g hJ hflow.metric_local_extension)
    p r hr hpast hRic

/-- One actual original-domain kernel before all ordinary-cap forward
comparisons, including absent numerical future endpoints and singleton time. -/
theorem canonical_ordinary_subset_transport_on
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hn : 0 < Module.finrank ℝ E) (hJ : OrdConnected J) (hflow : IsRicciFlowOn g J) :
    letI : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
    let kernel := intervalHeatKernel g hJ hflow.metric_local_extension
    let hkernel := isEvolvingHeatKernelOn_intervalHeatKernel g hJ hflow.metric_local_extension
    ∀ α A K Tm Tp A' : ℝ, 0 < α → α ≤ A → 0 ≤ K → 0 ≤ Tm → 0 ≤ Tp →
      ordinaryComparisonContinuousThreshold (Module.finrank ℝ E) α A K Tm Tp ≤ A' →
    ∀ (p : TimePoint M J) (r : ℝ), 0 < r → p.2.1 - Tm * r ^ 2 ∈ J →
      (∀ q ∈ ordinaryNeighborhoodOn g p (A * r) (Tm * r ^ 2) (Tp * r ^ 2),
        Real.sqrt (normSq0S (g q.2.1) q.1 2 (metricRicciAt (g q.2.1) q.1)) ≤ K / r ^ 2) →
      ordinaryNeighborhoodOn g p (A * r) (Tm * r ^ 2) (Tp * r ^ 2) ⊆
        transportNeighborhoodOn g kernel hkernel hJ p (A' * r) (Tm * r ^ 2) (Tp * r ^ 2) := by
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  dsimp only
  intro α A K Tm Tp A' hα hαA hK hm hp hA' p r hr hpast hRic
  exact (ordinary_subset_transport_on_of_continuous_threshold
    (Module.finrank ℝ E) hn α A K Tm Tp hα hαA hK hm hp).2 A' hA' rfl hflow hJ
    (intervalHeatKernel g hJ hflow.metric_local_extension)
    (isEvolvingHeatKernelOn_intervalHeatKernel g hJ hflow.metric_local_extension)
    p r hr hpast hRic

end RicciFlow.Bamler.Transport
