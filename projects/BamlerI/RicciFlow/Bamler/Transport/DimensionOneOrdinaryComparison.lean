/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Transport.DimensionOneLocation
import RicciFlow.Bamler.Transport.IntervalNeighborhood

/-!
# Original-domain ordinary-to-transport comparison in dimension one

Bamler arXiv:2008.07093v3, Corollary 9.6(a), original super-Ricci scope in
physical dimension one. The accepted universal location constant and same-time
Wasserstein contraction suffice without either local Ricci-cap hypothesis.
All admitted time faces and zero durations use the same original interval kernel.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic RicciFlow.Analysis.Heat.Evolving
open scoped Topology ContDiff

namespace RicciFlow.Bamler.Transport

/-- A universal numerical threshold, continuous at both zero-duration faces. -/
def dimensionOneOrdinaryComparisonThreshold (A Tm Tp : ℝ) : ℝ :=
  1 + A + dimensionOneKernelLocationConstant * (Real.sqrt Tm + Real.sqrt (Tm + Tp))

/-- Joint continuity of the actual threshold; no geometric data enter it. -/
theorem continuous_dimensionOneOrdinaryComparisonThreshold :
    Continuous (fun p : ℝ × ℝ × ℝ => dimensionOneOrdinaryComparisonThreshold p.1 p.2.1 p.2.2) := by
  unfold dimensionOneOrdinaryComparisonThreshold
  fun_prop

/-- Positive source radius gives the source's convention of a threshold greater than one. -/
theorem one_lt_dimensionOneOrdinaryComparisonThreshold {A Tm Tp : ℝ} (hA : 0 < A) :
    1 < dimensionOneOrdinaryComparisonThreshold A Tm Tp := by
  have hc := dimensionOneKernelLocationConstant_pos
  have hm := Real.sqrt_nonneg Tm
  have hp := Real.sqrt_nonneg (Tm + Tp)
  unfold dimensionOneOrdinaryComparisonThreshold
  nlinarith

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [I.Boundaryless] [CompactSpace M] [T2Space M] [PreconnectedSpace M]
  [NeZero (Module.finrank ℝ E)]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem worldline_on_le
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hn : Module.finrank ℝ E = 1) (hJ : OrdConnected J)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J)
    (hSR : ∀ t ∈ interior J, ∀ x (v : TangentSpace I x),
      -2 * ricciTensor (g t) x v v ≤ deriv (fun q => (g q).inner x v v) t)
    (hK : IsEvolvingHeatKernelOn g J K) {s t : ℝ}
    (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t) (x : M) :
    (riemannianWassersteinOne (g s)
      (conjugateKernelProbabilityOn g K hK hJ hs ht hst x)
      (Measure.dirac x).toProbabilityMeasure).toReal ≤
        dimensionOneKernelLocationConstant * Real.sqrt (t - s) := by
  rcases hst.eq_or_lt with he | hlt
  · subst t
    simp only [conjugateKernelProbabilityOn_self, riemannianWassersteinOne_dirac_dirac,
      riemannianEDistOf_self, ENNReal.toReal_zero, sub_self, Real.sqrt_zero, mul_zero, le_refl]
  · have hsub : Icc s t ⊆ J := hJ.out hs ht
    have hkernel := hK s t hlt hsub
    have he : t - (Real.sqrt (t - s)) ^ 2 = s := by
      rw [Real.sq_sqrt (sub_nonneg.mpr hst)]
      ring
    have hh := kernel_worldline_moment_le_of_finrank_eq_one hn (hg.mono hsub)
      (fun v hv => hSR v ((interior_mono hsub) (by simpa only [interior_Icc] using hv))) hkernel
      (Real.sqrt_pos.mpr (sub_pos.mpr hlt)) (by rw [he]) le_rfl x
    simpa only [he] using! hh

/-- Actual interval transport is controlled by the original center-time distance
and two original-source worldline terms. Equal-time measures remain Dirac. -/
theorem distanceAtOn_le_of_finrank_eq_one
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hn : Module.finrank ℝ E = 1) (hJ : OrdConnected J)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J)
    (hSR : ∀ t ∈ interior J, ∀ x (v : TangentSpace I x),
      -2 * ricciTensor (g t) x v v ≤ deriv (fun q => (g q).inner x v v) t)
    (hK : IsEvolvingHeatKernelOn g J K) (p q : TimePoint M J) {s : ℝ}
    (hs : s ∈ J) (hsp : s ≤ p.2.1) (hsq : s ≤ q.2.1) :
    distanceAtOn g K hK hJ p q hs hsp hsq ≤
      (riemannianEDistOf (g p.2.1) p.1 q.1).toReal +
        dimensionOneKernelLocationConstant * (Real.sqrt (p.2.1 - s) + Real.sqrt (q.2.1 - s)) := by
  let νp := conjugateKernelProbabilityOn g K hK hJ hs p.2.2 hsp p.1
  let νx := conjugateKernelProbabilityOn g K hK hJ hs p.2.2 hsp q.1
  let νq := conjugateKernelProbabilityOn g K hK hJ hs q.2.2 hsq q.1
  let δ := (Measure.dirac q.1).toProbabilityMeasure
  have hpx : (riemannianWassersteinOne (g s) νp νx).toReal ≤
      (riemannianEDistOf (g p.2.1) p.1 q.1).toReal := by
    rcases hsp.eq_or_lt with he | hlt
    · subst s
      simp only [νp, νx, conjugateKernelProbabilityOn_self,
        riemannianWassersteinOne_dirac_dirac, le_refl]
    · have hsub : Icc s p.2.1 ⊆ J := hJ.out hs p.2.2
      have hk := hK s p.2.1 hlt hsub
      have hh := hk.conjugateKernelDistance_mono (hg.mono hsub) le_rfl hsp
        le_rfl le_rfl le_rfl le_rfl
        (fun v hv => hSR v ((interior_mono hsub) (by simpa only [interior_Icc] using hv))) p.1 q.1
      rw [conjugateKernelDistance_same_time] at hh
      exact hh
  have hx := worldline_on_le hn hJ hg hSR hK hs p.2.2 hsp q.1
  have hq := worldline_on_le hn hJ hg hSR hK hs q.2.2 hsq q.1
  let : PseudoMetricSpace M := (g s).toPseudoMetricSpace
  have h1 := ProbabilityMeasure.wassersteinOne_toReal_triangle νp νx νq
  have h2 := ProbabilityMeasure.wassersteinOne_toReal_triangle νx δ νq
  have hc : (riemannianWassersteinOne (g s) δ νq).toReal =
      (riemannianWassersteinOne (g s) νq δ).toReal :=
    congrArg ENNReal.toReal (ProbabilityMeasure.wassersteinOne_comm _ _)
  change (riemannianWassersteinOne (g s) νp νq).toReal ≤ _
  change (riemannianWassersteinOne (g s) νx δ).toReal ≤ _ at hx
  change (riemannianWassersteinOne (g s) νq δ).toReal ≤ _ at hq
  change (riemannianWassersteinOne (g s) νp νq).toReal ≤
    (riemannianWassersteinOne (g s) νp νx).toReal +
      (riemannianWassersteinOne (g s) νx νq).toReal at h1
  change (riemannianWassersteinOne (g s) νx νq).toReal ≤
    (riemannianWassersteinOne (g s) νx δ).toReal +
      (riemannianWassersteinOne (g s) δ νq).toReal at h2
  rw [hc] at h2
  nlinarith

/-- Original-super-Ricci Corollary 9.6(a) in dimension one, with the original
interval and both zero-duration faces. Neither printed curvature alternative is needed. -/
theorem ordinaryNeighborhoodOn_subset_transportNeighborhoodOn_of_finrank_eq_one
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hn : Module.finrank ℝ E = 1) (hJ : OrdConnected J)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J)
    (hSR : ∀ t ∈ interior J, ∀ x (v : TangentSpace I x),
      -2 * ricciTensor (g t) x v v ≤ deriv (fun q => (g q).inner x v v) t)
    (hK : IsEvolvingHeatKernelOn g J K)
    {A A' Tm Tp r : ℝ} (hm : 0 ≤ Tm) (hp : 0 ≤ Tp) (hr : 0 < r)
    (hA' : dimensionOneOrdinaryComparisonThreshold A Tm Tp ≤ A')
    (p : TimePoint M J) (hpast : p.2.1 - Tm * r ^ 2 ∈ J) :
    ordinaryNeighborhoodOn g p (A * r) (Tm * r ^ 2) (Tp * r ^ 2) ⊆
      transportNeighborhoodOn g K hK hJ p (A' * r) (Tm * r ^ 2) (Tp * r ^ 2) := by
  intro q hq
  have hsp : p.2.1 - Tm * r ^ 2 ≤ p.2.1 := sub_le_self _ (mul_nonneg hm (sq_nonneg r))
  refine ⟨hpast, hsp, hq.1, hq.2.1, ?_⟩
  have hh := distanceAtOn_le_of_finrank_eq_one hn hJ hg hSR hK p q hpast hsp hq.1
  have he : Real.sqrt (p.2.1 - (p.2.1 - Tm * r ^ 2)) = Real.sqrt Tm * r := by
    rw [show p.2.1 - (p.2.1 - Tm * r ^ 2) = Tm * r ^ 2 by ring,
      Real.sqrt_mul hm, Real.sqrt_sq_eq_abs, abs_of_pos hr]
  have hf : Real.sqrt (q.2.1 - (p.2.1 - Tm * r ^ 2)) ≤ Real.sqrt (Tm + Tp) * r := by
    calc
      _ ≤ Real.sqrt ((Tm + Tp) * r ^ 2) := Real.sqrt_le_sqrt (by linarith [hq.2.1])
      _ = _ := by rw [Real.sqrt_mul (add_nonneg hm hp), Real.sqrt_sq_eq_abs, abs_of_pos hr]
  rw [he] at hh
  have hc := dimensionOneKernelLocationConstant_pos
  have hsum := mul_le_mul_of_nonneg_left hf hc.le
  have hthreshold := mul_le_mul_of_nonneg_right hA' hr.le
  unfold dimensionOneOrdinaryComparisonThreshold at hthreshold
  have hx := hq.2.2
  nlinarith

end RicciFlow.Bamler.Transport

namespace RicciFlow.Bamler.Transport
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Raw one-dimensional super-Ricci geometry constructs one full original interval
kernel before all centers, scales and durations, and supplies the forward inclusion. -/
theorem canonical_ordinary_subset_transport_of_finrank_eq_one
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hn : Module.finrank ℝ E = 1) (hJ : OrdConnected J)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J)
    (hSR : ∀ t ∈ interior J, ∀ x (v : TangentSpace I x),
      -2 * ricciTensor (g t) x v v ≤ deriv (fun q => (g q).inner x v v) t) :
    letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
    let K := intervalHeatKernel g hJ hg
    let hK := isEvolvingHeatKernelOn_intervalHeatKernel g hJ hg
    ∀ A Tm Tp A' : ℝ, 0 ≤ Tm → 0 ≤ Tp →
      dimensionOneOrdinaryComparisonThreshold A Tm Tp ≤ A' →
      ∀ (p : TimePoint M J) (r : ℝ), 0 < r → p.2.1 - Tm * r ^ 2 ∈ J →
        ordinaryNeighborhoodOn g p (A * r) (Tm * r ^ 2) (Tp * r ^ 2) ⊆
          transportNeighborhoodOn g K hK hJ p (A' * r) (Tm * r ^ 2) (Tp * r ^ 2) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  dsimp only
  intro A Tm Tp A' hm hp hA' p r hr hpast
  exact ordinaryNeighborhoodOn_subset_transportNeighborhoodOn_of_finrank_eq_one
    hn hJ hg hSR (isEvolvingHeatKernelOn_intervalHeatKernel g hJ hg) hm hp hr hA' p hpast

end RicciFlow.Bamler.Transport
