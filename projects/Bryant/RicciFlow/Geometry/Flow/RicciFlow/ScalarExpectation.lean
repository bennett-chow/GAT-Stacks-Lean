/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelExpectation
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.RicciTrace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Scalar expectation and exact Ricci energy

The scalar evolution equation and the actual conjugate kernel give an exact
energy identity, including carrier endpoints and the terminal Dirac slice.
Reference: Chow--Lu--Ni, Hamilton's Ricci Flow, GSM 77, chapter 2,
`RF scalar evolution`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The physical-time derivative of scalar expectation is twice the actual
conjugate expectation of the squared Ricci norm. -/
theorem integral_conjugate_scalar_hasDerivAt
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b t T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ht : t ∈ Ioo a T) (hTb : T ≤ b) (p : M) :
    HasDerivAt (fun s => ∫ x, metricScalarAt (S.base.metric s) x
      ∂conjugateKernelMeasure S.base.metric K T p s)
      (2 * ∫ x, normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)
        ∂conjugateKernelMeasure S.base.metric K T p t) t := by
  have hgs := hg.contMDiffOn_interior.mono
    (show Ioo a T ×ˢ (univ : Set M) ⊆ Ioo a b ×ˢ univ from
      fun _ hq => ⟨⟨hq.1.1, hq.1.2.trans_le hTb⟩, hq.2⟩)
  have hR := RicciFlow.Geometry.Operator.contMDiffOn_scalar_of_joint_metric_normed
    S.base.metric hgs
  have hd := conjugateKernelMeasure_integral_hasDerivAt hg hK ht hTb p
    (ψ := fun s x => metricScalarAt (S.base.metric s) x) hR
  apply hd.congr_deriv
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have hRt : HasDerivAt (fun s => metricScalarAt (S.base.metric s) x)
      (sliceLaplacian S.base.metric t (metricScalarAt (S.base.metric t)) x +
        2 * normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)) t := by
    have hh := (scalar_curvature_evolution S hS ⟨t, hflow ht⟩ x).hasDerivAt
      (J.regular_mem_nhds (hflow ht))
    simpa only [SolutionOn.scalar, SolutionFamily.scalar, laplacianAt, flowG,
      SolutionFamily.connection, SolutionFamily.metric, sliceLaplacian,
      LeviCivita_eq_leviCivitaConnectionOfMetric, SolutionOn.ricci,
      SolutionFamily.ricci_apply, SolutionFamily.ricciAt, SolutionOn.family] using! hh
  rw [hRt.deriv]
  ring

/-- Ricci energy is time-integrable and equals half the increase in scalar
expectation. Only interior derivatives are used; the earliest slab face,
the terminal Dirac slice, and equal comparison times are included. -/
theorem integral_conjugate_ricciSq_integrable_and_eq
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b u v T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hau : a ≤ u) (huv : u ≤ v) (hvT : v ≤ T) (hTb : T ≤ b)
    (hcarrier : Icc u v ⊆ J.carrier) (p : M) :
    IntervalIntegrable (fun t => ∫ x,
      normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)
        ∂conjugateKernelMeasure S.base.metric K T p t) volume u v ∧
    2 * (∫ t in u..v, ∫ x,
      normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)
        ∂conjugateKernelMeasure S.base.metric K T p t) =
      (∫ x, metricScalarAt (S.base.metric v) x
        ∂conjugateKernelMeasure S.base.metric K T p v) -
      ∫ x, metricScalarAt (S.base.metric u) x
        ∂conjugateKernelMeasure S.base.metric K T p u := by
  rcases eq_or_lt_of_le huv with rfl | huv'
  · simp
  let F := fun t => ∫ x, metricScalarAt (S.base.metric t) x
    ∂conjugateKernelMeasure S.base.metric K T p t
  let G := fun t => ∫ x, normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)
    ∂conjugateKernelMeasure S.base.metric K T p t
  have hR : ContinuousOn (fun q : ℝ × M => metricScalarAt (S.base.metric q.1) q.2)
      (Icc u v ×ˢ univ) := by
    simpa only [SolutionOn.scalar, SolutionFamily.scalar, SolutionOn.family] using
      hS.scalarCont.mono (prod_mono hcarrier Subset.rfl)
  have hFc : ContinuousOn F (Icc u v) :=
    hK.continuousOn_conjugate_moving_integral hg (hau.trans_lt (huv'.trans_le hvT)) hTb p
      (fun t ht => ⟨hau.trans ht.1, ht.2.trans hvT⟩) _ hR
  have hFd (t : ℝ) (ht : t ∈ Ioo u v) : HasDerivAt F (2 * G t) t :=
    integral_conjugate_scalar_hasDerivAt S hS hflow hg hK
      ⟨hau.trans_lt ht.1, ht.2.trans_le hvT⟩ hTb p
  have hGpos (t : ℝ) : 0 ≤ G t := integral_nonneg (fun x => normSq0S_nonneg _ _ _ _)
  have h2i : IntervalIntegrable (fun t => 2 * G t) volume u v := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := F)
    · simpa only [uIcc_of_le huv] using hFc
    · simpa only [min_eq_left huv, max_eq_right huv] using hFd
    · intro t _
      exact mul_nonneg (by norm_num) (hGpos t)
  have hGi : IntervalIntegrable G volume u v := by
    have hi := h2i.const_mul (1 / 2 : ℝ)
    convert hi using 1
    ext t
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hFc hFd h2i
  rw [intervalIntegral.integral_const_mul] at hFTC
  exact ⟨hGi, hFTC⟩

/-- Actual scalar expectation is nondecreasing in physical time. -/
theorem integral_conjugate_scalar_mono
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b u v T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hau : a ≤ u) (huv : u ≤ v) (hvT : v ≤ T) (hTb : T ≤ b)
    (hcarrier : Icc u v ⊆ J.carrier) (p : M) :
    (∫ x, metricScalarAt (S.base.metric u) x
      ∂conjugateKernelMeasure S.base.metric K T p u) ≤
    ∫ x, metricScalarAt (S.base.metric v) x
      ∂conjugateKernelMeasure S.base.metric K T p v := by
  have heq := (integral_conjugate_ricciSq_integrable_and_eq S hS hflow hg hK
    hau huv hvT hTb hcarrier p).2
  have hn : 0 ≤ (∫ t in u..v, ∫ x,
      normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)
        ∂conjugateKernelMeasure S.base.metric K T p t) :=
    intervalIntegral.integral_nonneg huv
      (fun _ _ => integral_nonneg (fun x => normSq0S_nonneg _ _ _ _))
  linarith only [heq, hn]

end DifferentialGeometry.PDE.RicciFlow
