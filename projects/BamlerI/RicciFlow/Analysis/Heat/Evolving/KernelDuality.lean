/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.FiniteRegularityPairing
import RicciFlow.Geometry.Operator.Laplacian.FamilyFiniteRegularity
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Expectation differentiation for the same supplied kernel

ER-HK-duality (EntropyRevision, lemma expectation): the actual C2,1 interior
identity, terminal FTC with explicit absolute residual integrability, a closed
finite-regularity integrability producer, and the backward-time formula.
All measures use the same explicit K and hK. Kernel existence is not proved or
imported from a scaffold. The terminal measure is Dirac; no terminal density
or two-sided derivative at backward time zero is asserted.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.Coordinates
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem IsEvolvingHeatKernel.conjugate_moving_integral_hasDerivAt
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (htb : t ≤ b) (hr : r ∈ Ioo s t)
    {u : ℝ → M → ℝ} (hu : ParabolicC21On (I := I) u (Ioo s t)) (x : M) :
    HasDerivAt (fun q => ∫ y, u q y ∂conjugateKernelMeasure g K t x q)
      (∫ y, deriv (fun q => u q y) r -
        laplacian (LeviCivita (g r)) (g r) (u r) y ∂conjugateKernelMeasure g K t x r) r := by
  have hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => K x t p.2 p.1) (Ioo s t ×ˢ univ) :=
    (hK.smooth.contMDiff_earlier htb x).mono
      (fun p hp => ⟨⟨has.trans hp.1.1.le, hp.1.2⟩, hp.2⟩)
  have hvs : ContMDiff I 𝓘(ℝ) 2 (fun y => K x t y r) :=
    (contMDiffOn_univ.mp (hv.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (s := (univ : Set M)) (fun y _ => ⟨hr, mem_univ y⟩))).of_le (by decide)
  have hvt (y : M) (q : ℝ) (hq : q ∈ Ioo s t) :
      DifferentiableAt ℝ (fun z => K x t y z) q :=
    (hK.adjoint_hasDerivAt ⟨has.trans_lt hq.1, hq.2⟩ htb x y).differentiableAt
  have hvd : ContinuousOn (fun p : ℝ × M => deriv (fun q => K x t p.2 q) p.1)
      (Ioo s t ×ˢ univ) := by
    intro p hp
    have hs := timeDeriv_smoothAt
      (hv.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp))
      (m := (0 : ℕ∞ω)) (by decide)
    exact hs.continuousAt.continuousWithinAt
  have h := integral_mul_hasDerivAt_of_adjoint_heat_finiteRegularity isOpen_Ioo hr
    (fun α i j => (chartGramMatrix_joint_contMDiffOn g (Icc a b) hg.contMDiffOn α i j).mono
      (fun p hp => ⟨⟨has.trans hp.1.1.le, hp.1.2.le.trans htb⟩, hp.2⟩))
    hu.continuous (hu.continuousOn_timeDerivative isOpen_Ioo)
    (fun y q hq => hu.differentiableAt (isOpen_Ioo.mem_nhds hq) y) (hu.spatial r hr)
    hv.continuousOn hvd hvt hvs
    (fun y => hK.adjoint_hasDerivAt ⟨has.trans_lt hr.1, hr.2⟩ htb x y)
  have he (q : ℝ) (hq : q ∈ Ioo s t) (φ : M → ℝ) :
      (∫ y, φ y ∂conjugateKernelMeasure g K t x q) =
        ∫ y, φ y * K x t y q ∂riemannianMeasureFamily g q := by
    rw [← hK.kernelEvolution_eq_integral (has.trans hq.1.le) hq.2.le htb,
      kernelEvolution, ite_eq_right hq.2.ne']
    apply integral_congr_ae
    exact Eventually.of_forall (fun y => mul_comm _ _)
  rw [he r hr]
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hr] with q hq
  exact he q hq (u q)
end RicciFlow.Analysis.Heat.Evolving

namespace RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.Coordinates
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem IsEvolvingHeatKernel.conjugate_terminal_expectation
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {u : ℝ → M → ℝ} (hu : ParabolicC21On (I := I) u (Ioo s t))
    (huc : ContinuousOn (Function.uncurry u) (Icc s t ×ˢ univ)) (x : M)
    (hint : IntervalIntegrable (fun r => ∫ y, |deriv (fun q => u q y) r -
      laplacian (LeviCivita (g r)) (g r) (u r) y| ∂conjugateKernelMeasure g K t x r)
      volume s t) :
    u t x - ∫ y, u s y ∂conjugateKernelMeasure g K t x s =
      ∫ r in s..t, ∫ y, deriv (fun q => u q y) r -
        laplacian (LeviCivita (g r)) (g r) (u r) y ∂conjugateKernelMeasure g K t x r := by
  have hR : ContinuousOn (fun p : ℝ × M => deriv (fun q => u q p.2) p.1 -
      laplacian (LeviCivita (g p.1)) (g p.1) (u p.1) p.2) (Ioo s t ×ˢ univ) :=
    (hu.continuousOn_timeDerivative isOpen_Ioo).sub
      (hu.toSpatialC2On.laplacian_continuousOn g isOpen_Ioo.uniqueDiffOn
        (hg.contMDiffOn.mono (fun p hp => ⟨⟨has.trans hp.1.1.le, hp.1.2.le.trans htb⟩, hp.2⟩)))
  have hRc := hK.continuousOn_conjugate_moving_integral hg (has.trans_lt hst) htb x
    (J := Ioo s t) (fun r hr => ⟨has.trans hr.1.le, hr.2.le⟩)
    (fun r y => deriv (fun q => u q y) r - laplacian (LeviCivita (g r)) (g r) (u r) y) hR
  have hi : IntervalIntegrable (fun r => ∫ y, deriv (fun q => u q y) r -
      laplacian (LeviCivita (g r)) (g r) (u r) y ∂conjugateKernelMeasure g K t x r)
      volume s t := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hst.le] at hint ⊢
    apply hint.mono' (hRc.aestronglyMeasurable measurableSet_Ioo)
    exact Eventually.of_forall (fun r => by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun y => deriv (fun q => u q y) r - laplacian (LeviCivita (g r)) (g r) (u r) y))
  have hc := hK.continuousOn_conjugate_moving_integral hg (has.trans_lt hst) htb x
    (J := Icc s t) (fun r hr => ⟨has.trans hr.1, hr.2⟩) u huc
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst.le hc
    (fun r hr => hK.conjugate_moving_integral_hasDerivAt hg has htb hr hu x) hi
  rw [conjugateKernelMeasure_self, integral_dirac] at h
  exact h.symm

theorem IsEvolvingHeatKernel.absolute_residual_intervalIntegrable
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {u : ℝ → M → ℝ} (hu : ParabolicC21On (I := I) u (Icc s t)) (x : M) :
    IntervalIntegrable (fun r => ∫ y, |deriv (fun q => u q y) r -
      laplacian (LeviCivita (g r)) (g r) (u r) y| ∂conjugateKernelMeasure g K t x r)
      volume s t := by
  have hR : ContinuousOn (fun p : ℝ × M => derivWithin (fun q => u q p.2) (Icc s t) p.1 -
      laplacian (LeviCivita (g p.1)) (g p.1) (u p.1) p.2) (Icc s t ×ˢ univ) :=
    hu.timeDerivative.sub (hu.toSpatialC2On.laplacian_continuousOn g (uniqueDiffOn_Icc hst)
      (hg.contMDiffOn.mono (fun p hp => ⟨⟨has.trans hp.1.1, hp.1.2.trans htb⟩, hp.2⟩)))
  have hc := hK.continuousOn_conjugate_moving_integral hg (has.trans_lt hst) htb x
    (J := Icc s t) (fun r hr => ⟨has.trans hr.1, hr.2⟩)
    (fun r y => |derivWithin (fun q => u q y) (Icc s t) r -
      laplacian (LeviCivita (g r)) (g r) (u r) y|) hR.abs
  have hi := hc.intervalIntegrable_of_Icc (μ := volume) hst.le
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hst.le] at hi ⊢
  apply hi.congr_fun _ measurableSet_Ioo
  intro r hr
  dsimp only
  apply integral_congr_ae
  filter_upwards with y
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]

theorem IsEvolvingHeatKernel.conjugate_terminal_expectation_of_closed_regular
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {u : ℝ → M → ℝ} (hu : ParabolicC21On (I := I) u (Icc s t)) (x : M) :
    u t x - ∫ y, u s y ∂conjugateKernelMeasure g K t x s =
      ∫ r in s..t, ∫ y, deriv (fun q => u q y) r -
        laplacian (LeviCivita (g r)) (g r) (u r) y ∂conjugateKernelMeasure g K t x r :=
  hK.conjugate_terminal_expectation hg has hst htb
    (hu.mono_of_isOpen isOpen_Ioo Ioo_subset_Icc_self) hu.continuous x
    (hK.absolute_residual_intervalIntegrable hg has hst htb hu x)
end RicciFlow.Analysis.Heat.Evolving

namespace RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.Coordinates
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem IsEvolvingHeatKernel.conjugate_backwardScale_hasDerivAt
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t τ : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (htb : t ≤ b) (hτ : τ ∈ Ioo 0 (t - s))
    {u : ℝ → M → ℝ} (hu : ParabolicC21On (I := I) u (Ioo s t)) (x : M) :
    HasDerivAt (fun σ => ∫ y, u (t - σ) y ∂conjugateKernelMeasure g K t x (t - σ))
      (∫ y, deriv (fun σ => u (t - σ) y) τ +
        laplacian (LeviCivita (g (t - τ))) (g (t - τ)) (u (t - τ)) y
        ∂conjugateKernelMeasure g K t x (t - τ)) τ := by
  have hr : t - τ ∈ Ioo s t := by constructor <;> linarith [hτ.1, hτ.2]
  have ht : HasDerivAt (fun σ : ℝ => t - σ) (-1) τ := by
    simpa only [Pi.sub_apply, id_eq, zero_sub] using! (hasDerivAt_const τ t).sub (hasDerivAt_id τ)
  have h := (hK.conjugate_moving_integral_hasDerivAt hg has htb hr hu x).comp τ ht
  apply h.congr_deriv
  have hd (y : M) : deriv (fun σ => u (t - σ) y) τ = -deriv (fun q => u q y) (t - τ) := by
    have hh := ((hu.differentiableAt (isOpen_Ioo.mem_nhds hr) y).hasDerivAt).comp τ ht
    simpa only [Function.comp_def, mul_neg_one] using! hh.deriv
  simp_rw [hd]
  rw [mul_neg_one, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with y
  ring
end RicciFlow.Analysis.Heat.Evolving
