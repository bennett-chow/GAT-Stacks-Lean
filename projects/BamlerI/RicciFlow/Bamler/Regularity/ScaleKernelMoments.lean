/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.CollarMoments
import RicciFlow.Geometry.Curvature.Bounds.RicciTensorNorm
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Defs

/-!
# Scale-dependent moments of the actual conjugate kernel

A curvature bound at the parabolic scale gives a dimension-only second-moment
coefficient. Expanding curvature cylinders then give the same estimate
simultaneously on every smaller positive time scale in a fixed finite window.
The original kernel, terminal pole and earlier-slice distance are retained.
This supplies source estimates for a delta-trace argument; passing these
estimates to an actual geometric kernel limit remains a separate step.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Transport
open scoped ContDiff Topology ENNReal

namespace RicciFlow.Bamler.Regularity

/-- The same dimensional coefficient at every time scale and for every flow. -/
def scaleKernelSecondMomentConstant (n : ℕ) : ℝ :=
  (localKernelLocationConstant n 1 ((n : ℝ) ^ 2) +
    Real.sqrt (4 + (n - 1 : ℕ) * Real.pi ^ 2 / 2)) ^ 2

/-- The dimensional coefficient is strictly positive. -/
theorem scaleKernelSecondMomentConstant_pos (n : ℕ) :
    0 < scaleKernelSecondMomentConstant n := by
  apply sq_pos_of_pos
  exact add_pos_of_pos_of_nonneg (localKernelLocationConstant_pos n (by norm_num))
    (Real.sqrt_nonneg _)

section SingleFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [PreconnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A genuine parabolic-scale curvature bound yields a dimension-only moment
bound throughout the whole closed collar, including its terminal Dirac face. -/
theorem kernel_secondMoment_le_scale_of_curvature
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a₀ b₀ b tau : ℝ} (htau : 0 < tau)
    (hslab : Icc a₀ b₀ ⊆ D.carrier) (hreg : Ioo a₀ b₀ ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a₀ b₀)
    (ha : a₀ ≤ b - tau) (hb : b ≤ b₀) (O : M)
    (hRm : ∀ s ∈ Icc (b - tau) b, ∀ y ∈
      riemannianBallOf (S.base.metric b) O (Real.sqrt tau),
      curvDerivNorm 0 (S.base.metric s) y ≤ tau⁻¹)
    (K : KernelFunction M) (hK : IsEvolvingHeatKernel S.base.metric a₀ b₀ K)
    (t : ℝ) (ht : t ∈ Icc (b - tau) b) :
    (∫ y, (riemannianEDistOf (S.base.metric t) O y).toReal ^ 2
      ∂(conjugateKernelProbability S.base.metric K hK (ha.trans ht.1) ht.2 hb O :
        Measure M)) ≤ scaleKernelSecondMomentConstant (Module.finrank ℝ E) * tau := by
  have hgap : b - tau < b := sub_lt_self b htau
  have hRic (s : ℝ) (hs : s ∈ Icc (b - tau) b) (y : M)
      (hy : riemannianEDistOf (S.base.metric b) O y < ENNReal.ofReal (Real.sqrt tau)) :
      Real.sqrt (Tensor0SBundle.normSq0S (S.base.metric s) y 2 (S.ricciAt s y)) ≤
        (Module.finrank ℝ E : ℝ) ^ 2 * tau⁻¹ :=
    (sqrt_normSq_metricRicci_le_curvDerivNorm _ y).trans
      (mul_le_mul_of_nonneg_left (hRm s hs y hy) (sq_nonneg _))
  have h := kernel_secondMoment_le_of_terminal_geometry S hS hgap
    (Real.sqrt_pos.mpr htau) (by positivity) (le_refl 0) hslab hreg hg ha hb O hRic K hK t ht
    O (by simp only [riemannianEDistOf_self, ENNReal.toReal_zero, le_refl])
  have htime : b - (b - tau) = tau := by ring
  have hpar : ((Module.finrank ℝ E : ℝ) ^ 2 * tau⁻¹) * tau =
      (Module.finrank ℝ E : ℝ) ^ 2 := by rw [mul_assoc, inv_mul_cancel₀ htau.ne', mul_one]
  simpa only [htime, div_self (Real.sqrt_pos.mpr htau).ne', hpar, zero_add,
    mul_pow, Real.sq_sqrt htau.le, scaleKernelSecondMomentConstant] using h

end SingleFlow

universe u uE uH
section ExpandingCylinders
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
private local instance (P : PointedRiemannianManifold I) : MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold I) : BorelSpace P.M := ⟨rfl⟩

/-- Expanding actual curvature cylinders give one tail on which the SAME
coefficient works simultaneously for every positive scale at most `T`.
No moment estimate, entropy bound or kernel convergence is an input. -/
theorem eventually_kernel_secondMoment_le_all_small_scales
    (X : PointedRiemannianSeq.{u, uE, uH} I)
    [∀ i, CompactSpace (X.obj i).M] [∀ i, ConnectedSpace (X.obj i).M]
    (g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M) (J : ℕ → Set ℝ)
    (hflow : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i) (J i))
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernelOn (g i) (J i) (K i))
    {R : ℕ → ℝ} (hR : ∀ i, 0 < R i) (hRinf : Tendsto R atTop atTop)
    (hwindow : ∀ᶠ i in atTop, Icc (-(R i ^ 2)) 0 ⊆ J i)
    (hRm : ∀ᶠ i in atTop, ∀ s ∈ Icc (-(R i ^ 2)) 0,
      ∀ y ∈ riemannianBallOf (g i 0) (X.obj i).basepoint (R i),
        curvDerivNorm 0 (g i s) y ≤ (R i)⁻¹ ^ 2)
    (T : ℝ) (hT : 0 < T) :
    ∀ᶠ i in atTop, ∀ tau ∈ Ioc 0 T,
      (∫ y, (riemannianEDistOf (g i (-tau)) (X.obj i).basepoint y).toReal ^ 2
        ∂conjugateKernelMeasure (g i) (K i) 0 (X.obj i).basepoint (-tau)) ≤
      scaleKernelSecondMomentConstant (Module.finrank ℝ E) * tau := by
  have hlarge := hRinf.eventually (eventually_ge_atTop (Real.sqrt T))
  filter_upwards [hwindow, hRm, hlarge] with i hiwindow hiRm hiR
  have hTR : T ≤ R i ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg T) hiR 2
    simpa only [Real.sq_sqrt hT.le] using h
  have hgap : -(R i ^ 2) < 0 := neg_lt_zero.mpr (sq_pos_of_pos (hR i))
  let D := RealTimeInterval.closed (-(R i ^ 2)) 0 hgap.le
  let S : SolutionOn (I := I) (M := (X.obj i).M) D := { base.metric := g i }
  have hrestricted : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier :=
    (hflow i).mono hiwindow
  have hS : IsSolutionOn S := hrestricted.isSolutionOn_of_ordConnected
    ordConnected_Icc hgap (fun _ ht => ht)
  have hg : MetricFamilyLocallySmoothOn (g i) (-(R i ^ 2)) 0 :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn (hflow i).metric_local_extension hiwindow
  have hk : IsEvolvingHeatKernel (g i) (-(R i ^ 2)) 0 (K i) :=
    hK i _ _ hgap hiwindow
  intro tau htau
  have hscale : tau ≤ R i ^ 2 := htau.2.trans hTR
  have hradius : Real.sqrt tau ≤ R i := by
    exact (Real.sqrt_le_sqrt hscale).trans_eq (Real.sqrt_sq (hR i).le)
  have hcurv : ∀ s ∈ Icc (0 - tau) 0, ∀ y ∈
      riemannianBallOf (S.base.metric 0) (X.obj i).basepoint (Real.sqrt tau),
        curvDerivNorm 0 (S.base.metric s) y ≤ tau⁻¹ := by
    intro s hs y hy
    have hsi : s ∈ Icc (-(R i ^ 2)) 0 := ⟨by linarith only [hs.1, hscale], hs.2⟩
    have hyr : y ∈ riemannianBallOf (g i 0) (X.obj i).basepoint (R i) :=
      hy.trans_le (ENNReal.ofReal_le_ofReal hradius)
    have hinv : (R i)⁻¹ ^ 2 ≤ tau⁻¹ := by
      rw [inv_pow]
      exact inv_anti₀ htau.1 hscale
    exact (hiRm s hsi y hyr).trans hinv
  have hm := kernel_secondMoment_le_scale_of_curvature S hS htau.1
    (fun _ ht => ht) (fun _ ht => ht) hg (by linarith only [hscale]) le_rfl
    (X.obj i).basepoint hcurv (K i) hk (-tau) (by
      simp only [zero_sub, left_mem_Icc]
      exact neg_nonpos.mpr htau.1.le)
  simpa only [coe_conjugateKernelProbability, SolutionOn.family_metric] using hm

end ExpandingCylinders
end RicciFlow.Bamler.Regularity
