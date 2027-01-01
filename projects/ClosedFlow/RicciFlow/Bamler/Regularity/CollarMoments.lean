/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Transport.TerminalWorldline
import RicciFlow.Geometry.Metric.Family.SecondMoments

/-! # Collar second moments from actual uniform geometry

This assembles the probability and evolution estimates. Producing the uniform
ball curvature and target-distance bounds from smooth collar convergence is a
separate geometric obligation; this module does not claim that obligation.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Transport
open scoped Topology ContDiff
namespace RicciFlow.Bamler.Regularity
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [PreconnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Uniform second moments for every center within actual distance L of the
terminal pole, under a Ricci bound on one actual terminal-metric ball. -/
theorem kernel_secondMoment_le_of_terminal_geometry
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a₀ b₀ θ b R Λ L : ℝ} (hgap : θ < b) (hR : 0 < R) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L)
    (hslab : Icc a₀ b₀ ⊆ D.carrier) (hreg : Ioo a₀ b₀ ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a₀ b₀)
    (ha : a₀ ≤ θ) (hb : b ≤ b₀) (O : M)
    (hRic : ∀ s ∈ Icc θ b, ∀ y : M,
      riemannianEDistOf (S.base.metric b) O y < ENNReal.ofReal R →
        Real.sqrt (normSq0S (S.base.metric s) y 2 (S.ricciAt s y)) ≤ Λ)
    (kernel : KernelFunction M) (hkernel : IsEvolvingHeatKernel S.base.metric a₀ b₀ kernel)
    (t : ℝ) (ht : t ∈ Icc θ b) (z : M)
    (hz : (riemannianEDistOf (S.base.metric t) z O).toReal ≤ L) :
    (∫ y, (riemannianEDistOf (S.base.metric t) z y).toReal ^ 2
      ∂(conjugateKernelProbability S.base.metric kernel hkernel (ha.trans ht.1) ht.2 hb O :
        Measure M)) ≤
      (L + (localKernelLocationConstant (Module.finrank ℝ E) (R / Real.sqrt (b-θ))
        (Λ*(b-θ)) + Real.sqrt (4 + (Module.finrank ℝ E - 1 : ℕ) * Real.pi ^ 2 / 2)) *
        Real.sqrt (b-θ)) ^ 2 := by
  let ν := conjugateKernelProbability S.base.metric kernel hkernel (ha.trans ht.1) ht.2 hb O
  let Hn : ℝ := 4 + (Module.finrank ℝ E - 1 : ℕ) * Real.pi ^ 2 / 2
  let C := localKernelLocationConstant (Module.finrank ℝ E) (R / Real.sqrt (b-θ)) (Λ*(b-θ))
  have hHn : 0 ≤ Hn := by dsimp only [Hn]; positivity
  have hC : 0 < C := localKernelLocationConstant_pos _
    (div_pos hR (Real.sqrt_pos.mpr (sub_pos.mpr hgap)))
  have hw := kernel_terminal_worldline_moment_le S hS hgap hR hΛ
    hslab hreg hg ha hb O hRic kernel hkernel t ht
  have hSR (s : ℝ) (hs : s ∈ Ioo a₀ b₀) (y : M) (v : TangentSpace I y) :
      -2 * ricciTensor (S.base.metric s) y v v ≤
        deriv (fun q => (S.base.metric q).inner y v v) s := by
    have h := metricDerivAt S hS ⟨s, hreg hs⟩ y v v
    change HasDerivAt _ (-2 * metricRicciAt (S.base.metric s) y (vec2 v v)) s at h
    simpa only [DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor,
      SolutionOn.family_metric] using h.deriv.ge
  have hv : (riemannianMetricVariance (S.base.metric t) (ν : Measure M)
      (ν : Measure M)).toReal ≤ Hn*(b-t) := by
    have h := hkernel.metricVariance_bound hg hSR (ha.trans ht.1) ht.2 hb O O
    simpa only [riemannianEDistOf_self, ENNReal.toReal_zero,
      zero_pow (by decide : 2 ≠ 0), zero_add, ν, Hn,
      coe_conjugateKernelProbability] using h
  have hroot := sqrt_riemannian_secondMoment_le_dist_add (S.base.metric t) ν z O
  have hvr : Real.sqrt (riemannianMetricVariance (S.base.metric t) (ν : Measure M)
      (ν : Measure M)).toReal ≤ Real.sqrt Hn * Real.sqrt (b-t) := by
    simpa only [Real.sqrt_mul hHn] using Real.sqrt_le_sqrt hv
  have htime : Real.sqrt (b-t) ≤ Real.sqrt (b-θ) :=
    Real.sqrt_le_sqrt (sub_le_sub_left ht.1 b)
  have hfin : Real.sqrt (∫ y, (riemannianEDistOf (S.base.metric t) z y).toReal ^ 2
      ∂(ν : Measure M)) ≤ L + (C + Real.sqrt Hn)*Real.sqrt (b-θ) := by
    have hp := mul_le_mul_of_nonneg_left htime (add_nonneg hC.le (Real.sqrt_nonneg Hn))
    change _ ≤ C*Real.sqrt (b-t) at hw
    linarith
  have hnonneg : 0 ≤ L + (C + Real.sqrt Hn)*Real.sqrt (b-θ) := by positivity
  have hsquare := (sq_le_sq₀ (Real.sqrt_nonneg
    (∫ y, (riemannianEDistOf (S.base.metric t) z y).toReal ^ 2 ∂(ν : Measure M)))
    hnonneg).mpr hfin
  rw [Real.sq_sqrt (integral_nonneg
    (fun y => sq_nonneg (riemannianEDistOf (S.base.metric t) z y).toReal))] at hsquare
  exact hsquare
end RicciFlow.Bamler.Regularity
