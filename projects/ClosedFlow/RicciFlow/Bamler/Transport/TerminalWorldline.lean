/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Transport.KernelLocation
import RicciFlow.Analysis.Heat.Evolving.TransportDistance

/-! # Worldline moments with a fixed terminal pole

A single Ricci bound on an actual terminal-metric ball controls every earlier
time in a compact collar, including the Dirac measure at the terminal time.
This is a supporting receiver for collar moments, not a convergence theorem.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology ContDiff
namespace RicciFlow.Bamler.Transport
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [PreconnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Uniform square-root decay of the first moment from a fixed terminal pole.
The radius and Ricci bound concern the actual terminal-metric ball. -/
theorem kernel_terminal_worldline_moment_le
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a₀ b₀ θ b R Λ : ℝ} (hgap : θ < b) (hR : 0 < R) (hΛ : 0 ≤ Λ)
    (hslab : Icc a₀ b₀ ⊆ D.carrier) (hreg : Ioo a₀ b₀ ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a₀ b₀)
    (ha : a₀ ≤ θ) (hb : b ≤ b₀) (O : M)
    (hRic : ∀ s ∈ Icc θ b, ∀ y : M,
      riemannianEDistOf (S.base.metric b) O y < ENNReal.ofReal R →
        Real.sqrt (normSq0S (S.base.metric s) y 2 (S.ricciAt s y)) ≤ Λ)
    (kernel : KernelFunction M) (hkernel : IsEvolvingHeatKernel S.base.metric a₀ b₀ kernel)
    (t : ℝ) (ht : t ∈ Icc θ b) :
    (riemannianWassersteinOne (S.base.metric t)
      (conjugateKernelProbability S.base.metric kernel hkernel (ha.trans ht.1) ht.2 hb O)
      (Measure.dirac O).toProbabilityMeasure).toReal ≤
      localKernelLocationConstant (Module.finrank ℝ E) (R / Real.sqrt (b-θ))
        (Λ*(b-θ)) * Real.sqrt (b-t) := by
  let α := R / Real.sqrt (b-θ)
  have hα : 0 < α := div_pos hR (Real.sqrt_pos.mpr (sub_pos.mpr hgap))
  rcases ht.2.eq_or_lt with he | he
  · subst t
    simp only [conjugateKernelProbability_self, riemannianWassersteinOne_dirac_dirac,
      riemannianEDistOf_self, ENNReal.toReal_zero, sub_self, Real.sqrt_zero, mul_zero,
      le_refl]
  let r := Real.sqrt (b-t)
  have hr : 0 < r := Real.sqrt_pos.mpr (sub_pos.mpr he)
  have hsq : r^2 = b-t := Real.sq_sqrt (sub_nonneg.mpr ht.2)
  have htEq : b-r^2 = t := by linarith
  have hrad : α*r ≤ R := by
    calc
      _ ≤ α*Real.sqrt (b-θ) := mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (sub_le_sub_left ht.1 b)) hα.le
      _ = R := div_mul_cancel₀ R (Real.sqrt_pos.mpr (sub_pos.mpr hgap)).ne'
  have hcurv : Λ ≤ (Λ*(b-θ))/r^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
    rw [hsq]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left ht.1 b) hΛ
  have hRic' : ∀ s ∈ Icc (b-r^2) b, ∀ y : M,
      riemannianEDistOf (S.base.metric b) O y < ENNReal.ofReal (α*r) →
        Real.sqrt (normSq0S (S.base.metric s) y 2 (S.ricciAt s y)) ≤ (Λ*(b-θ))/r^2 := by
    intro s hs y hy
    rw [htEq] at hs
    exact (hRic s ⟨ht.1.trans hs.1, hs.2⟩ y
      (hy.trans_le (ENNReal.ofReal_le_ofReal hrad))).trans hcurv
  have h := kernel_worldline_moment_le_on_subinterval S hS hr hα
    (mul_nonneg hΛ (sub_pos.mpr hgap).le) hslab hreg hg
    (by rw [htEq]; exact ha.trans ht.1) hb O hRic' kernel hkernel
  simpa only [htEq, α, r] using h
end RicciFlow.Bamler.Transport
