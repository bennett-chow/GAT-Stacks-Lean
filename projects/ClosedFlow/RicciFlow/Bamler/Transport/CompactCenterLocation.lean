/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Transport.KernelLocation
import RicciFlow.Bamler.Variance.CenterTransport
import RicciFlow.Analysis.Heat.Evolving.TransportDistance
import DifferentialGeometry.Geometry.Metric.Family.TensorNorm

/-!
# Uniform location of kernel centers on one compact Ricci flow

Compact smooth geometry produces a global Ricci norm bound. The existing
local worldline estimate then gives one square-root coefficient for every
time gap and every supplied kernel on the slab. Every actual `Hn`-center
inherits the same uniform pole-location bound by a Wasserstein triangle.

The coefficient may depend on the fixed flow and slab. No uniformity over
different flows or dimension-only Gaussian bound is asserted.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Variance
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

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [PreconnectedSpace M] in
private theorem exists_uniform_ricci_norm_bound
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hslab : Icc a b ⊆ D.carrier) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ q ∈ Icc a b, ∀ y : M,
      Real.sqrt (normSq0S (S.base.metric q) y 2 (S.ricciAt q y)) ≤ Λ := by
  obtain ⟨B, hB⟩ := exists_normSq0S_le_of_isCompact
    S.base.metric (fun q y => S.ricci q y)
    (hS.smoothMetric.metricTensor_cont.mono hslab) (hS.ricciCont.mono hslab)
    isCompact_Icc (isCompact_univ : IsCompact (univ : Set M))
  refine ⟨Real.sqrt (max B 0), Real.sqrt_nonneg _, fun q hq y => ?_⟩
  apply Real.sqrt_le_sqrt
  have hb := (hB q hq y (mem_univ y)).trans (le_max_left B 0)
  simpa only [SolutionOn.ricci, SolutionFamily.ricci_apply, SolutionOn.ricciAt] using hb

/-- One compact Ricci flow produces a square-root worldline bound before
all supplied kernels, time pairs and poles. Both time endpoints and zero
duration are included. No curvature bound is supplied by the caller. -/
theorem exists_uniform_kernel_worldline_bound
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a ≤ b) (hslab : Icc a b ⊆ D.carrier)
    (hreg : Ioo a b ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (kernel : KernelFunction M)
        (hkernel : IsEvolvingHeatKernel S.base.metric a b kernel),
      ∀ (s t : ℝ) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (x : M),
        (riemannianWassersteinOne (S.base.metric s)
          (conjugateKernelProbability S.base.metric kernel hkernel has hst htb x)
          (Measure.dirac x).toProbabilityMeasure).toReal ≤ C * Real.sqrt (t - s) := by
  obtain ⟨Λ, hΛ, hRic⟩ := exists_uniform_ricci_norm_bound S hS hslab
  let K₀ := Λ * (b - a)
  have hK₀ : 0 ≤ K₀ := mul_nonneg hΛ (sub_nonneg.mpr hab)
  refine ⟨localKernelLocationConstant (Module.finrank ℝ E) 1 K₀,
    localKernelLocationConstant_pos _ (by norm_num), ?_⟩
  intro kernel hkernel s t has hst htb x
  rcases hst.eq_or_lt with he | he
  · subst t
    simp only [conjugateKernelProbability_self, riemannianWassersteinOne_dirac_dirac,
      riemannianEDistOf_self, ENNReal.toReal_zero, sub_self, Real.sqrt_zero, mul_zero,
      le_refl]
  let r := Real.sqrt (t - s)
  have hr : 0 < r := Real.sqrt_pos.mpr (sub_pos.mpr he)
  have hsq : r ^ 2 = t - s := Real.sq_sqrt (sub_nonneg.mpr he.le)
  have hstart : t - r ^ 2 = s := by rw [hsq]; ring
  have hcurv : Λ ≤ K₀ / r ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
    rw [hsq]
    exact mul_le_mul_of_nonneg_left (sub_le_sub htb has) hΛ
  have hRic' : ∀ q ∈ Icc (t - r ^ 2) t, ∀ y : M,
      riemannianEDistOf (S.base.metric t) x y < ENNReal.ofReal (1 * r) →
        Real.sqrt (normSq0S (S.base.metric q) y 2 (S.ricciAt q y)) ≤ K₀ / r ^ 2 := by
    intro q hq y _
    rw [hstart] at hq
    exact (hRic q ⟨has.trans hq.1, hq.2.trans htb⟩ y).trans hcurv
  have hm := kernel_worldline_moment_le_on_subinterval S hS hr (by norm_num) hK₀
    hslab hreg hg (by rw [hstart]; exact has) htb x hRic' kernel hkernel
  simpa only [hstart, r] using hm

/-- On one compact Ricci flow every actual `Hn`-center lies within a
uniform square-root distance of its terminal pole, measured in the earlier
metric. The coefficient is chosen before all supplied kernels and centers. -/
theorem exists_uniform_hnCenter_location_bound
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a ≤ b) (hslab : Icc a b ⊆ D.carrier)
    (hreg : Ioo a b ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (kernel : KernelFunction M), IsEvolvingHeatKernel S.base.metric a b kernel →
      ∀ (s t : ℝ), a ≤ s → s ≤ t → t ≤ b →
      ∀ x z : M, IsHnCenter S.base.metric kernel x t s z →
        (riemannianEDistOf (S.base.metric s) x z).toReal ≤ C * Real.sqrt (t - s) := by
  obtain ⟨C, hC, hworld⟩ := exists_uniform_kernel_worldline_bound S hS hab hslab hreg hg
  refine ⟨C + Real.sqrt (Hn (Module.finrank ℝ E)),
    add_pos_of_pos_of_nonneg hC (Real.sqrt_nonneg _), ?_⟩
  intro kernel hkernel s t has hst htb x z hz
  let ν := conjugateKernelProbability S.base.metric kernel hkernel has hst htb x
  have htri := riemannianWassersteinOne_toReal_triangle (S.base.metric s)
    (Measure.dirac z).toProbabilityMeasure ν (Measure.dirac x).toProbabilityMeasure
  rw [riemannianWassersteinOne_dirac_dirac] at htri
  have hc := hz.wassersteinOne_dirac_le hkernel has htb
  have hw := hworld kernel hkernel s t has hst htb x
  have hd : (riemannianEDistOf (S.base.metric s) z x).toReal ≤
      Real.sqrt (Hn (Module.finrank ℝ E) * (t - s)) + C * Real.sqrt (t - s) :=
    htri.trans (add_le_add hc hw)
  rw [riemannianEDistOf_comm, Real.sqrt_mul (Hn_pos _).le] at hd
  nlinarith only [hd]

end RicciFlow.Bamler.Transport
