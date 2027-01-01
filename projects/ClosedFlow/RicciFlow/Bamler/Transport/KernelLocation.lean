/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.LocalHeatCutoff
import RicciFlow.Analysis.Heat.Evolving.ViscosityComparison
import RicciFlow.Geometry.Metric.WassersteinLocalization
import RicciFlow.Bamler.Variance.KernelBound
import RicciFlow.Analysis.Heat.Evolving.MetricSmoothRestriction

/-!
# Local Ricci control bounds the kernel worldline first moment

Bamler arXiv:2008.07093v3, Proposition9.5 (Prop_Var_location_Ric_bound),
as repaired to actual Ricci flow in integrated iteration136 prop:worldline-moment.
The same supplied kernel is used for expectation, probability and variance.
Every positive physical radius and the closed terminal time are retained.
Heat-kernel existence and Peng pseudolocality remain separate.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving DifferentialGeometry.PDE.RicciFlow
open scoped Topology ContDiff

namespace RicciFlow.Bamler.Transport
/-- Explicit dimensionless coefficient for the local kernel first moment. -/
def localKernelLocationConstant (n : ℕ) (α K : ℝ) : ℝ :=
  localHeatCutoffOuterRadius α K +
    Real.sqrt ((4 + (n - 1 : ℕ) * Real.pi ^ 2 / 2) / localHeatCutoffCoreRadius n α K)
/-- The dimensionless coefficient is strictly positive for every positive spatial ratio. -/
theorem localKernelLocationConstant_pos (n : ℕ) {α K : ℝ} (hα : 0 < α) :
    0 < localKernelLocationConstant n α K := by
  have hA := localHeatCutoffScale_pos (K := K) hα
  unfold localKernelLocationConstant localHeatCutoffOuterRadius
  positivity
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [PreconnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- The worldline bound inside an ambient slab, using its one supplied kernel. -/
theorem kernel_worldline_moment_le_on_subinterval
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a₀ b₀ t₀ r α K : ℝ} (hr : 0 < r) (hα : 0 < α) (hK : 0 ≤ K)
    (hslab : Icc a₀ b₀ ⊆ D.carrier)
    (hreg : Ioo a₀ b₀ ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a₀ b₀)
    (ha₀ : a₀ ≤ t₀ - r ^ 2) (hb₀ : t₀ ≤ b₀)
    (O : M)
    (hRic : ∀ s ∈ Icc (t₀ - r ^ 2) t₀, ∀ y : M,
      riemannianEDistOf (S.base.metric t₀) O y < ENNReal.ofReal (α*r) →
        Real.sqrt (normSq0S (S.base.metric s) y 2 (S.ricciAt s y)) ≤ K/r ^ 2)
    (kernel : KernelFunction M)
    (hkernel : IsEvolvingHeatKernel S.base.metric a₀ b₀ kernel) :
    (riemannianWassersteinOne (S.base.metric (t₀ - r ^ 2))
      (conjugateKernelProbability S.base.metric kernel hkernel ha₀
        (by nlinarith [sq_nonneg r]) hb₀ O)
      (Measure.dirac O).toProbabilityMeasure).toReal ≤
      localKernelLocationConstant (Module.finrank ℝ E) α K * r := by
  let a := t₀ - r ^ 2
  let c₀ := localHeatCutoffOuterRadius α K
  let c₁ := localHeatCutoffCoreRadius (Module.finrank ℝ E) α K
  let Hn : ℝ := 4 + (Module.finrank ℝ E - 1 : ℕ) * Real.pi ^ 2 / 2
  have hgap : a < t₀ := by dsimp only [a]; nlinarith [sq_pos_of_pos hr]
  have hc : 0 < c₁ := localHeatCutoffCoreRadius_pos (Module.finrank ℝ E) hα
  have hHn : 0 ≤ Hn := by dsimp only [Hn]; positivity
  obtain ⟨u,hu,hbounds,hvisc,hprops⟩ :=
    exists_local_heat_cutoff S hS hr hα hK
      (fun s hs => hslab ⟨ha₀.trans hs.1,hs.2.trans hb₀⟩)
      (fun s hs => hreg ⟨ha₀.trans_lt hs.1,hs.2.trans_le hb₀⟩)
      (hg.mono ha₀ hb₀) O hRic
  have hat : a ∈ Icc a t₀ := ⟨le_rfl,hgap.le⟩
  have hbt : t₀ ∈ Icc a t₀ := ⟨hgap.le,le_rfl⟩
  have hcenter : riemannianEDistOf (S.base.metric t₀) O O < ENNReal.ofReal (c₁*r) := by
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (mul_pos hc hr)
  have hcore : c₁ ≤ u t₀ O := (hprops t₀ hbt).2.2.2 O hcenter
  have hmass : c₁ ≤ ∫ y, u a y ∂conjugateKernelMeasure S.base.metric kernel t₀ O a :=
    hcore.trans (viscosity_subsolution_le_conjugate_integral hkernel ha₀ hgap hb₀
      u hu hvisc O)
  let ν := conjugateKernelProbability S.base.metric kernel hkernel ha₀ hgap.le hb₀ O
  have huc : Continuous (u a) := by
    rw [← continuousOn_univ]
    exact hu.comp (f := fun y : M => (a,y)) (by fun_prop)
      (fun y _ => ⟨hat,mem_univ y⟩)
  have hsupport (y : M) (hy : u a y ≠ 0) :
      (riemannianEDistOf (S.base.metric a) O y).toReal ≤ c₀*r := by
    have hmem : y ∈ tsupport (u a) := subset_closure hy
    exact (ENNReal.toReal_lt_of_lt_ofReal ((hprops a hat).2.1 hmem)).le
  have hmoment := riemannianWassersteinOne_dirac_le_of_localized_weight
    (S.base.metric a) ν O (u a) huc (fun y => (hbounds a hat y).1)
    (fun y => (hbounds a hat y).2) hc hmass hsupport
  have hSR (s : ℝ) (hs : s ∈ Ioo a₀ b₀) (y : M) (v : TangentSpace I y) :
      -2 * ricciTensor (S.base.metric s) y v v ≤
        deriv (fun q => (S.base.metric q).inner y v v) s := by
    have h := metricDerivAt S hS ⟨s,hreg hs⟩ y v v
    change HasDerivAt _ (-2 * metricRicciAt (S.base.metric s) y (vec2 v v)) s at h
    simpa only [DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor,
      SolutionOn.family_metric] using h.deriv.ge
  have hvar : (riemannianMetricVariance (S.base.metric a) (ν : Measure M)
      (ν : Measure M)).toReal ≤ Hn*r ^ 2 := by
    have h := hkernel.metricVariance_bound hg hSR ha₀ hgap.le hb₀ O O
    simp only [riemannianEDistOf_self,ENNReal.toReal_zero,zero_pow (by decide : 2 ≠ 0),
      zero_add] at h
    change (riemannianMetricVariance (S.base.metric a) (ν : Measure M)
      (ν : Measure M)).toReal ≤ Hn*(t₀-a) at h
    rwa [show t₀-a = r ^ 2 by dsimp only [a]; ring] at h
  have hroot : Real.sqrt ((riemannianMetricVariance (S.base.metric a)
      (ν : Measure M) (ν : Measure M)).toReal / c₁) ≤ Real.sqrt (Hn/c₁)*r := by
    calc
      _ ≤ Real.sqrt ((Hn*r ^ 2)/c₁) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hvar hc.le)
      _ = _ := by
        rw [show (Hn*r ^ 2)/c₁ = (Hn/c₁)*r ^ 2 by ring,
          Real.sqrt_mul (div_nonneg hHn hc.le),Real.sqrt_sq_eq_abs,abs_of_pos hr]
  change (riemannianWassersteinOne (S.base.metric a) ν
    (Measure.dirac O).toProbabilityMeasure).toReal ≤ (c₀+Real.sqrt (Hn/c₁))*r
  nlinarith [hmoment,hroot]

/-- The exact local-slab worldline bound from the repaired blueprint. -/
theorem kernel_worldline_moment_le
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t₀ r α K : ℝ} (hr : 0 < r) (hα : 0 < α) (hK : 0 ≤ K)
    (hslab : Icc (t₀ - r ^ 2) t₀ ⊆ D.carrier)
    (hreg : Ioo (t₀ - r ^ 2) t₀ ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric (t₀ - r ^ 2) t₀)
    (O : M)
    (hRic : ∀ s ∈ Icc (t₀ - r ^ 2) t₀, ∀ y : M,
      riemannianEDistOf (S.base.metric t₀) O y < ENNReal.ofReal (α*r) →
        Real.sqrt (normSq0S (S.base.metric s) y 2 (S.ricciAt s y)) ≤ K/r ^ 2)
    (kernel : KernelFunction M)
    (hkernel : IsEvolvingHeatKernel S.base.metric (t₀ - r ^ 2) t₀ kernel) :
    (riemannianWassersteinOne (S.base.metric (t₀ - r ^ 2))
      (conjugateKernelProbability S.base.metric kernel hkernel le_rfl
        (by nlinarith [sq_nonneg r]) le_rfl O)
      (Measure.dirac O).toProbabilityMeasure).toReal ≤
      localKernelLocationConstant (Module.finrank ℝ E) α K * r := by
  exact kernel_worldline_moment_le_on_subinterval S hS hr hα hK hslab hreg hg
    le_rfl le_rfl O hRic kernel hkernel

/-- The worldline estimate in the extended-valued transport metric. -/
theorem kernel_worldline_wasserstein_le
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t₀ r α K : ℝ} (hr : 0 < r) (hα : 0 < α) (hK : 0 ≤ K)
    (hslab : Icc (t₀ - r ^ 2) t₀ ⊆ D.carrier)
    (hreg : Ioo (t₀ - r ^ 2) t₀ ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric (t₀ - r ^ 2) t₀)
    (O : M)
    (hRic : ∀ s ∈ Icc (t₀ - r ^ 2) t₀, ∀ y : M,
      riemannianEDistOf (S.base.metric t₀) O y < ENNReal.ofReal (α*r) →
        Real.sqrt (normSq0S (S.base.metric s) y 2 (S.ricciAt s y)) ≤ K/r ^ 2)
    (kernel : KernelFunction M)
    (hkernel : IsEvolvingHeatKernel S.base.metric (t₀ - r ^ 2) t₀ kernel) :
    (riemannianWassersteinOne (S.base.metric (t₀ - r ^ 2))
      (conjugateKernelProbability S.base.metric kernel hkernel le_rfl
        (by nlinarith [sq_nonneg r]) le_rfl O)
      (Measure.dirac O).toProbabilityMeasure) ≤
      ENNReal.ofReal (localKernelLocationConstant (Module.finrank ℝ E) α K * r) := by
  apply (ENNReal.toReal_le_toReal (riemannianWassersteinOne_ne_top _ _ _)
    ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal
    (mul_nonneg (localKernelLocationConstant_pos (Module.finrank ℝ E) hα).le hr.le)]
  exact kernel_worldline_moment_le S hS hr hα hK hslab hreg hg O hRic kernel hkernel
end RicciFlow.Bamler.Transport
