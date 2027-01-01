/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.SuperRicciFlow.DimensionOneCutoff
import RicciFlow.Analysis.Heat.Evolving.ViscosityComparison
import RicciFlow.Analysis.Heat.Evolving.CompactKernel
import RicciFlow.Analysis.Heat.Evolving.MetricSmoothRestriction
import RicciFlow.Geometry.Metric.WassersteinLocalization
import RicciFlow.Bamler.Variance.KernelBound

/-!
# Original super-Ricci worldline location in dimension one

Bamler arXiv:2008.07093v3, Proposition9.5, dimension-one specialization.
The same original kernel has positive mass in an ORIGINAL-slice radius 2r ball.
No fixed-terminal support or upper bound on metric expansion is assumed. The
universal coefficient is valid for every source alpha and local Ricci cap;
no full-dimensional scope change or sharp sqrt2 claim is made.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry.Flow.SuperRicciFlow
open scoped Topology ContDiff

namespace RicciFlow.Bamler.Transport

/-- Universal dimension-one location coefficient, independent of expansion or local caps. -/
def dimensionOneKernelLocationConstant : ℝ := 2 + Real.sqrt (4 / Real.exp (-(9/2 : ℝ)))

/-- The source coefficient is strictly positive. -/
theorem dimensionOneKernelLocationConstant_pos : 0 < dimensionOneKernelLocationConstant := by
  unfold dimensionOneKernelLocationConstant
  positivity

section Supplied

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [PreconnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual original-slice localized mass under dimension-one super-Ricci geometry. -/
theorem exists_original_slice_weight_of_finrank_eq_one
    {g : ℝ → SmoothRiemannianMetric I M} {a b t₀ r : ℝ}
    (hn : Module.finrank ℝ E = 1) (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ s ∈ Ioo a b, ∀ y (v : TangentSpace I y),
      -2 * ricciTensor (g s) y v v ≤ deriv (fun q => (g q).inner y v v) s)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel g a b K)
    (hr : 0 < r) (ha : a ≤ t₀ - r ^ 2) (hb : t₀ ≤ b) (O : M) :
    ∃ w : M → ℝ, Continuous w ∧ (∀ y, w y ∈ Icc 0 1) ∧
      (∀ y, w y ≠ 0 → (riemannianEDistOf (g (t₀ - r ^ 2)) O y).toReal < 2*r) ∧
      Real.exp (-(9/2 : ℝ)) ≤ ∫ y, w y ∂conjugateKernelMeasure g K t₀ O (t₀ - r ^ 2) := by
  let s := t₀ - r ^ 2
  have hgap : s < t₀ := by dsimp only [s]; nlinarith [sq_pos_of_pos hr]
  let u := fun q y => Real.exp (-(9/(2*r ^ 2))*(q-s)) *
    Real.quarticCutoff (((riemannianEDistOf (g q) O y).toReal-r)/r)
  obtain ⟨hu, _, hsub⟩ := distance_quarticCutoff_barrier_subsolution_of_finrank_eq_one
    hgap hn (hg.mono ha hb)
    (fun q hq => hSR q ⟨ha.trans_lt hq.1, hq.2.trans_le hb⟩) O hr
  change ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc s t₀ ×ˢ univ) at hu
  change IsViscosityHeatSubsolutionOn g u s t₀ at hsub
  have hmass := viscosity_subsolution_le_conjugate_integral hK ha hgap hb u hu hsub O
  have hu0 (y : M) : u s y =
      Real.quarticCutoff (((riemannianEDistOf (g s) O y).toReal-r)/r) := by
    simp only [u, sub_self, mul_zero, Real.exp_zero, one_mul]
  have hcenter : u t₀ O = Real.exp (-(9/2 : ℝ)) := by
    have hp : ((riemannianEDistOf (g t₀) O O).toReal-r)/r ≤ 0 := by
      rw [riemannianEDistOf_self, ENNReal.toReal_zero]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le
    have ht : -(9/(2*r ^ 2))*(t₀-s) = -(9/2 : ℝ) := by
      dsimp only [s]
      field_simp
      ring
    simp only [u, Real.quarticCutoff_eq_one hp, mul_one, ht]
  refine ⟨u s, ?_, ?_, ?_, ?_⟩
  · rw [← continuousOn_univ]
    exact hu.comp (f := fun y : M => (s,y)) (by fun_prop)
      (fun y _ => ⟨⟨le_rfl, hgap.le⟩, mem_univ _⟩)
  · intro y
    rw [hu0]
    exact Real.quarticCutoff_mem_Icc _
  · intro y hy
    by_contra hnot
    have hz : 1 ≤ ((riemannianEDistOf (g s) O y).toReal-r)/r :=
      (le_div_iff₀ hr).mpr (by linarith [le_of_not_gt hnot])
    exact hy (by rw [hu0, Real.quarticCutoff_eq_zero hz])
  · rwa [hcenter] at hmass

/-- Original Proposition9.5 in dimension one, for the same supplied super-Ricci kernel. -/
theorem kernel_worldline_moment_le_of_finrank_eq_one
    {g : ℝ → SmoothRiemannianMetric I M} {a b t₀ r : ℝ}
    (hn : Module.finrank ℝ E = 1) (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ s ∈ Ioo a b, ∀ y (v : TangentSpace I y),
      -2 * ricciTensor (g s) y v v ≤ deriv (fun q => (g q).inner y v v) s)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel g a b K)
    (hr : 0 < r) (ha : a ≤ t₀ - r ^ 2) (hb : t₀ ≤ b) (O : M) :
    (riemannianWassersteinOne (g (t₀ - r ^ 2))
      (conjugateKernelProbability g K hK ha (by nlinarith [sq_nonneg r]) hb O)
      (Measure.dirac O).toProbabilityMeasure).toReal ≤ dimensionOneKernelLocationConstant*r := by
  let s := t₀ - r ^ 2
  have hgap : s < t₀ := by dsimp only [s]; nlinarith [sq_pos_of_pos hr]
  let ν := conjugateKernelProbability g K hK ha hgap.le hb O
  let c : ℝ := Real.exp (-(9/2 : ℝ))
  have hc : 0 < c := Real.exp_pos _
  obtain ⟨w, hw, hbnd, hsupport, hmass⟩ :=
    exists_original_slice_weight_of_finrank_eq_one hn hg hSR hK hr ha hb O
  have hmoment := riemannianWassersteinOne_dirac_le_of_localized_weight (g s) ν O w hw
    (fun y => (hbnd y).1) (fun y => (hbnd y).2) hc hmass
    (fun y hy => (hsupport y hy).le)
  have hvar : (riemannianMetricVariance (g s) (ν : Measure M) (ν : Measure M)).toReal ≤
      4*r ^ 2 := by
    have hh := hK.metricVariance_bound hg hSR ha hgap.le hb O O
    simpa [hn, riemannianEDistOf_self, s, ν] using hh
  have hroot : Real.sqrt ((riemannianMetricVariance (g s) (ν : Measure M)
      (ν : Measure M)).toReal/c) ≤ Real.sqrt (4/c)*r := by
    calc
      _ ≤ Real.sqrt ((4*r ^ 2)/c) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hvar hc.le)
      _ = _ := by
        rw [show (4*r ^ 2)/c = (4/c)*r ^ 2 by ring,
          Real.sqrt_mul (by positivity : 0 ≤ (4:ℝ)/c),
          Real.sqrt_sq_eq_abs, abs_of_pos hr]
  change (riemannianWassersteinOne (g s) ν (Measure.dirac O).toProbabilityMeasure).toReal ≤ _
  unfold dimensionOneKernelLocationConstant
  dsimp only [c] at hroot
  nlinarith [hmoment, hroot]

end Supplied

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Raw compact connected one-dimensional super-Ricci geometry constructs one canonical
kernel before all scales and poles, with its original-source mass and location bound. -/
theorem canonical_kernel_worldline_location_of_finrank_eq_one
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} (hab : a < b)
    (hn : Module.finrank ℝ E = 1) (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ s ∈ Ioo a b, ∀ y (v : TangentSpace I y),
      -2 * ricciTensor (g s) y v v ≤ deriv (fun q => (g q).inner y v v) s) :
    letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
    let K := compactHeatKernel g hab hg
    let hK := isEvolvingHeatKernel_compactHeatKernel g hab hg
    ∀ t₀ r, 0 < r → ∀ (ha : a ≤ t₀ - r ^ 2) (hb : t₀ ≤ b) (O : M),
      (∃ w : M → ℝ, Continuous w ∧ (∀ y, w y ∈ Icc 0 1) ∧
        (∀ y, w y ≠ 0 → (riemannianEDistOf (g (t₀ - r ^ 2)) O y).toReal < 2*r) ∧
        Real.exp (-(9/2 : ℝ)) ≤ ∫ y, w y ∂conjugateKernelMeasure g K t₀ O (t₀ - r ^ 2)) ∧
      (riemannianWassersteinOne (g (t₀ - r ^ 2))
        (conjugateKernelProbability g K hK ha (by nlinarith [sq_nonneg r]) hb O)
        (Measure.dirac O).toProbabilityMeasure).toReal ≤ dimensionOneKernelLocationConstant*r := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  dsimp only
  intro t₀ r hr ha hb O
  have hK := isEvolvingHeatKernel_compactHeatKernel g hab hg
  exact ⟨exists_original_slice_weight_of_finrank_eq_one hn hg hSR hK hr ha hb O,
    kernel_worldline_moment_le_of_finrank_eq_one hn hg hSR hK hr ha hb O⟩

end RicciFlow.Bamler.Transport
