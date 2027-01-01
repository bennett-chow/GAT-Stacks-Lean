/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LocalChartViscosity
import DifferentialGeometry.Geometry.Operator.Laplacian.Coordinates
import DifferentialGeometry.Geometry.Operator.Hessian.TraceFormula
import DifferentialGeometry.Analysis.Integration.Measure.Gradient
import DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lipschitz.Basic
import DifferentialGeometry.Geometry.Operator.Gradient.PartitionOfUnity

/-! Actual manifold viscosity inequalities in coordinate weak form. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Integral.Measure
  Integral.DivergenceTheorem Tensor.Coordinates Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Local upper tests give the intrinsic weak inequality for a compact smooth
test supported inside both the chart and the specified open domain. -/
theorem integral_inner_gradFun_le_of_upper_tests_on_chart
    [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (a : M) {u : M → ℝ} {L : ℝ≥0} {D : ℝ}
    (hu : ∀ x y, edist (u x) (u y) ≤ (L : ENNReal) * riemannianEDistOf g x y)
    {U : Set M} (hU : IsOpen U)
    (hupper : ∀ x ∈ U, ∀ ψ : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ x →
      IsLocalMax (fun y => u y - ψ y) x → -D ≤ laplacian (LeviCivita g) g ψ x)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ (chartAt H a).source) (hφ0 : ∀ x, 0 ≤ φ x)
    (hφU : tsupport φ ⊆ U) :
    Integrable (fun x => g.inner x (gradFun g u x) (gradFun g φ x))
      (riemannianVolumeMeasure I M g) ∧
    (∫ x, g.inner x (gradFun g u x) (gradFun g φ x) ∂riemannianVolumeMeasure I M g) ≤
      D * ∫ x, φ x ∂riemannianVolumeMeasure I M g := by
  let Ω := (extChartAt I a).target
  have hΩ : IsOpen Ω := isOpen_extChartAt_target a
  let F := chartPullZero (I := I) a φ
  have hFc : HasCompactSupport F := hasCompactSupport_chartPullZero a hφc hφs
  have hFs : tsupport F ⊆ Ω := tsupport_chartPullZero_subset_target a hφc hφs
  have hF : ContDiff ℝ ∞ F :=
    (chartPullZero_contDiffOn a hφ).contDiff_of_tsupport_subset hΩ hFs
  have hF0 (y : E) : 0 ≤ F y := by
    by_cases hy : y ∈ Ω
    · rw [show F y = scalarOnE (I := I) a φ y from chartPullZero_mem a φ hy]
      exact hφ0 _
    · rw [show F y = 0 from chartPullZero_nmem a φ hy]
  have huL := locallyLipschitzOn_scalarOnE_of_intrinsic_lipschitz g a hu
  have hφL := ((scalarOnE_contDiffOn a hφ).of_le
    (by norm_num : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).locallyLipschitzOn_of_isOpen hΩ
  refine ⟨integrable_inner_gradFun_of_locallyLipschitzOn_chart g a u φ huL hφL hφc hφs, ?_⟩
  let Q := Ω ∩ (extChartAt I a).symm ⁻¹' U
  have hQ : IsOpen Q :=
    (continuousOn_extChartAt_symm a).isOpen_inter_preimage hΩ hU
  have hFQ : tsupport F ⊆ Q := by
    intro y hy
    refine ⟨hFs hy, ?_⟩
    obtain ⟨x, hx, rfl⟩ := tsupport_chartPullZero_subset_image a hφc hφs hy
    change (extChartAt I a).symm ((extChartAt I a) x) ∈ U
    rw [(extChartAt I a).left_inv (by simpa only [extChartAt_source] using hφs hx)]
    exact hφU hx
  have hb := weak_laplacian_ge_in_local_chart_of_upper_tests g a hQ
    (inter_subset_left : Q ⊆ Ω) (huL.mono inter_subset_left)
    (fun y hy => hupper ((extChartAt I a).symm y) hy.2)
    (hF.of_le (by norm_num)) hFc hFQ hF0
  let μ := modelHaar (E := E)
  let v := scalarOnE (I := I) a u
  let q := fun i j y => (chartInvGramOnE g a i j y * chartDensityOnE g a y) *
    lineDeriv ℝ v y (chartModelBasis E j) * fderiv ℝ F y (chartModelBasis E i)
  have hi (i j : Fin (Module.finrank ℝ E)) : Integrable (q i j) μ := by
    have hc : Continuous (fun y =>
        (chartInvGramOnE g a i j y * chartDensityOnE g a y) *
          fderiv ℝ F y (chartModelBasis E i)) :=
      ((((chartInvGramOnE_contDiffOn g a i j).continuousOn.mul
        (chartDensityOnE_contDiffOn g a).continuousOn).mul
        ((hF.continuous_fderiv (by simp)).clm_apply
          continuous_const).continuousOn).continuous_of_tsupport_subset hΩ
          (tsupport_mul_subset_right.trans
          ((tsupport_fderiv_apply_subset ℝ _).trans hFs)))
    have hh := huL.integrable_lineDeriv_mul_of_hasCompactSupport (μ := μ) hc
      (hFc.fderiv_apply ℝ (chartModelBasis E i)).mul_left
      (tsupport_mul_subset_right.trans ((tsupport_fderiv_apply_subset ℝ _).trans hFs))
      (chartModelBasis E j)
    convert hh using 1
    ext y
    dsimp only [q, v]
    ring
  have hqzero (y : E) (hy : y ∉ Ω) : (∑ i, ∑ j, q i j y) = 0 := by
    have hd : fderiv ℝ F y = 0 := fderiv_of_notMem_tsupport ℝ (fun h => hy (hFs h))
    simp only [q, hd, zero_apply, mul_zero, Finset.sum_const_zero]
  have hleft : (∫ x, g.inner x (gradFun g u x) (gradFun g φ x)
      ∂riemannianVolumeMeasure I M g) = ∑ i, ∑ j, ∫ y, q i j y ∂μ := by
    rw [integral_inner_gradFun_eq_integral_chartDensity g a u φ huL hφc hφs]
    have heq : (fun y => chartDensityOnE g a y *
        (∑ i, ∑ j, chartInvGramOnE g a i j y *
          lineDeriv ℝ v y (chartModelBasis E j) * fderiv ℝ F y (chartModelBasis E i))) =
        (fun y => ∑ i, ∑ j, q i j y) := by
      funext y
      simp only [Finset.mul_sum, q]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    change (∫ y in Ω, _ ∂μ) = _
    rw [heq, setIntegral_eq_integral_of_forall_compl_eq_zero hqzero]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hi i j)
  have hright : D * (∫ x, φ x ∂riemannianVolumeMeasure I M g) =
      ∫ y, D * (chartDensityOnE g a y * F y) ∂μ := by
    rw [integral_riemannianVolumeMeasure_eq_chartDensity_of_tsupport_subset g a hφc hφs
      hφ.continuous.measurable.aestronglyMeasurable]
    have heq : (∫ y in Ω, chartDensity g a ((extChartAt I a).symm y) *
        φ ((extChartAt I a).symm y) ∂μ) = ∫ y, chartDensityOnE g a y * F y ∂μ := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)
        (f := fun y => chartDensityOnE g a y * F y) (fun y hy => by
          rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hFs h)), mul_zero])]
      apply setIntegral_congr_fun hΩ.measurableSet
      intro y hy
      dsimp only
      rw [show F y = scalarOnE (I := I) a φ y from chartPullZero_mem a φ hy]
      rfl
    rw [heq, integral_const_mul]
  rw [hleft, hright]
  exact hb

/-- Compact smooth tests globalize the actual Laplacian inequality on any open
domain, without requiring upper-test bounds outside that domain. -/
theorem integral_inner_gradFun_le_of_upper_tests_on
    [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} {L : ℝ≥0} {D : ℝ}
    (hu : ∀ x y, edist (u x) (u y) ≤ (L : ENNReal) * riemannianEDistOf g x y)
    {U : Set M} (hU : IsOpen U)
    (hupper : ∀ x ∈ U, ∀ ψ : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ x →
      IsLocalMax (fun y => u y - ψ y) x → -D ≤ laplacian (LeviCivita g) g ψ x)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hφc : HasCompactSupport φ)
    (hφ0 : ∀ x, 0 ≤ φ x)
    (hφU : tsupport φ ⊆ U) :
    Integrable (fun x => g.inner x (gradFun g u x) (gradFun g φ x))
      (riemannianVolumeMeasure I M g) ∧
    (∫ x, g.inner x (gradFun g u x) (gradFun g φ x) ∂riemannianVolumeMeasure I M g) ≤
      D * ∫ x, φ x ∂riemannianVolumeMeasure I M g := by
  classical
  let ρ := chartAtlasPOU I M
  let S := ρ.toPartitionOfUnity.fintsupportOn (tsupport φ) hφc
  let f := fun a x => ρ a x * φ x
  let μ := riemannianVolumeMeasure I M g
  have hf (a : M) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f a) := (ρ a).contMDiff.mul hφ
  have hfc (a : M) : HasCompactSupport (f a) := hφc.mul_left
  have hfs (a : M) : tsupport (f a) ⊆ (chartAt H a).source :=
    tsupport_mul_subset_left.trans (chartAtlasPOU_isSubordinate I M a)
  have hb (a : M) := integral_inner_gradFun_le_of_upper_tests_on_chart g a hu hU hupper
    (hf a) (hfc a) (hfs a) (fun x => mul_nonneg (ρ.nonneg a x) (hφ0 x))
    (tsupport_mul_subset_right.trans hφU)
  have heq (x : M) : g.inner x (gradFun g u x) (gradFun g φ x) =
      ∑ a ∈ S, g.inner x (gradFun g u x) (gradFun g (f a) x) := by
    have h := gradientFun_eq_sum_fintsupportOn ρ hφc g (subset_tsupport φ)
      (subset_univ _) (hφ.mdifferentiableAt (by simp) (x := x))
    simp only [gradient_eq_gradFun] at h
    rw [h]
    exact map_sum _ _ _
  have hsum : Integrable (fun x => ∑ a ∈ S,
      g.inner x (gradFun g u x) (gradFun g (f a) x)) μ :=
    integrable_finsetSum S (fun a _ => (hb a).1)
  have hmass (x : M) : (∑ a ∈ S, f a x) = φ x :=
    ρ.toPartitionOfUnity.sum_fintsupportOn_smul hφc (subset_tsupport φ) (subset_univ _) x
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hfi (a : M) : Integrable (f a) μ := (hf a).continuous.integrable_of_hasCompactSupport (hfc a)
  refine ⟨hsum.congr (Eventually.of_forall fun x => (heq x).symm), ?_⟩
  simp_rw [heq]
  rw [integral_finsetSum S (fun a _ => (hb a).1)]
  calc
    _ ≤ ∑ a ∈ S, D * ∫ x, f a x ∂μ := Finset.sum_le_sum fun a _ => (hb a).2
    _ = D * ∫ x, φ x ∂μ := by
      rw [← Finset.mul_sum, ← integral_finsetSum S (fun a _ => hfi a)]
      simp only [hmass]

end DifferentialGeometry
