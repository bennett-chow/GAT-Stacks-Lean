/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.ViscosityDivergence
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

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- Intrinsic Lipschitz functions have locally Lipschitz actual coordinate representatives. -/
theorem locallyLipschitzOn_scalarOnE_of_intrinsic_lipschitz
    (g : SmoothRiemannianMetric I M) (a : M) {u : M → ℝ} {L : ℝ≥0}
    (hu : ∀ x y, edist (u x) (u y) ≤ (L : ENNReal) * riemannianEDistOf g x y) :
    LocallyLipschitzOn (extChartAt I a).target (scalarOnE (I := I) a u) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  intro y hy
  obtain ⟨C, s, hs, hC⟩ := Geometry.Riemannian.chart_inv_edist_le (I := I) a hy
  refine ⟨L * C, s, hs, ?_⟩
  intro z hz w hw
  have hb : riemannianEDistOf g ((extChartAt I a).symm z) ((extChartAt I a).symm w) ≤
      (C : ENNReal) * edist z w := hC z hz w hw
  exact (hu _ _).trans (by
    simpa only [ENNReal.coe_mul, mul_assoc] using mul_le_mul_right hb (L : ENNReal))

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- A smooth metric's actual upper-test Laplacian inequality yields the weighted
weak gradient inequality in every chart, including for nonsmooth Lipschitz functions. -/
theorem weak_laplacian_ge_in_chart_of_upper_tests
    (g : SmoothRiemannianMetric I M) (a : M) {u : M → ℝ} {L : ℝ≥0} {D : ℝ}
    (hu : ∀ x y, edist (u x) (u y) ≤ (L : ENNReal) * riemannianEDistOf g x y)
    (hupper : ∀ x : M, ∀ ψ : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ x →
      IsLocalMax (fun y => u y - ψ y) x → -D ≤ laplacian (LeviCivita g) g ψ x)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ (extChartAt I a).target) (hφ0 : ∀ x, 0 ≤ φ x) :
    (∑ i, ∑ j, ∫ y, (chartInvGramOnE g a i j y * chartDensityOnE g a y) *
      lineDeriv ℝ (scalarOnE (I := I) a u) y (chartModelBasis E j) *
        fderiv ℝ φ y (chartModelBasis E i) ∂modelHaar) ≤
      ∫ y, D * (chartDensityOnE g a y * φ y) ∂modelHaar := by
  classical
  let Ω := (extChartAt I a).target
  have hΩ : IsOpen Ω := isOpen_extChartAt_target a
  let ρ := chartDensityOnE g a
  let A := fun y => fun i j => chartInvGramOnE g a i j y
  let β := fun y => fun k => ∑ i, ∑ j, A y i j * chartChristoffel g a i j k y
  let e := chartModelBasis E
  let b := fun y => e.equivFunL.symm (β y)
  have hAc (i j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞ (fun y => A y i j) Ω :=
    chartInvGramOnE_contDiffOn g a i j
  have hΓ (i j k : Fin (Module.finrank ℝ E)) :
      ContDiffOn ℝ ∞ (chartChristoffel g a i j k) Ω := by
    simpa only [(isOpen_extChartAt_target (I := I) a).interior_eq] using
      chartChristoffel_contDiffOn_interior g a i j k
  have hβ (k) : ContDiffOn ℝ ∞ (fun y => β y k) Ω :=
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hAc i j).mul (hΓ i j k)
  have hb : ContDiffOn ℝ ∞ b Ω :=
    e.equivFunL.symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr hβ)
  have hbrepr (y : E) (k) : e.repr (b y) k = β y k := by
    change e.equivFun (e.equivFun.symm (β y)) k = _
    rw [e.equivFun.apply_symm_apply]
  have hρ : ContDiffOn ℝ ∞ ρ Ω := chartDensityOnE_contDiffOn g a
  have hρpos (y : E) (hy : y ∈ Ω) : 0 < ρ y :=
    chartDensity_pos g a (extChartAt_symm_mem_trivializationAt_baseSet a hy)
  have hdiv (y : E) (hy : y ∈ Ω) (j) :
      (∑ i, fderiv ℝ (fun z => A z i j * ρ z) y (e i)) + e.repr (b y) j * ρ y = 0 := by
    rw [hbrepr]
    have heq (i) : (fun z => A z i j * ρ z) =
        (fun z => chartDensityOnE g a z * chartInvGramOnE g a j i z) := by
      funext z
      dsimp only [A, ρ]
      rw [chartInvGramOnE_symm g a i j z, mul_comm]
    simp_rw [heq]
    have h := chartContractedChristoffel_holds_of_boundaryless g a hy j
    change β y j = -(1 / ρ y) *
      ∑ i, fderiv ℝ (fun z => chartDensityOnE g a z * chartInvGramOnE g a j i z) y (e i) at h
    have hn := (hρpos y hy).ne'
    field_simp [hn] at h
    linarith only [h]
  apply Analysis.Viscosity.elliptic_weak_le_of_upper_tests (μ := modelHaar) e hΩ
    (locallyLipschitzOn_scalarOnE_of_intrinsic_lipschitz g a hu)
    ((contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr (hAc i)).of_le
      (WithTop.coe_le_coe.mpr le_top)) (fun y hy => chartInvGramOnE_posDef g a hy)
    (hb.of_le (by norm_num)) (LipschitzWith.const D).locallyLipschitz.locallyLipschitzOn
    (hρ.of_le (by norm_num)) (fun y hy => (hρpos y hy).le) hdiv ?_ hφ hφc hφs hφ0
  intro y hy ψ hψ hm
  let x := (extChartAt I a).symm y
  have hx : x ∈ (chartAt H a).source := by
    simpa only [extChartAt_source] using (extChartAt I a).map_target hy
  have hxy : extChartAt I a x = y := (extChartAt I a).right_inv hy
  have hψM : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (ψ ∘ extChartAt I a) x :=
    hψ.contMDiff.contMDiffAt.comp x (contMDiffAt_extChartAt' hx)
  have hmax : IsLocalMax (fun z => u z - (ψ ∘ extChartAt I a) z) x := by
    have ht : Tendsto (extChartAt I a) (𝓝 x) (𝓝 y) := by
      rw [← hxy]
      exact (contMDiffAt_extChartAt' (I := I) (n := ∞) hx).continuousAt.tendsto
    have h := ht.eventually hm
    filter_upwards [h, (chartAt H a).open_source.mem_nhds hx] with z hz hzs
    simpa only [scalarOnE_def, Function.comp_apply, hxy,
      (extChartAt I a).left_inv (by simpa only [extChartAt_source] using hzs)] using hz
  have h := hupper x (ψ ∘ extChartAt I a) hψM hmax
  rw [laplacian_comp_extChartAt g a hx ((hψ.of_le (by norm_num)).contDiffAt), hxy] at h
  have hbexp : b y = ∑ k, β y k • e k := Module.Basis.equivFun_symm_apply e (β y)
  have hop : fderiv ℝ ψ y (b y) =
      ∑ i, ∑ j, A y i j * ∑ k, chartChristoffel g a i j k y * fderiv ℝ ψ y (e k) := by
    rw [hbexp, map_sum]
    simp only [map_smul, smul_eq_mul, β, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Finset.mul_sum, mul_assoc]
  rw [hop]
  simp only [mul_sub, Finset.sum_sub_distrib] at h
  linarith only [h]


private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A chart-supported smooth nonnegative test satisfies the actual manifold weak bound. -/
theorem integral_inner_gradFun_le_of_upper_tests_chart
    [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (a : M) {u : M → ℝ} {L : ℝ≥0} {D : ℝ}
    (hu : ∀ x y, edist (u x) (u y) ≤ (L : ENNReal) * riemannianEDistOf g x y)
    (hupper : ∀ x : M, ∀ ψ : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ x →
      IsLocalMax (fun y => u y - ψ y) x → -D ≤ laplacian (LeviCivita g) g ψ x)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ (chartAt H a).source) (hφ0 : ∀ x, 0 ≤ φ x) :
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
  have hb := weak_laplacian_ge_in_chart_of_upper_tests g a hu hupper
    (hF.of_le (by norm_num)) hFc hFs hF0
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

/-- Smooth compact tests globalize the actual upper-test Laplacian inequality.
Neither compactness of the manifold nor compact support of the Lipschitz function is required. -/
theorem integral_inner_gradFun_le_of_upper_tests
    [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} {L : ℝ≥0} {D : ℝ}
    (hu : ∀ x y, edist (u x) (u y) ≤ (L : ENNReal) * riemannianEDistOf g x y)
    (hupper : ∀ x : M, ∀ ψ : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ x →
      IsLocalMax (fun y => u y - ψ y) x → -D ≤ laplacian (LeviCivita g) g ψ x)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hφc : HasCompactSupport φ)
    (hφ0 : ∀ x, 0 ≤ φ x) :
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
  have hb (a : M) := integral_inner_gradFun_le_of_upper_tests_chart g a hu hupper
    (hf a) (hfc a) (hfs a) (fun x => mul_nonneg (ρ.nonneg a x) (hφ0 x))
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
