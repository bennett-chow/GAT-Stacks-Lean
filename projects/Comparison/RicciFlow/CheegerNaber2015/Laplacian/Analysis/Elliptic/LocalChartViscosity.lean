/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.ManifoldViscosity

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

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- Actual local upper-test bounds on a chart subdomain imply the weak
weighted-gradient inequality there. No inequality or Lipschitz control outside
that subdomain is assumed. -/
theorem weak_laplacian_ge_in_local_chart_of_upper_tests
    (g : SmoothRiemannianMetric I M) (a : M) {u : M → ℝ} {D : ℝ}
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩT : Ω ⊆ (extChartAt I a).target)
    (hu : LocallyLipschitzOn Ω (scalarOnE (I := I) a u))
    (hupper : ∀ y ∈ Ω, let x := (extChartAt I a).symm y; ∀ ψ : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ x →
      IsLocalMax (fun y => u y - ψ y) x → -D ≤ laplacian (LeviCivita g) g ψ x)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ω) (hφ0 : ∀ x, 0 ≤ φ x) :
    (∑ i, ∑ j, ∫ y, (chartInvGramOnE g a i j y * chartDensityOnE g a y) *
      lineDeriv ℝ (scalarOnE (I := I) a u) y (chartModelBasis E j) *
        fderiv ℝ φ y (chartModelBasis E i) ∂modelHaar) ≤
      ∫ y, D * (chartDensityOnE g a y * φ y) ∂modelHaar := by
  classical
  let ρ := chartDensityOnE g a
  let A := fun y => fun i j => chartInvGramOnE g a i j y
  let β := fun y => fun k => ∑ i, ∑ j, A y i j * chartChristoffel g a i j k y
  let e := chartModelBasis E
  let b := fun y => e.equivFunL.symm (β y)
  have hAc (i j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞ (fun y => A y i j) Ω :=
    (chartInvGramOnE_contDiffOn g a i j).mono hΩT
  have hΓ (i j k : Fin (Module.finrank ℝ E)) :
      ContDiffOn ℝ ∞ (chartChristoffel g a i j k) Ω := by
    simpa only [(isOpen_extChartAt_target (I := I) a).interior_eq] using
      (chartChristoffel_contDiffOn_interior g a i j k).mono
        (by simpa only [(isOpen_extChartAt_target (I := I) a).interior_eq] using hΩT)
  have hβ (k) : ContDiffOn ℝ ∞ (fun y => β y k) Ω :=
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hAc i j).mul (hΓ i j k)
  have hb : ContDiffOn ℝ ∞ b Ω :=
    e.equivFunL.symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr hβ)
  have hbrepr (y : E) (k) : e.repr (b y) k = β y k := by
    change e.equivFun (e.equivFun.symm (β y)) k = _
    rw [e.equivFun.apply_symm_apply]
  have hρ : ContDiffOn ℝ ∞ ρ Ω := (chartDensityOnE_contDiffOn g a).mono hΩT
  have hρpos (y : E) (hy : y ∈ Ω) : 0 < ρ y :=
    chartDensity_pos g a (extChartAt_symm_mem_trivializationAt_baseSet a (hΩT hy))
  have hdiv (y : E) (hy : y ∈ Ω) (j) :
      (∑ i, fderiv ℝ (fun z => A z i j * ρ z) y (e i)) + e.repr (b y) j * ρ y = 0 := by
    rw [hbrepr]
    have heq (i) : (fun z => A z i j * ρ z) =
        (fun z => chartDensityOnE g a z * chartInvGramOnE g a j i z) := by
      funext z
      dsimp only [A, ρ]
      rw [chartInvGramOnE_symm g a i j z, mul_comm]
    simp_rw [heq]
    have h := chartContractedChristoffel_holds_of_boundaryless g a (hΩT hy) j
    change β y j = -(1 / ρ y) *
      ∑ i, fderiv ℝ (fun z => chartDensityOnE g a z * chartInvGramOnE g a j i z) y (e i) at h
    have hn := (hρpos y hy).ne'
    field_simp [hn] at h
    linarith only [h]
  apply Analysis.Viscosity.elliptic_weak_le_of_upper_tests (μ := modelHaar) e hΩ
    hu
    ((contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr (hAc i)).of_le
      (WithTop.coe_le_coe.mpr le_top)) (fun y hy => chartInvGramOnE_posDef g a (hΩT hy))
    (hb.of_le (by norm_num)) (LipschitzWith.const D).locallyLipschitz.locallyLipschitzOn
    (hρ.of_le (by norm_num)) (fun y hy => (hρpos y hy).le) hdiv ?_ hφ hφc hφs hφ0
  intro y hy ψ hψ hm
  let x := (extChartAt I a).symm y
  have hx : x ∈ (chartAt H a).source := by
    simpa only [extChartAt_source] using (extChartAt I a).map_target (hΩT hy)
  have hxy : extChartAt I a x = y := (extChartAt I a).right_inv (hΩT hy)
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
  have h := hupper y hy (ψ ∘ extChartAt I a) hψM hmax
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
end DifferentialGeometry
