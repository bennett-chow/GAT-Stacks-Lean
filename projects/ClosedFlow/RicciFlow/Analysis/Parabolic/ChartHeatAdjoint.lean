/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.Derivative.AdjointDivergence
import RicciFlow.Analysis.Parabolic.HeatAdjoint
import DifferentialGeometry.Analysis.Calculus.SecondDerivative.Prod
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityFamily
import DifferentialGeometry.Geometry.Metric.Family.ChartHeatRegularity
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
import DifferentialGeometry.Geometry.Operator.Hessian.TraceFormula

/-!
# The coordinate formula for the heat adjoint

The principal coefficients, drift, density, volume rate, and Levi-Civita
Laplacian below all come from the same actual metric family. The contracted
Christoffel drift is the drift in `∂t - Δ`, so the coordinate formal adjoint
of a density-weighted test equals the density times `heatAdjoint`.

This is a pointwise identity. It makes no claim yet about weak-solution
integrability, zero extension of chart tests, or global assembly.
-/

set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold Set DifferentialGeometry
open DifferentialGeometry.Analysis DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open scoped ContDiff Manifold Topology

namespace RicciFlow.Analysis.Parabolic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The coordinate formal adjoint of a density-weighted scalar is the density
times the actual evolving-volume heat adjoint. No Ricci equation is assumed. -/
theorem chart_heat_adjoint_eq
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn D g) {J : Set ℝ} (hJ : IsOpen J)
    (hJreg : J ⊆ D.regular) {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (J ×ˢ univ))
    (a : M) {p : ℝ × E} (hp : p ∈ J ×ˢ (extChartAt I a).target) :
    let ρ := fun q : ℝ × E => chartDensityOnE (g q.1) a q.2
    let A := fun i j : Fin (Module.finrank ℝ E) =>
      fun q : ℝ × E => chartInvGramOnE (g q.1) a i j q.2
    let beta := fun k : Fin (Module.finrank ℝ E) => fun q : ℝ × E =>
      ∑ i, ∑ j, A i j q * chartChristoffel (g q.1) a i j k q.2
    let φ := fun q : ℝ × E => u q.1 ((extChartAt I a).symm q.2);
    -(∑ i, ∑ j, fderiv ℝ (fderiv ℝ (fun q => A i j q * (ρ q * φ q)))
      p (0, chartModelBasis E j) (0, chartModelBasis E i)) -
      (∑ j, fderiv ℝ (fun q => beta j q * (ρ q * φ q))
        p (0, chartModelBasis E j)) -
      fderiv ℝ (fun q => ρ q * φ q) p (1, 0) =
        ρ p * heatAdjoint g u p.1 ((extChartAt I a).symm p.2) := by
  intro ρ A beta φ
  let Ω := J ×ˢ (extChartAt I a).target
  have hΩ : IsOpen Ω := hJ.prod (isOpen_extChartAt_target a)
  have hρ : ContDiffOn ℝ ∞ ρ Ω := chartDensityOnE_family_contDiffOn hg hJreg a
  have hA (i j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞ (A i j) Ω := by
    simpa only [(isOpen_extChartAt_target (I := I) a).interior_eq] using
      hg.chartInvGramOnE_contDiffOn hJreg a i j
  have hφ : ContDiffOn ℝ ∞ φ Ω := scalarOnE_contDiffOn_prod a hu
  have hρpos (q : ℝ × E) (hq : q ∈ Ω) : 0 < ρ q :=
    chartDensity_pos (g q.1) a (extChartAt_symm_mem_trivializationAt_baseSet a hq.2)
  have hdiv (q : ℝ × E) (hq : q ∈ Ω) (j : Fin (Module.finrank ℝ E)) :
      (∑ i, fderiv ℝ (fun z => A i j z * ρ z) q (0, chartModelBasis E i)) +
        beta j q * ρ q = 0 := by
    have heq (i : Fin (Module.finrank ℝ E)) :
        fderiv ℝ (fun z => A i j z * ρ z) q (0, chartModelBasis E i) =
          partialDeriv i (fun y => chartDensityOnE (g q.1) a y *
            chartInvGramOnE (g q.1) a j i y) q.2 := by
      have hf := (((hA i j).mul hρ).contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp)
      have hc := congrArg (fun L : E →L[ℝ] ℝ => L (chartModelBasis E i))
        (fderiv_const_prod hf)
      have hfun : (fun y => A i j (q.1, y) * ρ (q.1, y)) =
          (fun y => chartDensityOnE (g q.1) a y * chartInvGramOnE (g q.1) a j i y) := by
        funext y
        dsimp only [A, ρ]
        rw [chartInvGramOnE_symm (g q.1) a i j y, mul_comm]
      rw [hfun] at hc
      exact hc.symm
    simp_rw [heq]
    have h := chartContractedChristoffel_holds_of_boundaryless (g q.1) a hq.2 j
    change beta j q = -(1 / ρ q) *
      ∑ i, partialDeriv i (fun y => chartDensityOnE (g q.1) a y *
        chartInvGramOnE (g q.1) a j i y) q.2 at h
    have hn := (hρpos q hq).ne'
    field_simp [hn] at h
    linarith only [h]
  have hgm (a : M) (i j : Fin (Module.finrank ℝ E)) :
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => chartGramMatrix (I := I) (g q.1) a q.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) a).baseSet) := by
    apply chartGramMatrix_joint_contMDiffOn g J
    intro q hq
    exact (hg.metricCLMSmoothAt (D.regular_isOpen.mem_nhds (hJreg hq.1))).contMDiffWithinAt
  have ht : fderiv ℝ ρ p (1, 0) =
      ((1 / 2) * traceTimeDerivMetric (I := I) g p.1 ((extChartAt I a).symm p.2)) * ρ p := by
    have h₁ := hasDerivAt_chartDensity_of_chartGram_contMDiffOn hJ hgm hp.1 a
      (extChartAt_symm_mem_trivializationAt_baseSet a hp.2)
    have h₂ := ((hρ.contDiffAt (hΩ.mem_nhds hp)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt
      p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    exact h₂.unique h₁
  have htime : fderiv ℝ φ p (1, 0) =
      deriv (fun t => u t ((extChartAt I a).symm p.2)) p.1 := by
    exact (((hφ.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv.symm
  have hid := RicciFlow.Analysis.weighted_parabolic_adjoint_eq_divergence hΩ
    (fun i j => ((hA i j).mul hρ).of_le (by simp))
    (fun i => (0, chartModelBasis E i)) (fun j => (0, chartModelBasis E j)) (1, 0)
    hdiv (hφ.of_le (by simp)) hp
    ((hρ.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)) ht
  have hflux : (∑ i, ∑ j, fderiv ℝ
      (fun q => A i j q * ρ q * fderiv ℝ φ q (0, chartModelBasis E i))
      p (0, chartModelBasis E j)) =
        ρ p * laplacian (Geometry.Connection.LeviCivita (g p.1)) (g p.1) (u p.1)
          ((extChartAt I a).symm p.2) := by
    have hφd (q : ℝ × E) (hq : q ∈ Ω) (i : Fin (Module.finrank ℝ E)) :
        fderiv ℝ φ q (0, chartModelBasis E i) =
          partialDeriv i (scalarOnE (I := I) a (u q.1)) q.2 := by
      exact (congrArg (fun L : E →L[ℝ] ℝ => L (chartModelBasis E i))
        (fderiv_const_prod ((hφ.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp)))).symm
    have hsum (j : Fin (Module.finrank ℝ E)) :
        (fun q => ∑ i, A i j q * ρ q * fderiv ℝ φ q (0, chartModelBasis E i)) =ᶠ[𝓝 p]
          (fun q => chartVossWeylIntegrand (g q.1) a (u q.1) j q.2) := by
      filter_upwards [hΩ.mem_nhds hp] with q hq
      simp only [chartVossWeylIntegrand, gradChartCoeffOnE, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [hφd q hq i]
      dsimp only [A, ρ]
      rw [chartInvGramOnE_symm (g q.1) a i j q.2]
      ring
    have hdiff (i j : Fin (Module.finrank ℝ E)) : DifferentiableAt ℝ
        (fun q => A i j q * ρ q * fderiv ℝ φ q (0, chartModelBasis E i)) p := by
      apply (((hA i j).mul hρ).contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp) |>.mul
      exact (((hφ.contDiffAt (hΩ.mem_nhds hp)).fderiv_right (m := 1) (by simp)).clm_apply
        contDiffAt_const).differentiableAt one_ne_zero
    rw [Finset.sum_comm]
    have hj (j : Fin (Module.finrank ℝ E)) :
        (∑ i, fderiv ℝ (fun q => A i j q * ρ q * fderiv ℝ φ q (0, chartModelBasis E i))
          p (0, chartModelBasis E j)) =
            partialDeriv j (chartVossWeylIntegrand (g p.1) a (u p.1) j) p.2 := by
      have hs := congrArg (fun L : (ℝ × E) →L[ℝ] ℝ => L (0, chartModelBasis E j))
        (hsum j).fderiv_eq
      rw [fderiv_fun_sum (fun i _ => hdiff i j)] at hs
      simp only [sum_apply] at hs
      rw [hs]
      have hF := chartVossWeylIntegrand_contDiffOn_of_metricFamilySmoothOn hg hJreg
        hJ.uniqueDiffOn hu a j
      have hFi : DifferentiableAt ℝ
          (fun q : ℝ × E => chartVossWeylIntegrand (g q.1) a (u q.1) j q.2) p := by
        apply (hF.contDiffAt ((hJ.prod isOpen_interior).mem_nhds ?_)).differentiableAt (by simp)
        simpa only [(isOpen_extChartAt_target (I := I) a).interior_eq] using hp
      exact (congrArg (fun L : E →L[ℝ] ℝ => L (chartModelBasis E j))
        (fderiv_const_prod hFi)).symm
    simp_rw [hj]
    have hu_t : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u p.1) := by
      intro x
      exact (hu.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds ⟨hp.1, mem_univ x⟩)).curry_right
    rw [laplacian_levi_eq (g p.1) hu_t,
      voss_weyl_laplacian_formula_pointwise (g p.1) a hu_t
        (by simpa only [← extChartAt_source (I := I) a] using (extChartAt I a).map_target hp.2)]
    dsimp only [chartVossWeylLaplacian, ρ]
    rw [(extChartAt I a).right_inv hp.2]
    exact (mul_div_cancel₀ _ (hρpos p hp).ne').symm
  rw [hid, hflux, htime]
  unfold heatAdjoint
  dsimp only [φ]
  ring

end RicciFlow.Analysis.Parabolic
