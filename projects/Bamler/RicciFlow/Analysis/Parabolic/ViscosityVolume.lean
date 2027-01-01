/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.LaplacianChart
import RicciFlow.Analysis.Parabolic.RiemannianWeakOperator
import DifferentialGeometry.Analysis.Viscosity.Parabolic
import DifferentialGeometry.Bundle.SmoothScalarGerm

/-!
# Intrinsic upper tests and the evolving-volume weak heat inequality

A chartwise locally Lipschitz scalar satisfying the heat inequality against every
smooth intrinsic upper test satisfies the weak inequality for the actual evolving
Riemannian volume. The result includes almost-everywhere slice integrability and
integrability of the spatial integral in time.

The metric family is smooth on the open time domain. No Ricci-flow equation,
completeness, connectedness, positive dimension or sign condition on the scalar
is used. The reaction coefficient is a real constant of either sign.

Coordinate upper tests are converted to global intrinsic smooth tests by a
smooth germ extension on an explicit open chart neighborhood. The actual
nondivergence Laplacian formula then supplies the positive inverse metric and
contracted Christoffel drift to the pinned viscosity-to-distribution theorem.
The checked coordinate-to-volume conversion completes the argument.
-/

set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Viscosity
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise
namespace RicciFlow.Analysis.Parabolic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem chart_upper_test_inequality
    (g : ℝ → SmoothRiemannianMetric I M) (h : ℝ → M → ℝ) (c : ℝ)
    (a : M) (p : ℝ × E) (hp : p.2 ∈ (extChartAt I a).target)
    (hupper : ∀ u : ℝ × M → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ u →
      IsLocalMax (fun q : ℝ × M => h q.1 q.2 - u q) (p.1, (extChartAt I a).symm p.2) →
      deriv (fun t => u (t, (extChartAt I a).symm p.2)) p.1 -
        laplacian (LeviCivita (g p.1)) (g p.1) (fun x => u (p.1, x))
          ((extChartAt I a).symm p.2) ≤ c * h p.1 ((extChartAt I a).symm p.2))
    {ψ : ℝ × E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hm : IsLocalMax (fun q : ℝ × E => h q.1 ((extChartAt I a).symm q.2) - ψ q) p) :
    fderiv ℝ ψ p (1, 0) -
      (∑ i, ∑ j, chartInvGramOnE (g p.1) a i j p.2 *
        fderiv ℝ (fderiv ℝ ψ) p (0, chartModelBasis E i) (0, chartModelBasis E j)) +
      (∑ k, (∑ i, ∑ j, chartInvGramOnE (g p.1) a i j p.2 *
        chartChristoffel (g p.1) a i j k p.2) * fderiv ℝ ψ p (0, chartModelBasis E k)) ≤
      c * h p.1 ((extChartAt I a).symm p.2) := by
  classical
  let q : ℝ × M := (p.1, (extChartAt I a).symm p.2)
  let U : Set (ℝ × M) := univ ×ˢ (chartAt H a).source
  have hU : IsOpen U := isOpen_univ.prod (chartAt H a).open_source
  have hq : q ∈ U := ⟨mem_univ _, by
    simpa only [extChartAt_source] using (extChartAt I a).map_target hp⟩
  let C : ℝ × M → ℝ × E := fun z => (z.1, extChartAt I a z.2)
  have hC : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ C U :=
    contMDiffOn_fst.prodMk ((contMDiffOn_extChartAt (I := I) (x := a)).comp
      contMDiffOn_snd (fun z hz => hz.2))
  have hψ' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ ψ := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hψ.contMDiff
  obtain ⟨F, hF, hFC⟩ := exists_smooth_germ hU hq (hψ'.comp_contMDiffOn hC)
  have hCq : C q = p := by simp only [C, q, (extChartAt I a).right_inv hp, Prod.eta]
  have hmC : IsLocalMax ((fun z : ℝ × E => h z.1 ((extChartAt I a).symm z.2) - ψ z) ∘ C) q := by
    apply IsLocalMax.comp_continuous
    · simpa only [hCq] using hm
    · exact hC.continuousOn.continuousAt (hU.mem_nhds hq)
  have hmF : IsLocalMax (fun z : ℝ × M => h z.1 z.2 - F z) q := by
    apply hmC.congr
    filter_upwards [hFC, hU.mem_nhds hq] with z hz hzU
    have hzsrc : z.2 ∈ (extChartAt I a).source := by
      simpa only [extChartAt_source] using hzU.2
    change h z.1 ((extChartAt I a).symm (extChartAt I a z.2)) - ψ (C z) = h z.1 z.2 - F z
    rw [(extChartAt I a).left_inv hzsrc, hz]
    rfl
  have hinv : ContinuousAt (fun z : ℝ × E => (z.1, (extChartAt I a).symm z.2)) p :=
    continuousAt_fst.prodMk ((continuousAt_extChartAt_symm'' hp).comp continuousAt_snd)
  have he : (fun z : ℝ × E => F (z.1, (extChartAt I a).symm z.2)) =ᶠ[𝓝 p] ψ := by
    filter_upwards [hFC.comp_tendsto hinv.tendsto,
      (isOpen_univ.prod (isOpen_extChartAt_target a)).mem_nhds (show p ∈ univ ×ˢ
        (extChartAt I a).target from ⟨mem_univ _, hp⟩)] with z hz hzU
    change F (z.1, (extChartAt I a).symm z.2) =
      ψ (z.1, extChartAt I a ((extChartAt I a).symm z.2)) at hz
    rw [hz]
    rw [(extChartAt I a).right_inv hzU.2]
  have hs : scalarOnE (I := I) a (fun x => F (p.1, x)) =ᶠ[𝓝 p.2]
      (fun y => ψ (p.1, y)) :=
    he.comp_tendsto (continuousAt_const.prodMk continuousAt_id).tendsto
  have hd (k : Fin (Module.finrank ℝ E)) :
      fderiv ℝ (scalarOnE (I := I) a (fun x => F (p.1, x))) p.2 (chartModelBasis E k) =
        fderiv ℝ ψ p (0, chartModelBasis E k) := by
    rw [hs.fderiv_eq, fderiv_const_prod (hψ.differentiable (by simp) p)]
    rfl
  have hdd (i j : Fin (Module.finrank ℝ E)) :
      fderiv ℝ (fderiv ℝ (scalarOnE (I := I) a (fun x => F (p.1, x))))
        p.2 (chartModelBasis E i) (chartModelBasis E j) =
      fderiv ℝ (fderiv ℝ ψ) p (0, chartModelBasis E i) (0, chartModelBasis E j) := by
    rw [hs.fderiv.fderiv_eq]
    exact fderiv_fderiv_const_prod_apply (hψ.of_le (by simp)).contDiffAt _ _
  have ht : deriv (fun t => F (t, (extChartAt I a).symm p.2)) p.1 =
      fderiv ℝ ψ p (1, 0) := by
    have heT : (fun t => F (t, (extChartAt I a).symm p.2)) =ᶠ[𝓝 p.1]
        (fun t => ψ (t, p.2)) :=
      he.comp_tendsto (continuousAt_id.prodMk continuousAt_const).tendsto
    rw [heT.deriv_eq]
    exact ((hψ.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
  have hFs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => F (p.1, x)) :=
    hF.comp (contMDiff_const.prodMk contMDiff_id)
  have hl := RicciFlow.Geometry.Operator.laplacian_eq_chart_nondivergence (g p.1) a hFs hp
  simp_rw [hd, hdd] at hl
  have hi := hupper F hF hmF
  rw [ht, hl] at hi
  linarith only [hi]

/-- Intrinsic smooth upper-test inequalities give the actual evolving-volume
weak heat inequality for a chartwise locally Lipschitz scalar. -/
theorem weak_heat_inequality_of_upper_tests [SigmaCompactSpace M]
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn D g) {J : Set ℝ} (hJ : IsOpen J)
    (hJreg : J ⊆ D.regular) {h : ℝ → M → ℝ} (c : ℝ)
    (hL : ∀ a : M, LocallyLipschitzOn (J ×ˢ (extChartAt I a).target)
      (fun p : ℝ × E => h p.1 ((extChartAt I a).symm p.2)))
    (hupper : ∀ p ∈ J ×ˢ (univ : Set M), ∀ u : ℝ × M → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ u →
      IsLocalMax (fun q : ℝ × M => h q.1 q.2 - u q) p →
      deriv (fun t => u (t, p.2)) p.1 -
        laplacian (LeviCivita (g p.1)) (g p.1) (fun x => u (p.1, x)) p.2 ≤ c * h p.1 p.2)
    {ζ : ℝ → M → ℝ}
    (hζ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry ζ))
    (hζc : HasCompactSupport (Function.uncurry ζ))
    (hζs : tsupport (Function.uncurry ζ) ⊆ J ×ˢ univ)
    (hζ0 : ∀ t x, 0 ≤ ζ t x) :
    (∀ᵐ t ∂volume, Integrable (fun x => h t x * (heatAdjoint g ζ t x - c * ζ t x))
      (riemannianVolumeMeasure (I := I) (M := M) (g t))) ∧
    Integrable (fun t => ∫ x, h t x * (heatAdjoint g ζ t x - c * ζ t x)
      ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) volume ∧
    (∫ t, ∫ x, h t x * (heatAdjoint g ζ t x - c * ζ t x)
      ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) ≤ 0 := by
  classical
  apply distribution_le_with_riemannian_volume hg hJ hJreg c ?_ ?_ hζ hζc hζs hζ0
  · intro a
    exact (hL a).continuousOn.locallyIntegrableOn
      (hJ.prod (isOpen_extChartAt_target a)).measurableSet
  · intro a φ hφ hφc hφs hφ0
    let Ω := J ×ˢ (extChartAt I a).target
    have hΩ : IsOpen Ω := hJ.prod (isOpen_extChartAt_target a)
    let e := chartModelBasis E
    let A : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
      fun p => Matrix.of fun i j => chartInvGramOnE (g p.1) a i j p.2
    let beta := fun k : Fin (Module.finrank ℝ E) => fun p : ℝ × E =>
      ∑ i, ∑ j, A p i j * chartChristoffel (g p.1) a i j k p.2
    have hAentry (i j : Fin (Module.finrank ℝ E)) :
        ContDiffOn ℝ ∞ (fun p => A p i j) Ω := by
      simpa only [A, Ω, Matrix.of_apply, (isOpen_extChartAt_target (I := I) a).interior_eq] using
        hg.chartInvGramOnE_contDiffOn hJreg a i j
    have hA : ContDiffOn ℝ 2 A Ω := contDiffOn_pi.mpr fun i =>
      contDiffOn_pi.mpr fun j => (hAentry i j).of_le (by simp)
    have hpos (p : ℝ × E) (hp : p ∈ Ω) : (A p).PosDef :=
      chartInvGramOnE_posDef (g p.1) a hp.2
    have hbeta (k : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞ (beta k) Ω := by
      apply ContDiffOn.sum
      intro i _
      apply ContDiffOn.sum
      intro j _
      apply (hAentry i j).mul
      simpa only [(isOpen_extChartAt_target (I := I) a).interior_eq] using
        hg.chartChristoffelOnE_contDiffOn hJreg hJ.uniqueDiffOn a i j k
    let b : ℝ × E → E := fun p => e.equivFunL.symm (fun k => beta k p)
    have hb : ContDiffOn ℝ 1 b Ω :=
      (e.equivFunL.symm.contDiff.comp_contDiffOn
        (contDiffOn_pi.mpr fun k => hbeta k)).of_le (by simp)
    have hbcoef (p : ℝ × E) (k : Fin (Module.finrank ℝ E)) :
        e.repr (b p) k = beta k p := by
      change e.equivFun (e.equivFun.symm (fun k => beta k p)) k = beta k p
      rw [e.equivFun.apply_symm_apply]
    have hc : LocallyLipschitzOn Ω (fun _ : ℝ × E => -c) :=
      (LipschitzWith.const (-c)).locallyLipschitz.locallyLipschitzOn
    have hr : LocallyLipschitzOn Ω (fun _ : ℝ × E => (0 : ℝ)) :=
      (LipschitzWith.const 0).locallyLipschitz.locallyLipschitzOn
    have hsub (p : ℝ × E) (hp : p ∈ Ω) (ψ : ℝ × E → ℝ)
        (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
        (hm : IsLocalMax (fun q => h q.1 ((extChartAt I a).symm q.2) - ψ q) p) :
        -(∑ i, ∑ j, A p i j * fderiv ℝ (fderiv ℝ ψ) p (0, e i) (0, e j)) +
          fderiv ℝ ψ p (1, b p) + (-c) * h p.1 ((extChartAt I a).symm p.2) ≤ 0 := by
      have hu := chart_upper_test_inequality g h c a p hp.2
        (fun u hu hm => hupper (p.1, (extChartAt I a).symm p.2)
          ⟨hp.1, mem_univ _⟩ u hu hm) hψ hm
      have hbsum : b p = ∑ k, beta k p • e k := e.equivFun_symm_apply _
      have hv : ((1 : ℝ), b p) = (1, (0 : E)) + ∑ k, beta k p • ((0 : ℝ), e k) := by
        rw [hbsum]
        apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum]
      have hd : fderiv ℝ ψ p (1, b p) = fderiv ℝ ψ p (1, 0) +
          ∑ k, beta k p * fderiv ℝ ψ p (0, e k) := by
        rw [hv]
        simp only [map_add, map_sum, map_smul, smul_eq_mul]
      rw [hd]
      change fderiv ℝ ψ p (1, 0) -
        (∑ i, ∑ j, A p i j * fderiv ℝ (fderiv ℝ ψ) p (0, e i) (0, e j)) +
        (∑ k, beta k p * fderiv ℝ ψ p (0, e k)) ≤
          c * h p.1 ((extChartAt I a).symm p.2) at hu
      linarith only [hu]
    have hineq := parabolic_distribution_le_of_upper_tests_of_locallyLipschitzOn
        (μ := volume.prod (modelHaar (E := E))) e hΩ (hL a) hA hpos hb hc hr hsub
          hφ hφc hφs hφ0
    simp_rw [hbcoef] at hineq
    simp only [sub_zero, neg_mul, integral_neg] at hineq
    simp only [A, beta, e, Matrix.of_apply] at hineq
    linarith only [hineq]

end RicciFlow.Analysis.Parabolic
