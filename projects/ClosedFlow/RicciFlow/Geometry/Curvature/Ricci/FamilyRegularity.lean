/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Hessian.FamilyRegularity
import DifferentialGeometry.Geometry.Connection.ChartBridge.Curvature.BasisIdentityOffCenter

/-!
# Actual Ricci-gradient pairing through time endpoints

Christoffel coefficients and their actual spatial derivatives produce curvature.
No Ricci-output regularity is an assumption.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter Manifold
open scoped ContDiff Topology Manifold BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle
namespace RicciFlow.Geometry.Metric.Family
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


/-- The actual Ricci chart coefficients remain smooth through time endpoints. -/
theorem chartRicci_joint_within
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (α : M) (i k : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => chartRicciTensor (g p.1) α i k p.2)
      (J ×ˢ interior (extChartAt I α).target) := by
  classical
  have hc := chartChristoffelOnE_contDiffOn_of_contMDiffOn g hg hJ α
  have hd (m i j k : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞
      (fun p : ℝ × E => partialDeriv m (chartChristoffel (g p.1) α i j k) p.2)
      (J ×ˢ interior (extChartAt I α).target) :=
    (DifferentialGeometry.Analysis.spatialFDeriv_contDiffOn
      (G := fun r y => chartChristoffel (g r) α i j k y) hJ isOpen_interior
      (hc i j k)).clm_apply (contDiffOn_const (c := chartModelBasis E m))
  simp_rw [chartRicciTensor_def, chartRiemannTensor_def]
  refine ContDiffOn.sum fun j _ => ((hd j i k j).sub (hd k i j j)).add ?_
  exact ContDiffOn.sum fun m _ => ((hc j m j).mul (hc i k m)).sub
    ((hc k m j).mul (hc i j m))
/-- The actual Ricci quadratic form on a time-varying gradient is smooth
through the original closed time endpoints. -/
theorem contMDiffOn_ricci_gradient_pairing [I.Boundaryless] [T2Space M]
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (J ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => ricciTensor (g p.1) p.2
        (gradientFun (g p.1) (u p.1) p.2) (gradientFun (g p.1) (u p.1) p.2))
      (J ×ˢ univ) := by
  classical
  have hus (z : ℝ) (hz : z ∈ J) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u z) := by
    apply contMDiffOn_univ.mp
    exact hu.curry_right.mono (fun y _ => ⟨hz, mem_univ y⟩)
  apply contMDiffOn_of_locally_contMDiffOn
  intro p hp
  let α := p.2
  let S := J ×ˢ (chartAt H α).source
  refine ⟨univ ×ˢ (chartAt H α).source, isOpen_univ.prod (chartAt H α).open_source,
    ⟨mem_univ _, mem_chart_source H α⟩, ?_⟩
  let C (i : Fin (Module.finrank ℝ E)) (q : ℝ × E) :=
    ∑ k, chartInvGramOnE (g q.1) α i k q.2 *
      partialDeriv k (scalarOnE (I := I) α (u q.1)) q.2
  have hC (i : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞ (C i)
      (J ×ˢ interior (extChartAt I α).target) :=
    ContDiffOn.sum fun k _ =>
      (chartInvGramOnE_contDiffOn_of_contMDiffOn g hg α i k).mul
        (scalarPartial_joint_within hJ hu α k)
  have hc : ContDiffOn ℝ ∞
      (fun q : ℝ × E => ∑ i, ∑ j, C i q * C j q * chartRicciTensor (g q.1) α j i q.2)
      (J ×ˢ interior (extChartAt I α).target) :=
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      ((hC i).mul (hC j)).mul (chartRicci_joint_within g hJ hg α j i)
  have hmap : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × E) ∞
      (fun q : ℝ × M => (q.1, extChartAt I α q.2)) S :=
    contMDiffOn_fst.prodMk_space (contMDiffOn_extChartAt.comp contMDiffOn_snd
      (fun q hq => hq.2))
  have hmaps : MapsTo (fun q : ℝ × M => (q.1, extChartAt I α q.2)) S
      (J ×ˢ interior (extChartAt I α).target) := by
    intro q hq
    refine ⟨hq.1, ?_⟩
    rw [(isOpen_extChartAt_target (I := I) α).interior_eq]
    apply (extChartAt I α).map_source
    simpa only [extChartAt_source] using hq.2
  have hh := hc.contMDiffOn.comp hmap hmaps
  refine (hh.congr ?_).mono (fun q hq => ⟨hq.1.1, hq.2.2⟩)
  intro q hq
  have hgrad : gradientFun (g q.1) (u q.1) q.2 = gradChartLocal (g q.1) α (u q.1) q.2 :=
    (gradChartLocal_eq_gradFun _ α ((hus q.1 hq.1).mdifferentiableAt (by simp))
      hq.2 (hmaps hq).2).symm
  rw [hgrad]
  unfold gradChartLocal
  simp only [map_sum, map_smul, sum_apply,
    smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hgC (k : Fin (Module.finrank ℝ E)) :
      gradChartCoeff (g q.1) α (u q.1) k q.2 = C k (q.1, extChartAt I α q.2) := by
    simp only [C, gradChartCoeff_def, chartInvGramOnE_def]
    rw [(extChartAt I α).left_inv (by simpa only [extChartAt_source] using hq.2)]
  rw [hgC i, hgC j, ricciTensor_chartBasisVec_alpha_eq _ α j i
    (by rw [chartLeviCivitaGoodSet_eq_extChartAt_source];
        simpa only [extChartAt_source] using hq.2)]
  ring

end RicciFlow.Geometry.Metric.Family
