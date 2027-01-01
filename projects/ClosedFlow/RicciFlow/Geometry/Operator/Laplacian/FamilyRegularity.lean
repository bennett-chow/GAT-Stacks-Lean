/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Family.Regularity.JointDifferentialOperator
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity

/-!
# Joint smoothness of the actual varying-metric Laplacian

The metric varies through an actual smooth time map on the parameter space.
Actual inverse Gram and Christoffel producers combine with the scalar input's
true first and second spatial derivatives. The local theorem retains the
original open input domain. No Laplacian-output regularity is assumed.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `contMDiffOn_laplacian_metricFamily_of_isOpen` from
`contMDiffOn_laplacian_leviCivita_prod_of_isOpen` in `Geometry/Operator/LaplacianRegularity.lean`.
Changes: a family of metrics in place of a fixed metric.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Manifold
open scoped ContDiff Topology Manifold BigOperators
open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [FiniteDimensional ℝ E] in
private theorem spatialFDeriv_joint_smooth
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Set P} {V : Set E} (hA : IsOpen A) (hV : IsOpen V)
    {f : P → E → F}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (A ×ˢ V)) :
    ContDiffOn ℝ ∞ (fun p : P × E => fderiv ℝ (f p.1) p.2) (A ×ˢ V) := by
  intro p hp
  have hunc : ContDiffAt ℝ ∞
      (Function.uncurry (fun (q : P × E) (y : E) => f q.1 y)) (p, p.2) :=
    (hf.contDiffAt ((hA.prod hV).mem_nhds hp)).comp (p, p.2)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact (hunc.fderiv contDiffAt_snd (by simp)).contDiffWithinAt

private theorem chartPartial_joint_smooth
    {u : P → M → ℝ} {A : Set P} (hA : IsOpen A)
    (hu : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (A ×ˢ univ)) (α : M) (i : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun p : P × E => partialDeriv i (scalarOnE (I := I) α (u p.1)) p.2)
      (A ×ˢ interior (extChartAt I α).target) := by
  have hscalar := (scalarOnE_contDiffOn_prod α hu).mono
    (Set.prod_mono Subset.rfl interior_subset)
  have hdf := spatialFDeriv_joint_smooth
    (f := fun t y => scalarOnE (I := I) α (u t) y)
    hA isOpen_interior hscalar
  exact (hdf.clm_apply (contDiffOn_const (c := chartModelBasis E i))).congr (fun _ _ => rfl)

private theorem chartSecondPartial_joint_smooth
    {u : P → M → ℝ} {A : Set P} (hA : IsOpen A)
    (hu : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (A ×ˢ univ)) (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun p : P × E => partialDeriv i
        (partialDeriv j (scalarOnE (I := I) α (u p.1))) p.2)
      (A ×ˢ interior (extChartAt I α).target) := by
  have hdf := spatialFDeriv_joint_smooth
    (f := fun t y => partialDeriv j (scalarOnE (I := I) α (u t)) y)
    hA isOpen_interior (chartPartial_joint_smooth hA hu α j)
  exact (hdf.clm_apply (contDiffOn_const (c := chartModelBasis E i))).congr (fun _ _ => rfl)

private theorem chartLaplacian_joint_smooth
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {A : Set P} (hA : IsOpen A) (τ : P → ℝ) (hτ : ContDiffOn ℝ ∞ τ A)
    (hτJ : MapsTo τ A J) {u : P → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (A ×ˢ univ)) (α : M) :
    ContDiffOn ℝ ∞
      (fun p : P × E => ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartInvGramOnE (g (τ p.1)) α i j p.2 *
          (partialDeriv i (partialDeriv j (scalarOnE (I := I) α (u p.1))) p.2 -
            ∑ k : Fin (Module.finrank ℝ E), chartChristoffel (g (τ p.1)) α i j k p.2 *
              partialDeriv k (scalarOnE (I := I) α (u p.1)) p.2))
      (A ×ˢ interior (extChartAt I α).target) := by
  classical
  have hmap : ContDiffOn ℝ ∞ (fun p : P × E => (τ p.1, p.2))
      (A ×ˢ interior (extChartAt I α).target) :=
    (hτ.comp contDiffOn_fst (fun _ hp => hp.1)).prodMk contDiffOn_snd
  have hmaps : MapsTo (fun p : P × E => (τ p.1, p.2))
      (A ×ˢ interior (extChartAt I α).target)
      (J ×ˢ interior (extChartAt I α).target) := fun _ hp => ⟨hτJ hp.1, hp.2⟩
  refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
  refine ((chartInvGramOnE_contDiffOn_of_contMDiffOn g hg α i j).comp hmap hmaps).mul ?_
  refine (chartSecondPartial_joint_smooth hA hu α i j).sub ?_
  exact ContDiffOn.sum fun k _ =>
    ((chartChristoffelOnE_contDiffOn_of_contMDiffOn g hg hJ.uniqueDiffOn α i j k).comp
      hmap hmaps).mul (chartPartial_joint_smooth hA hu α k)

/-- The canonical scalar Laplacian is jointly smooth with arbitrary normed parameters,
actual smooth time selection, and an actual time-varying metric. Only x is differentiated. -/
theorem contMDiffOn_laplacian_metricFamily [I.Boundaryless] [T2Space M]
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {A : Set P} (hA : IsOpen A) (τ : P → ℝ) (hτ : ContDiffOn ℝ ∞ τ A)
    (hτJ : MapsTo τ A J) {u : P → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (A ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : P × M => laplacian (LeviCivita (g (τ p.1))) (g (τ p.1)) (u p.1) p.2)
      (A ×ˢ univ) := by
  have hus (z : P) (hz : z ∈ A) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u z) := by
    intro x
    exact (hu.contMDiffAt ((hA.prod isOpen_univ).mem_nhds ⟨hz, mem_univ x⟩)).curry_right
  apply contMDiffOn_of_locally_contMDiffOn
  intro p hp
  let α := p.2
  let S := A ×ˢ (chartAt H α).source
  refine ⟨univ ×ˢ (chartAt H α).source, isOpen_univ.prod (chartAt H α).open_source,
    ⟨mem_univ _, mem_chart_source H α⟩, ?_⟩
  have hmap : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, P × E) ∞
      (fun q : P × M => (q.1, extChartAt I α q.2)) S :=
    contMDiffOn_fst.prodMk_space (contMDiffOn_extChartAt.comp contMDiffOn_snd
      (fun q hq => hq.2))
  have hmaps : MapsTo (fun q : P × M => (q.1, extChartAt I α q.2)) S
      (A ×ˢ interior (extChartAt I α).target) := by
    intro q hq
    refine ⟨hq.1, ?_⟩
    rw [(isOpen_extChartAt_target (I := I) α).interior_eq]
    apply (extChartAt I α).map_source
    simpa only [extChartAt_source] using hq.2
  have hc := (chartLaplacian_joint_smooth g hJ hg hA τ hτ hτJ hu α).contMDiffOn.comp
    hmap hmaps
  refine (hc.congr ?_).mono ?_
  · intro q hq
    simp only [Function.comp_apply]
    rw [laplacian_eq_chart_hessian_trace (g (τ q.1)) α (hus q.1 hq.1) hq.2]
    simp only [chartHessianTensor_def, chartIteratedPartialDeriv_def, chartInvGramOnE_def]
    rw [(extChartAt I α).left_inv (by simpa only [extChartAt_source] using hq.2)]
  · intro q hq
    exact ⟨hq.1.1, hq.2.2⟩

/-- The same actual varying-metric Laplacian is smooth on its original open domain;
only local smoothness of the input is required. -/
theorem contMDiffOn_laplacian_metricFamily_of_isOpen [I.Boundaryless] [T2Space M]
    [FiniteDimensional ℝ P]
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {A : Set P} (hA : IsOpen A) (τ : P → ℝ) (hτ : ContDiffOn ℝ ∞ τ A)
    (hτJ : MapsTo τ A J) {D : Set (P × M)} (hD : IsOpen D) (hDA : D ⊆ A ×ˢ univ)
    {u : P → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) D) :
    ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : P × M => laplacian (LeviCivita (g (τ p.1))) (g (τ p.1)) (u p.1) p.2)
      D := by
  intro z hz
  obtain ⟨F, hF, hFu⟩ := exists_smooth_germ hD hz hu
  have hLF := contMDiffOn_laplacian_metricFamily g hJ hg hA τ hτ hτJ
    (u := fun p x => F (p, x)) hF.contMDiffOn
  have hEq : ∀ᶠ r in 𝓝 z,
      laplacian (LeviCivita (g (τ r.1))) (g (τ r.1)) (u r.1) r.2 =
        laplacian (LeviCivita (g (τ r.1))) (g (τ r.1)) (fun x => F (r.1, x)) r.2 := by
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hFu
    obtain ⟨Uo, hUsub, hUo, hzU⟩ := mem_nhds_iff.mp hU
    obtain ⟨Vo, hVsub, hVo, hzV⟩ := mem_nhds_iff.mp hV
    have hUV_nhds : Uo ×ˢ Vo ∈ 𝓝 z := (hUo.prod hVo).mem_nhds ⟨hzU, hzV⟩
    filter_upwards [hUV_nhds, hD.mem_nhds hz] with r hr hrD
    have hxeq : (fun x => u r.1 x) =ᶠ[𝓝 r.2] (fun x => F (r.1, x)) := by
      filter_upwards [hVo.mem_nhds hr.2] with x hx
      exact (show F (r.1, x) = u r.1 x from
        hUV (show (r.1, x) ∈ U ×ˢ V from ⟨hUsub hr.1, hVsub hx⟩)).symm
    exact laplacian_congr_of_eventuallyEq (LeviCivita (g (τ r.1))) (g (τ r.1))
      ((hu.curry_right).contMDiffAt
        ((continuousAt_const.prodMk continuousAt_id).eventually (hD.mem_nhds hrD)))
      (hF.contMDiffAt.comp r.2 (contMDiffAt_const.prodMk contMDiffAt_id)) hxeq
  exact ((hLF.contMDiffAt ((hA.prod isOpen_univ).mem_nhds (hDA hz))).congr_of_eventuallyEq
    hEq).contMDiffWithinAt

section ManifoldParameter

variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [FiniteDimensional ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace HP Q] [IsManifold IP ∞ Q]

/-- The local varying-metric Laplacian retains arbitrary manifold parameters, including
an actual earlier pole; only the final M variable is differentiated. -/
theorem contMDiffOn_laplacian_metricFamily_manifoldParameters [I.Boundaryless] [T2Space M]
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {A : Set Q} (hA : IsOpen A) (τ : Q → ℝ) (hτ : ContMDiffOn IP 𝓘(ℝ, ℝ) ∞ τ A)
    (hτJ : MapsTo τ A J) {D : Set (Q × M)} (hD : IsOpen D) (hDA : D ⊆ A ×ˢ univ)
    {u : Q → M → ℝ}
    (hu : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) D) :
    ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : Q × M => laplacian (LeviCivita (g (τ p.1))) (g (τ p.1)) (u p.1) p.2)
      D := by
  intro z hz
  let c := extChartAt IP z.1
  let B : Set EP := c.target ∩ c.symm ⁻¹' A
  have hB : IsOpen B :=
    (contMDiffOn_extChartAt_symm (n := ∞) z.1).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target z.1) hA
  let R : EP × M → Q × M := fun p => (c.symm p.1, p.2)
  have hR : ContMDiffOn (𝓘(ℝ, EP).prod I) (IP.prod I) ∞ R (B ×ˢ univ) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) z.1).comp contMDiffOn_fst
      (fun p hp => hp.1.1)).prodMk contMDiffOn_snd
  let D' : Set (EP × M) := (B ×ˢ univ) ∩ R ⁻¹' D
  have hD' : IsOpen D' :=
    hR.continuousOn.isOpen_inter_preimage (hB.prod isOpen_univ) hD
  have hτ' : ContDiffOn ℝ ∞ (fun p : EP => τ (c.symm p)) B :=
    (hτ.comp ((contMDiffOn_extChartAt_symm (n := ∞) z.1).mono inter_subset_left)
      (fun _ hp => hp.2)).contDiffOn
  have hu' : ContMDiffOn (𝓘(ℝ, EP).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (fun p : EP => u (c.symm p))) D' :=
    hu.comp (hR.mono inter_subset_left) (fun _ hp => hp.2)
  have hL := contMDiffOn_laplacian_metricFamily_of_isOpen g hJ hg hB
    (fun p : EP => τ (c.symm p)) hτ' (fun _ hp => hτJ hp.2)
    hD' inter_subset_left hu'
  have hz' : (c z.1, z.2) ∈ D' := by
    have hleft : c.symm (c z.1) = z.1 := c.left_inv (mem_extChartAt_source z.1)
    refine ⟨⟨⟨c.map_source (mem_extChartAt_source z.1), ?_⟩, mem_univ _⟩, ?_⟩
    · change c.symm (c z.1) ∈ A
      rw [hleft]
      exact (hDA hz).1
    · change (c.symm (c z.1), z.2) ∈ D
      rwa [hleft]
  have hc : ContMDiffAt (IP.prod I) (𝓘(ℝ, EP).prod I) ∞
      (fun p : Q × M => (c p.1, p.2)) z :=
    (contMDiffAt_extChartAt.comp z contMDiffAt_fst).prodMk contMDiffAt_snd
  have hcomp := (hL.contMDiffAt (hD'.mem_nhds hz')).comp z hc
  apply (hcomp.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [continuousAt_fst.eventually (extChartAt_source_mem_nhds (I := IP) z.1)]
    with p hp
  simp only [Function.comp_apply, c.left_inv hp]

end ManifoldParameter

/-- The actual original pole y is a manifold parameter and the canonical Laplacian
acts only in x, on the original open time-pole-space domain. -/
theorem contMDiffOn_laplacian_timePole [I.Boundaryless] [T2Space M]
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {D : Set ((ℝ × M) × M)} (hD : IsOpen D) (hDJ : ∀ p ∈ D, p.1.1 ∈ J)
    {u : (ℝ × M) → M → ℝ}
    (hu : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) D) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : (ℝ × M) × M => laplacian (LeviCivita (g p.1.1)) (g p.1.1) (u p.1) p.2)
      D := by
  exact contMDiffOn_laplacian_metricFamily_manifoldParameters g hJ hg
    (hJ.prod isOpen_univ) (Prod.fst : ℝ × M → ℝ) contMDiff_fst.contMDiffOn
    (fun _ hp => hp.1) hD (fun p hp => ⟨⟨hDJ p hp, mem_univ _⟩, mem_univ _⟩) hu

end DifferentialGeometry.Geometry.Operator
