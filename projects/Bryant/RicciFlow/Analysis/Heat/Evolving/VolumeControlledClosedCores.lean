/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ExhaustingClosedKernels
import RicciFlow.Geometry.Metric.Family.VolumeRateCutoff
import RicciFlow.Geometry.Metric.CoreVolumeRate
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Exhausting closed heat kernels under a uniform bound on volume variation

A cap need agree with the evolving metric only on the sheet around the compact
core. We freeze its volume density away from that sheet. This transfers the
given scalar volume-rate bound to the whole cap. -/

noncomputable section
open Set Bundle Manifold DifferentialGeometry Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open RicciFlow.Geometry.Metric RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Heat.Evolving
universe u
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

section Sheet
variable {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  [J.Boundaryless] [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem sheet_pullback_metric (g : SmoothRiemannianMetric I M)
    {j : N → M × ℝ} (hj : IsImmersion J (I.prod 𝓘(ℝ, ℝ)) ∞ j)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞) (c : ℝ) (hΦ : ∀ x : U, j (Φ x).val = (x.val,c)) :
    Diffeomorph.pullbackMetricCross
      ((immersionInducedMetric (g.prod (euclideanMetric (E := ℝ))) hj).restrictOpen V) Φ =
      g.restrictOpen U := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [Diffeomorph.pullbackMetricCross_inner,SmoothRiemannianMetric.restrictOpen_inner,
    SmoothRiemannianMetric.restrictOpen_inner]
  have he : ContMDiff I J ∞ (fun x : U => (Φ x).val) :=
    contMDiff_subtype_val.comp Φ.contMDiff
  have h := immersionInducedMetric_prod_inner_of_comp_eq_const g
    (euclideanMetric (E := ℝ)) hj he (Subtype.val : U → M) c hΦ x v w
  have hd := mfderiv_comp x
    ((contMDiff_subtype_val (I := J) (U := V) (n := ∞)).mdifferentiableAt (by simp))
    (Φ.contMDiff.mdifferentiableAt (by simp))
  rw [mfderiv_subtype_val] at hd
  change mfderiv I J (fun x : U => (Φ x).val) x = mfderiv I J Φ x at hd
  rw [hd,mfderiv_subtype_val] at h
  exact h

omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem locallySmoothOn_sheet (g : ℝ → SmoothRiemannianMetric I M)
    (hg : LocallySmoothOn g univ) {j : N → M × ℝ}
    (hj : IsImmersion J (I.prod 𝓘(ℝ, ℝ)) ∞ j) :
    LocallySmoothOn (fun t => immersionInducedMetric
      ((g t).prod (euclideanMetric (E := ℝ))) hj) univ := by
  intro p _
  have hab : p.1 - 1 < p.1 + 1 := by linarith
  have hl := locallySmoothOn_immersionInducedMetric_prod g hab (hg.mono (subset_univ _)) hj
  have hmem : p.1 ∈ Ioo (p.1 - 1) (p.1 + 1) := ⟨by linarith,by linarith⟩
  obtain ⟨U,hU,l,hl',he⟩ := hl p ⟨Ioo_subset_Icc_self hmem,mem_univ _⟩
  let W := U ∩ (Ioo (p.1 - 1) (p.1 + 1) ×ˢ (univ : Set N))
  refine ⟨W,inter_mem hU ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hmem,mem_univ _⟩),
    l,hl'.mono inter_subset_left,?_⟩
  exact fun z hz _ => he z hz.1 ⟨Ioo_subset_Icc_self hz.2.1,mem_univ _⟩

end Sheet

/-- A single compact connected set has a retained closed kernel core with just
the original upper bound on the absolute logarithmic volume rate. -/
theorem exists_closed_kernel_core_of_volumeRateBound
    (p : M) {L : Set M} (hL : IsCompact L) (hconn : IsPreconnected L) (hp : p ∈ L)
    (hn : 0 < Module.finrank ℝ E) {a b : ℝ} (hab : a < b)
    (g : ℝ → SmoothRiemannianMetric I M) (hg : LocallySmoothOn g univ)
    {C : ℝ} (hC : 0 ≤ C)
    (hvol : ∀ t ∈ Icc a b, ∀ x : M, |volumeRateWithin g a b t x| ≤ C) :
    let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
    let e : (Fin (Module.finrank ℝ E) → ℝ) ≃L[ℝ] F :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Module.finrank ℝ E) => ℝ)).symm
    let J := 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ).transContinuousLinearEquiv e
    Nonempty (ClosedKernelCore.{u} J g a b L C) := by
  classical
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : (Fin (Module.finrank ℝ E) → ℝ) ≃L[ℝ] F :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Module.finrank ℝ E) => ℝ)).symm
  let J := 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ).transContinuousLinearEquiv e
  let : J.Boundaryless := boundaryless_modelChange e
  let : NeZero (Module.finrank ℝ F) := ⟨by simpa [F] using hn.ne'⟩
  let D := RealTimeInterval.closed a b hab.le
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨N,tN,cN,mN,t₂,compactN,connectedN,j,hj,_,_,_,_,U,V,c,hLU,Φ,hΦ,_⟩ :=
    exists_connected_closed_metric_family_in_inner_product_model e hL hconn p hp
      (fun _ => g a) (metricFamilySmoothOn_stationary (g a) D) (C := 0) le_rfl
      (fun _ _ _ _ => ⟨0,hasDerivWithinAt_const _ _ _,by simp⟩)
  let := tN
  let := cN
  let := mN
  let := t₂
  let := compactN
  let := connectedN
  let G := fun t => immersionInducedMetric ((g t).prod (euclideanMetric (E := ℝ))) hj.isImmersion
  have hG : LocallySmoothOn G univ := locallySmoothOn_sheet g hg hj.isImmersion
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨A,hA,hLA,hAU⟩ := exists_compact_between hL U.isOpen hLU
  let S : TopologicalSpace.Opens M := ⟨interior A,isOpen_interior⟩
  have hSU : S ≤ U := interior_subset.trans hAU
  obtain ⟨Y,_,_,d,hd,_⟩ :=
    DifferentialGeometry.Manifold.Diffeomorph.exists_restrict_opens Φ S hSU
  let Z := (fun x : U => (Φ x).val) '' (Subtype.val ⁻¹' A)
  have hZ : IsCompact Z := by
    apply IsCompact.image _ (continuous_subtype_val.comp Φ.continuous)
    apply Topology.IsInducing.subtypeVal.isCompact_preimage' hA
    exact fun x hx => ⟨⟨x,hAU hx⟩,rfl⟩
  have hZV : Z ⊆ V := by rintro _ ⟨x,_,rfl⟩; exact (Φ x).property
  obtain ⟨χ,hzero,hone,h01⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) J
    V.isOpen.isClosed_compl hZ.isClosed (disjoint_left.mpr fun _ hnv hz => hnv (hZV hz))
  let G' := fun t => volumeRateCutoff (G a) (G t) χ
  have hG' : LocallySmoothOn G' (Icc a b) :=
    (locallySmoothOn_volumeRateCutoff (G a) G χ hG).mono (subset_univ _)
  have hGV (t : ℝ) : Diffeomorph.pullbackMetricCross ((G t).restrictOpen V) Φ =
      (g t).restrictOpen U := sheet_pullback_metric _ hj.isImmersion _ _ _ c hΦ
  have hrate (t : ℝ) (ht : t ∈ Icc a b) (x : N) : |volumeRateWithin G' a b t x| ≤ C := by
    rw [show volumeRateWithin G' a b t x = _ from volumeRateWithin_volumeRateCutoff
      (by simpa [F] using hn) (G a) G χ hG hab ht x, abs_mul,abs_of_nonneg (h01 x).1]
    by_cases hx : x ∈ V
    · let y := Φ.symm ⟨x,hx⟩
      have he := volumeRateWithin_core_eq g G hab ht (hG.mono (subset_univ _)) U V Φ
        (fun r _ => hGV r) y
      have hy : (Φ y).val = x := congrArg Subtype.val (Φ.apply_symm_apply ⟨x,hx⟩)
      rw [hy] at he
      exact (mul_le_of_le_one_left (abs_nonneg _) (h01 x).2).trans (he ▸ hvol t ht y)
    · rw [hzero hx,Pi.zero_apply,zero_mul]
      exact hC
  have hSY (t : ℝ) : Diffeomorph.pullbackMetricCross ((G' t).restrictOpen Y) d =
      (g t).restrictOpen S := by
    have hdg (x : S) : j (d x).val = (x.val,c) := (congrArg j (hd x)).trans (hΦ _)
    rw [← sheet_pullback_metric (g t) hj.isImmersion S Y d c hdg]
    congr 1
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [SmoothRiemannianMetric.restrictOpen_inner,SmoothRiemannianMetric.restrictOpen_inner]
    apply volumeRateCutoff_inner_of_eq_one
    apply hone
    let x := d.symm y
    exact ⟨⟨x.val,hSU x.property⟩,
      (interior_subset (s := A) (show x.val ∈ interior A from x.property)),
      (hd x).symm.trans (congrArg Subtype.val (d.apply_symm_apply y))⟩
  obtain ⟨K,hK,hA,_⟩ := Pseudolocality.exists_unique_closed_kernel_for_pseudolocality
    G' a b hab hG'
  exact ⟨{ N := N, metric := G', locallySmooth := hG', volumeRateBound := hrate,
           kernel := K, isKernel := hK, analytic := hA, source := S, target := Y,
           contains := hLA, core := d, pullback := hSY }⟩

end RicciFlow.Analysis.Heat.Evolving
