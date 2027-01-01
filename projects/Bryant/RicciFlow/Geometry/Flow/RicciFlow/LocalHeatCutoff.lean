/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.DistanceHeatCutoff
import RicciFlow.Geometry.Flow.RicciFlow.LocalHeatCutoffConstants

/-!
# Local heat cutoff: Bamler arXiv:2008.07093v3, Lemma 9.13

Integrated iteration136 lem:local-cutoff, ER-PSTAR-cutoff. The Ricci norm bound
is imposed only on the original fixed-reference parabolic ball. The output
is continuous on the closed slab, between zero and one, a viscosity
subsolution on (a,b] with past tests, spatially supported in the stated moving
ball inside the reference ball, and uniformly positive on a smaller moving ball.
Constants are explicit functions of dimension, alpha and K only.

The ambient manifold is closed and connected, as in the source. Coefficient
smoothness at time endpoints is locally extendible; no Ricci-flow equation
outside the original slab is assumed. No kernel existence or pseudolocality
result is used.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Topology ContDiff

namespace DifferentialGeometry.PDE.RicciFlow
open Bundle RicciFlow.Analysis.Heat.Evolving
open Geometry.Riemannian Geometry.Curvature Analysis.Parabolic Tensor0SBundle
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [PreconnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
theorem exists_local_heat_cutoff_with_barrier
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t₀ r α K : ℝ} (hr : 0 < r) (hα : 0 < α) (hK : 0 ≤ K)
    (hslab : Icc (t₀ - r ^ 2) t₀ ⊆ D.carrier)
    (hreg : Ioo (t₀ - r ^ 2) t₀ ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric (t₀ - r ^ 2) t₀)
    (O : M)
    (hRic : ∀ s ∈ Icc (t₀ - r ^ 2) t₀, ∀ y : M,
      riemannianEDistOf (S.base.metric t₀) O y < ENNReal.ofReal (α*r) →
        Real.sqrt (normSq0S (S.base.metric s) y 2 (S.ricciAt s y)) ≤ K/r ^ 2) :
    ∃ u : ℝ → M → ℝ,
      IsBarrierHeatSubsolutionOn S.base.metric u (t₀ - r ^ 2) t₀ ∧
      ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc (t₀ - r ^ 2) t₀ ×ˢ univ) ∧
      (∀ s ∈ Icc (t₀ - r ^ 2) t₀, ∀ y, u s y ∈ Icc 0 1) ∧
      IsViscosityHeatSubsolutionOn S.base.metric u (t₀ - r ^ 2) t₀ ∧
      ∀ s ∈ Icc (t₀ - r ^ 2) t₀,
        IsCompact (tsupport (u s)) ∧
        tsupport (u s) ⊆
          {y | riemannianEDistOf (S.base.metric s) O y <
            ENNReal.ofReal (localHeatCutoffOuterRadius α K*r)} ∧
        {y | riemannianEDistOf (S.base.metric s) O y <
          ENNReal.ofReal (localHeatCutoffOuterRadius α K*r)} ⊆
          {y | riemannianEDistOf (S.base.metric t₀) O y < ENNReal.ofReal (α*r)} ∧
        ∀ y, riemannianEDistOf (S.base.metric s) O y <
          ENNReal.ofReal (localHeatCutoffCoreRadius (Module.finrank ℝ E) α K*r) →
          localHeatCutoffCoreRadius (Module.finrank ℝ E) α K ≤ u s y := by
  let A := localHeatCutoffScale α K
  let C := localHeatCutoffDecay (Module.finrank ℝ E) α K
  let a := t₀ - r ^ 2
  let d := fun s y => (riemannianEDistOf (S.base.metric s) O y).toReal
  let u := fun s y => Real.exp (-(C/r ^ 2)*(s-a)) * Real.quarticCutoff ((d s y-A*r)/(A*r))
  have hA : 0 < A := localHeatCutoffScale_pos hα
  have hAr : 0 < A*r := mul_pos hA hr
  have hrsq : 0 < r ^ 2 := sq_pos_of_pos hr
  have hab : a < t₀ := by dsimp only [a]; linarith
  have hC : 0 ≤ C := localHeatCutoffDecay_nonneg _ _ _
  have hCr : 0 ≤ C/r ^ 2 := div_nonneg hC hrsq.le
  have hKr : 0 ≤ K/r ^ 2 := div_nonneg hK hrsq.le
  have hsup : Real.timeDisplacementSup a t₀ t₀ = r ^ 2 := by
    rw [Real.timeDisplacementSup_eq_max hab.le]
    have ha : a-t₀ = -r ^ 2 := by dsimp only [a]; ring
    rw [ha,sub_self,abs_zero,abs_neg,abs_of_nonneg hrsq.le,max_eq_left hrsq.le]
  have hrad : Real.exp (-((K/r ^ 2)*Real.timeDisplacementSup a t₀ t₀))*(α*r) =
      8*A*r := by
    rw [hsup,div_mul_cancel₀ K hrsq.ne']
    dsimp only [A,localHeatCutoffScale]
    ring
  have hball (s : ℝ) (hs : s ∈ Icc a t₀) :
      {y | riemannianEDistOf (S.base.metric s) O y < ENNReal.ofReal (8*A*r)} ⊆
        {y | riemannianEDistOf (S.base.metric t₀) O y < ENNReal.ofReal (α*r)} := by
    have hb := ball_subset_of_local_ricci_norm S hS hKr O hslab hreg hRic hs
      ⟨hab.le,le_rfl⟩
    change {y | riemannianEDistOf (S.base.metric s) O y <
        ENNReal.ofReal (Real.exp (-((K/r ^ 2)*Real.timeDisplacementSup a t₀ t₀))*(α*r))} ⊆ _ at hb
    rw [hrad] at hb
    exact hb
  have hRicSmall : ∀ s ∈ Icc a t₀, ∀ y : M,
      riemannianEDistOf (S.base.metric s) O y < ENNReal.ofReal (A*r/2) →
        ∀ v : TangentSpace I y, ricciTensor (S.base.metric s) y v v ≤
          (K/r ^ 2)*(S.base.metric s).inner y v v := by
    intro s hs y hy v
    have hybig : riemannianEDistOf (S.base.metric s) O y < ENNReal.ofReal (8*A*r) :=
      hy.trans_le (ENNReal.ofReal_le_ofReal (by nlinarith [hAr]))
    exact (le_abs_self _).trans
      (ricci_quadratic_form_le_of_norm_le S y v (hRic s hs y (hball s hs hybig)))
  have hsub := distance_quarticCutoff_barrier_subsolution S hS hab hslab hreg hg O
    (half_pos hAr) (show A*r/2 ≤ A*r by linarith) hAr hKr hRicSmall
  dsimp only at hsub
  rw [localHeatCutoff_physicalDecay (Module.finrank ℝ E) hα hr] at hsub
  have hdjoint := hg.continuousOn_distance hab.le
  have hd : ContinuousOn (fun p : ℝ × M => d p.1 p.2) (Icc a t₀ ×ˢ univ) :=
    hdjoint.comp (f := fun p : ℝ × M => (p.1,O,p.2)) (by fun_prop)
      (fun p hp => ⟨hp.1,mem_univ _⟩)
  have hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a t₀ ×ˢ univ) := by
    apply ContinuousOn.mul (by fun_prop)
    exact Real.continuous_quarticCutoff.comp_continuousOn
      ((hd.sub continuousOn_const).div_const (A*r))
  refine ⟨u,hsub.1,hu,?_,hsub.2,?_⟩
  · intro s hs y
    exact Real.exp_quarticCutoff_mem_Icc hCr hs (d s y)
  · intro s hs
    refine ⟨(isClosed_tsupport (u s)).isCompact,?_,?_,?_⟩
    · have hds : Continuous (d s) := by
        rw [← continuousOn_univ]
        exact hd.comp (f := fun y : M => (s,y)) (by fun_prop)
          (fun y _ => ⟨hs,mem_univ y⟩)
      have ht := Real.tsupport_quarticCutoff_subset hds (Real.exp (-(C/r ^ 2)*(s-a)))
        (A*r) hAr (R := 4*A*r) (by nlinarith [hAr])
      intro y hy
      have hdy := ht hy
      have he := (ENNReal.ofReal_lt_ofReal_iff (by nlinarith [hAr] : 0 < 4*A*r)).mpr hdy
      rw [ENNReal.ofReal_toReal (riemannianEDistOf_ne_top (S.base.metric s) O y)] at he
      exact he
    · intro y hy
      apply hball s hs
      exact hy.trans_le (ENNReal.ofReal_le_ofReal (by
        dsimp only [localHeatCutoffOuterRadius]
        nlinarith [hAr]))
    · intro y hy
      have hc := min_le_left (A/2) (Real.exp (-C)/2)
      have hcy : localHeatCutoffCoreRadius (Module.finrank ℝ E) α K ≤ A/2 := hc
      have hdlt := ENNReal.toReal_lt_of_lt_ofReal hy
      have hdy : d s y ≤ A*r := by
        have hh := mul_le_mul_of_nonneg_right hcy hr.le
        dsimp only [d]
        nlinarith [hAr]
      have hprofile : Real.quarticCutoff ((d s y-A*r)/(A*r)) = 1 :=
        Real.quarticCutoff_eq_one
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hdy) hAr.le)
      change localHeatCutoffCoreRadius (Module.finrank ℝ E) α K ≤
        Real.exp (-(C/r ^ 2)*(s-a))*Real.quarticCutoff ((d s y-A*r)/(A*r))
      rw [hprofile,mul_one]
      have htime : s-a ≤ r ^ 2 := by dsimp only [a] at *; linarith [hs.2]
      have htime' := mul_le_mul_of_nonneg_left htime hCr
      rw [div_mul_cancel₀ C hrsq.ne'] at htime'
      have he : Real.exp (-C) ≤ Real.exp (-(C/r ^ 2)*(s-a)) :=
        Real.exp_le_exp.mpr (by linarith)
      exact (min_le_right _ _).trans ((by linarith [Real.exp_pos (-C)] :
        Real.exp (-C)/2 ≤ Real.exp (-C)).trans he)

/-- Compatibility projection retaining the original public signature. -/
theorem exists_local_heat_cutoff
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t₀ r α K : ℝ} (hr : 0 < r) (hα : 0 < α) (hK : 0 ≤ K)
    (hslab : Icc (t₀ - r ^ 2) t₀ ⊆ D.carrier)
    (hreg : Ioo (t₀ - r ^ 2) t₀ ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric (t₀ - r ^ 2) t₀)
    (O : M)
    (hRic : ∀ s ∈ Icc (t₀ - r ^ 2) t₀, ∀ y : M,
      riemannianEDistOf (S.base.metric t₀) O y < ENNReal.ofReal (α*r) →
        Real.sqrt (normSq0S (S.base.metric s) y 2 (S.ricciAt s y)) ≤ K/r ^ 2) :
    ∃ u : ℝ → M → ℝ,
      ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc (t₀ - r ^ 2) t₀ ×ˢ univ) ∧
      (∀ s ∈ Icc (t₀ - r ^ 2) t₀, ∀ y, u s y ∈ Icc 0 1) ∧
      IsViscosityHeatSubsolutionOn S.base.metric u (t₀ - r ^ 2) t₀ ∧
      ∀ s ∈ Icc (t₀ - r ^ 2) t₀,
        IsCompact (tsupport (u s)) ∧
        tsupport (u s) ⊆
          {y | riemannianEDistOf (S.base.metric s) O y <
            ENNReal.ofReal (localHeatCutoffOuterRadius α K*r)} ∧
        {y | riemannianEDistOf (S.base.metric s) O y <
          ENNReal.ofReal (localHeatCutoffOuterRadius α K*r)} ⊆
          {y | riemannianEDistOf (S.base.metric t₀) O y < ENNReal.ofReal (α*r)} ∧
        ∀ y, riemannianEDistOf (S.base.metric s) O y <
          ENNReal.ofReal (localHeatCutoffCoreRadius (Module.finrank ℝ E) α K*r) →
          localHeatCutoffCoreRadius (Module.finrank ℝ E) α K ≤ u s y := by
  obtain ⟨u, _, hrest⟩ := exists_local_heat_cutoff_with_barrier
    S hS hr hα hK hslab hreg hg O hRic
  exact ⟨u, hrest⟩

end DifferentialGeometry.PDE.RicciFlow
