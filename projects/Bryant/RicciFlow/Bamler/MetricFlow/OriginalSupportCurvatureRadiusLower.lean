/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportAmbientRegularChart
import RicciFlow.Bamler.MetricFlow.ChartRealization
import RicciFlow.Bamler.Regularity.CurvatureRadius
import RicciFlow.Bamler.MetricFlow.ConvergenceChartSubseq

/-! # Original radius lower bounds from actual support curvature
The canonical full support chart transfers a regular-spacetime curvature bound
back to the original fixed-reference-time closed cylinder. A smaller closed
future window stays strictly below the singleton terminal time.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal
universe u v
namespace Bamler.SmoothFlow
open MetricFlow
private local instance {n : ℕ} [NeZero n] :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

/-- An actual support-spacetime curvature bound gives an original curvature
radius floor on the exact original domain, without a supplied radius bound. -/
theorem le_original_curvatureRadius_of_support_curvature_bound
    {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {D : RealTimeInterval} (Q : SolutionOn (I := 𝓡 n) (M := M) D)
    (hD : D.carrier.OrdConnected) (hleft : ∀ t ∈ D.carrier, ∃ s ∈ D.carrier, s < t)
    (hf : RicciFlow.Geometry.Flow.IsRicciFlowOn Q.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn Q.base.metric D.carrier K)
    {T : ℝ} (hT : IsGreatest D.carrier T) (pole : M) :
    let F := (MetricFlowPair.ofConjugateHeatFlowSupport
      ((metricFlowOfRicciFlowOn hD hf hK).conjugateHeatKernelOfGreatest hT pole)).flow
    ∀ (hIn : D.carrier.Nontrivial)
      (hc : ∀ a b : F.RegularChart, a.toRegularPartChart.Compatible b.toRegularPartChart)
      (q : F.regularPart) (r ρ : ℝ),
      0 < ρ → ρ ≤ r → (q.val.time : ℝ) + ρ ^ 2 < T →
      let S := F.regularPartSpacetime hD hIn hc
      S.RmBoundedOn (S.parabolicBall q r) (r ^ 2)⁻¹ →
      ENNReal.ofReal ρ ≤ curvatureRadius Q q.val.point.val q.val.time := by
  intro F hIn hc q r ρ hρ hρr hfuture S hRm
  have hr : 0 < r := hρ.trans_le hρr
  have hqT : (q.val.time : ℝ) < T := lt_of_le_of_lt
    (le_add_of_nonneg_right (sq_nonneg ρ)) hfuture
  let c := ricciFlowHeatKernelSupportRegularChart hD hleft hf hK hT pole
  have ht : (q.val.time : ℝ) ∈ c.openTimes :=
    ⟨⟨q.val.time.2, hqT⟩, inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hqT))⟩
  have hcenter : c.toSpaceTime (q.val.point.val, ⟨q.val.time, ht.1⟩) = q.val := rfl
  have hadm : IsCurvatureRadius Q q.val.point.val q.val.time ρ := by
    refine ⟨hρ, ?_⟩
    intro s hs hst y hy
    have hsq : ρ ^ 2 ≤ r ^ 2 := (sq_le_sq₀ hρ.le hr.le).mpr hρr
    have hsT : s < T := (show s ≤ (q.val.time : ℝ) + ρ ^ 2 by
      linarith [(abs_le.mp hst).2]).trans_lt hfuture
    have hseg : uIcc (q.val.time : ℝ) s ⊆ c.openTimes := by
      intro z hz
      have hzD := hD.uIcc_subset q.val.time.2 hs hz
      have hzT := ordConnected_Iio.uIcc_subset hqT hsT hz
      exact ⟨⟨hzD, hzT⟩, inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hzT))⟩
    have hw : s ∈ Icc ((q.val.time : ℝ) - r ^ 2) ((q.val.time : ℝ) + r ^ 2) :=
      ⟨by linarith [(abs_le.mp hst).1], by linarith [(abs_le.mp hst).2]⟩
    have hcurv := c.curvDerivNorm_le_of_rmBoundedOn hD hIn hc ht hcenter hRm hw hseg
      (hy.trans_le (ENNReal.ofReal_le_ofReal hρr))
    change Real.sqrt (Tensor0SBundle.normSq0S (Q.base.metric s) y 4
      (Q.base.rm04 s y)) ≤ (r ^ 2)⁻¹ at hcurv
    apply hcurv.trans
    rw [← inv_pow]
    exact (sq_le_sq₀ (inv_nonneg.mpr hr.le) (inv_nonneg.mpr hρ.le)).mpr
      (inv_anti₀ hρ hρr)
  exact hadm.le_radius

/-- A fixed actual support curvature bound and a strict-past limiting time give
one positive original-radius floor for the entire sufficiently late sequence. -/
theorem exists_eventually_le_original_curvatureRadius_of_support_bound
    {n : ℕ} [NeZero n] {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {D : ℕ → RealTimeInterval} (Q : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hD : ∀ k, (D k).carrier.OrdConnected)
    (hleft : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (Q k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (Q k).base.metric (D k).carrier (K k))
    {T : ℝ} (hT : ∀ k, IsGreatest (D k).carrier T) (pole : ∀ k, M k) :
    let F := fun k => (MetricFlowPair.ofConjugateHeatFlowSupport
      ((metricFlowOfRicciFlowOn (hD k) (hf k) (hK k)).conjugateHeatKernelOfGreatest
        (hT k) (pole k))).flow
    ∀ (hIn : ∀ k, (D k).carrier.Nontrivial)
      (hc : ∀ k, ∀ a b : (F k).RegularChart,
        a.toRegularPartChart.Compatible b.toRegularPartChart)
      (x : ∀ k, (F k).SpaceTime) (t r : ℝ),
      0 < r → t < T → Tendsto (fun k => (x k).time.val) atTop (𝓝 t) →
      (∀ᶠ k in atTop, ∃ hx : x k ∈ (F k).regularPart,
        let S := (F k).regularPartSpacetime (hD k) (hIn k) (hc k)
        S.RmBoundedOn (S.parabolicBall ⟨x k, hx⟩ r) (r ^ 2)⁻¹) →
      ∃ ρ > 0, ∀ᶠ k in atTop,
        ENNReal.ofReal ρ ≤ curvatureRadius (Q k) (x k).point.val (x k).time := by
  intro F hIn hc x t r hr ht htime hbound
  have hgap : 0 < T - t := sub_pos.mpr ht
  obtain ⟨ρ, hρ, hlt⟩ := exists_between (lt_min hr (Real.sqrt_pos.mpr hgap))
  have hρr : ρ ≤ r := (hlt.trans_le (min_le_left _ _)).le
  have hρsq : ρ ^ 2 < T - t := by
    have hh := (sq_lt_sq₀ hρ.le (Real.sqrt_nonneg (T - t))).mpr
      (hlt.trans_le (min_le_right _ _))
    rwa [Real.sq_sqrt hgap.le] at hh
  have hfuture : ∀ᶠ k in atTop, (x k).time.val + ρ ^ 2 < T := by
    filter_upwards [htime.eventually (eventually_lt_nhds
      (show t < T - ρ ^ 2 by linarith))] with k hk
    linarith
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hfuture, hbound] with k hk hb
  obtain ⟨hx, hRm⟩ := hb
  exact le_original_curvatureRadius_of_support_curvature_bound
    (Q k) (hD k) (hleft k) (hf k) (hK k) (hT k) (pole k)
    (hIn k) (hc k) ⟨x k, hx⟩ r ρ hρ hρr hk hRm

open MetricFlow.SmoothConvergence
/-- Every universal original-radius limit at a smooth point is strictly positive,
along any further strict subsequence and for the same retained set. -/
theorem original_radius_limit_pos_of_isSmoothAt
    {n : ℕ} [NeZero n] {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, OrdConnected (D k).carrier)
    (hleft : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {T : ℝ} (hT : ∀ k, IsGreatest (D k).carrier T) (pole : ∀ k, M k)
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf) :
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier := fun k =>
      MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).conjugateHeatKernelOfGreatest
          (hT k) (pole k))
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with | none => Pinf | some k => sources k
    ∀ {A J : Set ℝ} (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A)
      (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
      (hcompat : RegularPartsCompatible P) (z : Pinf.flow.SpaceTime),
      IsSmoothAt C J hI hIn hcompat z → (z.time : ℝ) < T →
      ∀ (κ : ℕ → ℕ), StrictMono κ → ∀ L : ℝ≥0∞,
      (∀ xs : ∀ k, (P (some (κ k))).flow.SpaceTime,
        (C.reindex (Option.map κ)).PointConvergesWithin
          (fun o => (extend (P := fun o => P (Option.map κ o)) z xs o).time)
          (fun o => (extend (P := fun o => P (Option.map κ o)) z xs o).point) J →
        Tendsto (fun k => curvatureRadius (S (κ k)) (xs k).point.val (xs k).time)
          atTop (𝓝 L)) → 0 < L := by
  intro sources domains P A J C hI hIn hcompat z hz hzT κ hκ L hlim
  obtain ⟨w⟩ := hz
  have hw : (C.reindex (Option.map κ)).PointConvergesWithin
      (fun o => (extend (P := fun o => P (Option.map κ o)) z
        (fun k => w.point (κ k)) o).time)
      (fun o => (extend (P := fun o => P (Option.map κ o)) z
        (fun k => w.point (κ k)) o).point) J :=
    (pointConvergesWithin_congr (extend_comp κ z w.point) J).mp
      (w.converges.comp_strictMono hκ)
  obtain ⟨ρ, hρ, hfloor⟩ := exists_eventually_le_original_curvatureRadius_of_support_bound
    (fun k => S (κ k)) (fun k => hi (κ k)) (fun k => hleft (κ k))
    (fun k => hf (κ k)) (fun k => hK (κ k)) (fun k => hT (κ k))
    (fun k => pole (κ k)) (fun k => hIn (some (κ k))) (fun k => hcompat (some (κ k)))
    (fun k => w.point (κ k)) z.time w.scale w.scale_pos hzT hw.1
    (hκ.tendsto_atTop.eventually w.curvature)
  have hle : ENNReal.ofReal ρ ≤ L :=
    le_of_tendsto_of_tendsto tendsto_const_nhds (hlim (fun k => w.point (κ k)) hw) hfloor
  exact (ENNReal.ofReal_pos.mpr hρ).trans_le hle
end Bamler.SmoothFlow
