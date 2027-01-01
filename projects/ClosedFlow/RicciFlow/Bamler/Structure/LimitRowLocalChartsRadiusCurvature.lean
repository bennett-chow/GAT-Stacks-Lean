/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowLocalChartsRadiusPiece
import RicciFlow.Bamler.MetricFlow.RegularChartTimeSlab
import RicciFlow.Bamler.Structure.LimitRowGlueSliceMetricRow
import RicciFlow.Bamler.Structure.LimitRowGlueSmoothStage
import RicciFlow.Bamler.Structure.LimitRowStarDim
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Curvature.IndexCoefficients
import DifferentialGeometry.Topology.Manifold.InverseFunction.ContDiffOn
import RicciFlow.Bamler.Structure.LimitRowGlueJointSmooth

/-! # The curvature child of the per-chart curvature-radius floor

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
lines 5430–5455; journal Theorem 9.21(a), order `2`), in atlas form.

`limitRowLocalChartsRadiusCurvature` proves `LimitRowLocalChartsRadiusCurvatureStatement E`
(`LimitRowLocalChartsRadiusPiece.lean`): for an atlas member `K` and a compact `L' ⊆ W_K`,
`|Rm_{g_k(T_k + t(x))}|(ψ^K_k x)` is bounded on `L'` for large `k`.

*Proof.*

* `exists_compact_chartCoords`: the window points of `L'` are the chart points of a compact set
  `Q_t` of chart coordinates of `K.lim` (`restrictSpaceTimeHomeomorph`, and `K.lim.toSpaceTime`
  is an open embedding).
* `convergenceChart_exists_eventually_curvDerivNorm_le`: for a compact `Q` of the limit chart
  manifold and a compact set `T` of limit chart times, `|Rm|` of the stage metrics at
  `toCarrier n p` is bounded on `T × Q` for large `n`: `|Rm_{g^∞}|` is bounded on
  `[inf T, sup T] × Q` (`RegularChart.exists_curvDerivNorm_le_of_isCompact`), the pull-backs are
  `1/2`-close in `C²` (`ConvergenceChart.metric_tendsto`), curvature moves little under
  `C²`-small perturbations (`sqrt_normSq_metricRm04At_le_of_metricDerivNorm_le`), and is natural
  under local diffeomorphisms (`curvDerivNorm_localPullMetric`).
* `LimitRow.curvDerivNorm_windowRegularChart_slice`: a slice of a window chart, read in the row
  manifold, is a smooth isometric map between manifolds of the same dimension, so a local
  diffeomorphism (`isLocalDiffeomorph_of_isometric`, the inverse function theorem), and it
  preserves `|Rm|` (`curvDerivNorm_eq_of_isometric`).
* `|Rm|` of the row solution is `curvDerivNorm 0` (`sqrt_rm04_le_of_curvDerivNorm`), and
  `ψ^K_k x` is the stage slice point of the chart coordinates (`lrglMap_eq`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Tensor0SBundle
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u v uE
namespace RicciFlow.Bamler.Structure

/-! ## Isometric maps between manifolds of the same dimension -/

section Isometric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [IsManifold (𝓡 n) ∞ X]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **A smooth isometric map between manifolds of the same dimension is a local
diffeomorphism**: its differential is injective (the metric is positive), hence a linear
isomorphism, and the inverse function theorem applies. -/
theorem isLocalDiffeomorph_of_isometric (g' : SmoothRiemannianMetric (𝓡 n) X)
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hdim : n = Module.finrank ℝ E) {f : X → M}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, E) ∞ f)
    (hiso : ∀ y (v w : TangentSpace (𝓡 n) y), h.inner (f y) (mfderiv (𝓡 n) 𝓘(ℝ, E) f y v)
      (mfderiv (𝓡 n) 𝓘(ℝ, E) f y w) = g'.inner y v w) :
    IsLocalDiffeomorph (𝓡 n) 𝓘(ℝ, E) ∞ f := by
  intro p
  have hfa : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) f p := (hf p).mdifferentiableAt (by simp)
  have hinj' : Function.Injective (mfderiv (𝓡 n) 𝓘(ℝ, E) f p) := by
    refine (injective_iff_map_eq_zero (mfderiv (𝓡 n) 𝓘(ℝ, E) f p)).mpr fun u hu => ?_
    by_contra hne
    have h1 := hiso p u u
    have h2 := g'.pos p u hne
    rw [hu, map_zero] at h1
    linarith
  let D : EuclideanSpace ℝ (Fin n) →L[ℝ] E := mfderiv (𝓡 n) 𝓘(ℝ, E) f p
  have hinj : Function.Injective D := hinj'
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hdim]
  let A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] E :=
    (D.toLinearMap.linearEquivOfInjective hinj hfr).toContinuousLinearEquiv
  exact Topology.Manifold.isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv
    f hf.contMDiffOn isOpen_univ p (mem_univ p) A hfa.hasMFDerivAt

variable [T2Space X] [T2Space M]

/-- **Curvature is preserved by isometric local diffeomorphisms**: `g' = f^* h`, so
`|∇^m Rm_{g'}|(y) = |∇^m Rm_h|(f y)` (`curvDerivNorm_localPullMetric`). -/
theorem curvDerivNorm_eq_of_isometric (g' : SmoothRiemannianMetric (𝓡 n) X)
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) {f : X → M}
    (hf : IsLocalDiffeomorph (𝓡 n) 𝓘(ℝ, E) ∞ f)
    (hiso : ∀ y (v w : TangentSpace (𝓡 n) y), h.inner (f y) (mfderiv (𝓡 n) 𝓘(ℝ, E) f y v)
      (mfderiv (𝓡 n) 𝓘(ℝ, E) f y w) = g'.inner y v w) (m : ℕ) (y : X) :
    curvDerivNorm m g' y = curvDerivNorm m h (f y) := by
  have heq : g' = localPullMetric h f hf := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [localPullMetric_inner]
    exact (hiso x v w).symm
  rw [heq, curvDerivNorm_localPullMetric]

end Isometric

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Slices of window charts preserve curvature -/

/-- **Slices of window-row regular charts preserve `|∇^m Rm|`**: the slice at time `t`, read in
`X.M`, is a smooth isometric map from `c.metric t` to `g(T + t)` between manifolds of
dimension `dim E`. -/
theorem LimitRow.curvDerivNorm_windowRegularChart_slice [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (X : LimitRow.{u} E Y) (a : ℝ) (hlt : X.shiftStart < a)
    (c : (X.slabPair.restrict
      (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.RegularChart)
    (t : c.times) (m : ℕ) (y : c.Carrier) :
    curvDerivNorm m (X.S.base.metric (X.T + t)) (show X.M from (c.slice t y).val) =
      curvDerivNorm m (c.metric t) y := by
  have hz : X.shiftStart < ((c.toSpaceTime (y, t)).time : ℝ) :=
    hlt.trans (c.toSpaceTime (y, t)).time.2.1.2.1
  obtain ⟨ψ, y', ht, hψ, hdim⟩ := X.exists_windowRegularChart_dim a (c.toSpaceTime (y, t)) hz
  have hd : c.dim = Module.finrank ℝ E :=
    (RegularChart.dim_eq_of_toSpaceTime_eq_of_mem c ψ t.2 ht hψ.symm).trans hdim
  have hiso := LimitRow.windowRegularChart_slice_inner X a hlt c t
  have hloc := isLocalDiffeomorph_of_isometric (c.metric t) (X.S.base.metric (X.T + t)) hd
    (LimitRow.contMDiff_windowRegularChart_slice X a hlt c t) hiso
  exact (curvDerivNorm_eq_of_isometric (c.metric t) (X.S.base.metric (X.T + t)) hloc hiso m
    y).symm

/-! ## Curvature of the stages of an atlas member on compacta -/

section Chart

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A' : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A'} {J : Set ℝ}

/-- **Stage curvature bounds on compacta of an atlas member** (Theorem 9.21(a) at order `2`):
for a compact `Q` of the limit chart manifold and limit chart times `α < β`, there is `A` with
`|Rm_{(chart n).metric s}|(toCarrier n p) ≤ A` for `s ∈ [α, β]`, `p ∈ Q` and large `n`. -/
theorem convergenceChart_exists_eventually_curvDerivNorm_le (K : ConvergenceChart P C J)
    {Q : Set K.lim.Carrier} (hQ : IsCompact Q) {α β : ℝ} (hα : α ∈ K.lim.times)
    (hβ : β ∈ K.lim.times) (hαβ : α < β) :
    ∃ A : ℝ, ∀ᶠ n in atTop, ∀ s ∈ Icc α β, ∀ p ∈ Q,
      curvDerivNorm 0 ((K.chart n).metric s) (K.toCarrier n p) ≤ A := by
  have hIcc : Icc α β ⊆ K.lim.times := K.lim.ordConnected_times.out hα hβ
  obtain ⟨C₀, hC₀, hcurv⟩ := K.lim.exists_curvDerivNorm_le_of_isCompact hα hβ hαβ hQ
  refine ⟨stageCurvConst K.lim.dim C₀ (1 / 2), ?_⟩
  filter_upwards [K.metric_tendsto Q hQ α β hIcc 2 (1 / 2) (by norm_num)] with n hn
  obtain ⟨hloc, hclose⟩ := hn
  intro s hs' p hp
  rw [← curvDerivNorm_localPullMetric ((K.chart n).metric s) (K.toCarrier n) hloc 0 p]
  have hjet : ∀ k : ℕ, k ≤ 2 → metricDerivNorm k (localPullMetric ((K.chart n).metric s)
      (K.toCarrier n) hloc) (K.lim.metric s) (K.lim.metric s) p ≤ 1 / 2 := fun k hk =>
    (derivNorm_le_sup hQ hk _ _ _ hp).trans (hclose s hs').le
  have hpert := sqrt_normSq_metricRm04At_le_of_metricDerivNorm_le (K.lim.metric s)
    (localPullMetric ((K.chart n).metric s) (K.toCarrier n) hloc) p (le_refl _) hjet
  rw [finrank_euclideanSpace_fin] at hpert
  have hcy := hcurv s hs' p hp
  change Real.sqrt (normSq0S (K.lim.metric s) p 4 (metricRm04 (K.lim.metric s) p)) ≤ C₀ at hcy
  rw [metricRm04_apply] at hcy
  change Real.sqrt (normSq0S (localPullMetric ((K.chart n).metric s) (K.toCarrier n) hloc) p 4
    (metricRm04 (localPullMetric ((K.chart n).metric s) (K.toCarrier n) hloc) p)) ≤ _
  rw [metricRm04_apply]
  refine hpert.trans ?_
  unfold stageCurvConst
  have hX := Real.sqrt_nonneg (normSq0S (K.lim.metric s) p 4 (metricRm04At (K.lim.metric s) p))
  have hn2 : 0 ≤ (K.lim.dim : ℝ) ^ 2 * (1 / 2) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hcy hn2]

end Chart

/-! ## Compacta of `W_K` in chart coordinates -/

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
    (Iic (0 : ℝ))} {τ : ℕ → ℕ}

/-- **Compacta of `W_K` in chart coordinates**: the window points of a compact `L ⊆ W_K` are
the images under `K.lim.toSpaceTime` of points of one compact set of chart coordinates. -/
theorem exists_compact_chartCoords (hR : R.times = Iic 0)
    (K : ConvergenceChart (fun o => limitRowWindow Z φ R M a (o.map τ))
      ((limitRowWindowCorrespondence Z φ R C M a).reindex (Option.map τ)) (∅ ∩ Ioo a 0))
    {L : Set R.flow.SpaceTime} (hL : IsCompact L) (hLW : L ⊆ lrglChartDom K) :
    ∃ Qt : Set (K.lim.Carrier × K.lim.times), IsCompact Qt ∧ ∀ x (hx : x ∈ L), ∃ q ∈ Qt,
      K.lim.toSpaceTime q = limitRowWindowPoint Z φ R M a x.time.2 (hLW hx).choose x.point := by
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  set Jw : Set ℝ := (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times with hJwdef
  have hJc : Jw.OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter (by rw [hR]; exact ordConnected_Iic)
  have hJ : ∀ t : Jw, IsLeftAccumulationTime Jw t := by
    intro t
    have h1 : a < (t : ℝ) := t.2.1.2.1
    have h2 : (t : ℝ) < 0 := t.2.1.2.2
    refine isLeftAccumulationTime_of_ordConnected hJc t ⟨⟨(a + t) / 2, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩, ?_⟩
    · exact show (a + t) / 2 ≤ 0 by linarith
    · linarith
    · linarith
    · exact hmem _ (by linarith)
    · exact show (a + t) / 2 < (t : ℝ) by linarith
  set e := R.flow.restrictSpaceTimeHomeomorph (inter_subset_right : Jw ⊆ R.times) hJ
  have hJmem : ∀ x : R.flow.SpaceTime, (x.time : ℝ) ∈ Ioo a 0 → (x.time : ℝ) ∈ Jw :=
    fun x h => ⟨⟨h.2.le, h⟩, x.time.2⟩
  set Ls : Set {x : R.flow.SpaceTime // (x.time : ℝ) ∈ Jw} := Subtype.val ⁻¹' L with hLsdef
  have hLs : IsCompact Ls := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    convert hL using 1
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hz
      exact ⟨⟨z, hJmem _ (hLW hz).choose⟩, hz, rfl⟩
  set Lw := e.symm '' Ls with hLwdef
  have hLw : IsCompact Lw := hLs.image e.symm.continuous
  have hLwr : Lw ⊆ range K.lim.toSpaceTime := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hLW hx).choose_spec
  refine ⟨K.lim.toSpaceTime ⁻¹' Lw,
    (K.lim.isOpenEmbedding_toSpaceTime.isInducing.isCompact_preimage_iff hLwr).2 hLw, ?_⟩
  intro x hx
  obtain ⟨q, hq⟩ := (hLW hx).choose_spec
  refine ⟨q, ?_, hq⟩
  change K.lim.toSpaceTime q ∈ Lw
  rw [hq]
  exact ⟨⟨x, hJmem _ (hLW hx).choose⟩, hx, rfl⟩

/-- **The limit chart times are a neighbourhood of each chart time**: lift `K.lim` to `R`
(`liftTimeRestrictionOfLeftAccumulation`) and apply `limitRowChartTimesNhd`; chart times are
window times, so negative, and `R.times = (-∞, 0]` is a neighbourhood of them. -/
theorem lrglLim_times_mem_nhds (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (hZ : IsLimitRowSlabLimit Z φ R C)
    (K : ConvergenceChart (fun o => limitRowWindow Z φ R M a (o.map τ))
      ((limitRowWindowCorrespondence Z φ R C M a).reindex (Option.map τ)) (∅ ∩ Ioo a 0))
    (p : K.lim.Carrier) {σ₀ : ℝ} (hσ : σ₀ ∈ K.lim.times) : K.lim.times ∈ 𝓝 σ₀ := by
  have hR : R.times = Iic 0 := hZ.2.1
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  have hopen : IsOpen (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) :
      Set R.times) := by
    have he : (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) : Set R.times) =
        {t : R.times | a < (t : ℝ)} ∩ {t : R.times | (t : ℝ) < 0} := by
      ext t
      exact ⟨fun h => ⟨h.1.2.1, h.1.2.2⟩,
        fun h => ⟨⟨(show (t : ℝ) < 0 from h.2).le, h.1, h.2⟩, t.2⟩⟩
    rw [he]
    exact (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hJ : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times).OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter (by rw [hR]; exact ordConnected_Iic)
  have hleft : ∀ t : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times : Set ℝ),
      IsLeftAccumulationTime ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) t := by
    intro t
    have h1 : a < (t : ℝ) := t.2.1.2.1
    have h2 : (t : ℝ) < 0 := t.2.1.2.2
    refine isLeftAccumulationTime_of_ordConnected hJ t ⟨⟨(a + t) / 2, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩, ?_⟩
    · exact show (a + t) / 2 ≤ 0 by linarith
    · linarith
    · linarith
    · exact hmem _ (by linarith)
    · exact show (a + t) / 2 < (t : ℝ) by linarith
  let K' : R.flow.RegularChart :=
    RegularChart.liftTimeRestrictionOfLeftAccumulation (F := R.flow)
      (hJI := inter_subset_right) K.lim hopen hleft
  have hσneg : σ₀ < 0 := (K.lim.times_subset hσ).1.2.2
  have hIic : R.times ∈ 𝓝 σ₀ := by rw [hR]; exact Iic_mem_nhds hσneg
  have hK'w : K'.times ∈ 𝓝[R.times] σ₀ :=
    limitRowChartTimesNhd Y Z hlim φ R C hZ K' σ₀ hσ hσneg ⟨p⟩
  rw [nhdsWithin_eq_nhds.2 hIic] at hK'w
  exact hK'w

/-! ## The curvature child -/

omit [NeZero (Module.finrank ℝ E)] in
/-- **The curvature child of the per-chart curvature-radius floor** (Bamler II Theorem 9.21(a)
at order `2`; see the module docstring). -/
theorem limitRowLocalChartsRadiusCurvature :
    LimitRowLocalChartsRadiusCurvatureStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS τ hτ K L' hL' hL'W
  obtain ⟨Qt, hQt, hcover⟩ := exists_compact_chartCoords hZ.2.1 K hL' hL'W
  rcases Qt.eq_empty_or_nonempty with hQe | ⟨q₀, hq₀⟩
  · refine ⟨0, Eventually.of_forall fun k x hx => ?_⟩
    obtain ⟨q, hq, -⟩ := hcover x hx
    exact absurd (hQe ▸ hq) (notMem_empty q)
  set T : Set ℝ := (fun q : K.lim.Carrier × K.lim.times => (q.2 : ℝ)) '' Qt with hTdef
  have hT : IsCompact T := hQt.image (continuous_subtype_val.comp continuous_snd)
  have hTn : T.Nonempty := ⟨_, q₀, hq₀, rfl⟩
  have hTs : T ⊆ K.lim.times := by rintro _ ⟨q, -, rfl⟩; exact q.2.2
  have hαT : sInf T ∈ T := hT.sInf_mem hTn
  have hβT : sSup T ∈ T := hT.sSup_mem hTn
  obtain ⟨l, u, ⟨hlβ, hβu⟩, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1
    (lrglLim_times_mem_nhds hlim hZ K q₀.1 (hTs hβT))
  have hβ' : (sSup T + u) / 2 ∈ K.lim.times := hlu ⟨by linarith, by linarith⟩
  have hαβ : sInf T < (sSup T + u) / 2 := by
    have := csInf_le hT.bddBelow hβT
    linarith
  obtain ⟨A, hA⟩ := convergenceChart_exists_eventually_curvDerivNorm_le K
    (hQt.image continuous_fst) (hTs hαT) hβ' hαβ
  refine ⟨A, ?_⟩
  filter_upwards [hA, K.eventually_embedding] with k hk hemb
  intro x hx
  obtain ⟨q, hq, hqx⟩ := hcover x hx
  have ht : (q.2 : ℝ) ∈ (K.chart k).times := hemb.1 q.2.2
  rw [lrglMap_eq K k (hL'W hx) q hqx ht]
  have htime : (q.2 : ℝ) = x.time := congrArg (fun z => (z.time : ℝ)) hqx
  rw [← htime]
  refine (sqrt_rm04_le_of_curvDerivNorm _ _ _ _ le_rfl).trans ?_
  rw [LimitRow.curvDerivNorm_windowRegularChart_slice (Z (φ (τ k + M))) a (hlt (τ k))
    (K.chart k) ⟨q.2, ht⟩ 0 (K.toCarrier k q.1)]
  have hqT : (q.2 : ℝ) ∈ T := ⟨q, hq, rfl⟩
  exact hk _ ⟨csInf_le hT.bddBelow hqT, (le_csSup hT.bddAbove hqT).trans (by linarith)⟩ _
    ⟨q, hq, rfl⟩

end RicciFlow.Bamler.Structure
