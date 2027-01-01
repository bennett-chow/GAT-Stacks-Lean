/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowLocalChartsRadiusCaptureTools

/-! # The capture child of the per-chart curvature-radius floor

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
lines 5430–5455; journal Theorem 9.21(a)), in atlas form.

`limitRowLocalChartsRadiusCapture` proves `LimitRowLocalChartsRadiusCaptureStatement E`
(`LimitRowLocalChartsRadiusPiece.lean`): ball capture along static worldlines.

*Proof.* Write the window points of the compact `L ⊆ W_K` as chart points of a compact set
`Q_t` of chart coordinates (`exists_compact_chartCoords`), with spatial part `Q` and times in
`[α, β]`. The limit chart times are a neighbourhood of `α` and `β` (`lrglLim_times_mem_nhds`),
so they contain `[α - 3η, β + 3η]` for some `η > 0`; put `a' = α - 2η`, `b' = β + 2η`.

* About the points of `Q` the closed `g^∞_{b'}`-balls of a radius `r₀ > 0` are compact and lie
  in one compact `Q'` (`exists_uniform_riemannianClosedBallOf`); `|Rm_{g^∞}| ≤ C₀` on
  `[a', b'] × Q'`, so `g^∞_{b'} ≤ Λ g^∞_t` there (metric distortion along the Ricci flow).
* For large `k` the pull-backs `(toCarrier k)^* g^k_t` are `C⁰`-close to `g^∞_t` on `Q'`
  (`ConvergenceChart.metric_tendsto`), so `g^∞_t ≤ 2 (toCarrier k)^* g^k_t`.
* For `x ∈ L` with chart coordinates `(p, t)`, the map `f = ι_t ∘ toCarrier k` (with `ι_t` the
  stage slice read in the row manifold, an isometric local diffeomorphism) is an injective local
  diffeomorphism with `f^* g_k(T_k + t) = (toCarrier k)^* g^k_t ≥ g^∞_{b'} / (2Λ)` on the ball,
  so the `g_k(T_k + t)`-ball of radius `ρ ≤ r₀ / √(2Λ)` about `f p = ψ_k x` lies in
  `f(B̄(p, r₀)) ⊆ f(Q')` (`ball_subset_image_of_metric_lower_on_opens`).
* With `ρ² ≤ η` and `L'` the image of `Q' × [α - η, β + η]` in `R`, a point `y = f p'` and a
  time `s` with `|s - (T_k + t)| ≤ ρ²` give `x' ∈ L'` with chart coordinates `(p', s - T_k)`;
  the stage chart is static along `(α - 3η, β + 3η)`
  (`LimitRow.windowRegularChart_slice_eq_of_mem`), so `ψ_k x' = f p' = y`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Metric
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u v uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Three steps -/

/-- **A thickening of a compact set of times**: if an interval `S` is a neighbourhood of each
point of a nonempty compact `T`, then `[inf T - 3η, sup T + 3η] ⊆ S` for some `η > 0`. -/
theorem exists_thickening_of_isCompact {S T : Set ℝ} (hS : S.OrdConnected) (hT : IsCompact T)
    (hTn : T.Nonempty) (hnhds : ∀ t ∈ T, S ∈ 𝓝 t) :
    ∃ η : ℝ, 0 < η ∧ Icc (sInf T - 3 * η) (sSup T + 3 * η) ⊆ S := by
  have hαT : sInf T ∈ T := hT.sInf_mem hTn
  have hβT : sSup T ∈ T := hT.sSup_mem hTn
  obtain ⟨l₁, u₁, ⟨hl₁, hu₁⟩, hlu₁⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hnhds _ hαT)
  obtain ⟨l₂, u₂, ⟨hl₂, hu₂⟩, hlu₂⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hnhds _ hβT)
  have hαβ : sInf T ≤ sSup T := csInf_le hT.bddBelow hβT
  refine ⟨min ((sInf T - l₁) / 4) ((u₂ - sSup T) / 4), lt_min (by linarith) (by linarith), ?_⟩
  have hη1 := min_le_left ((sInf T - l₁) / 4) ((u₂ - sSup T) / 4)
  have hη2 := min_le_right ((sInf T - l₁) / 4) ((u₂ - sSup T) / 4)
  have hη0 : 0 < min ((sInf T - l₁) / 4) ((u₂ - sSup T) / 4) :=
    lt_min (by linarith) (by linarith)
  exact hS.out (hlu₁ ⟨by linarith, by linarith⟩) (hlu₂ ⟨by linarith, by linarith⟩)

section Chart

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A' : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A'} {J : Set ℝ}

/-- **`g^∞_t ≤ 2 (toCarrier n)^* g^n_t` on compacta** (Theorem 9.21(a) at order `0`): for a
compact `Q'` and a compact window `[a', b']` of limit chart times, for large `n`. -/
theorem convergenceChart_eventually_metric_le_two_pull (K : ConvergenceChart P C J)
    {Q' : Set K.lim.Carrier} (hQ' : IsCompact Q') {a' b' : ℝ} (hIcc : Icc a' b' ⊆ K.lim.times) :
    ∀ᶠ n in atTop, ∃ hn : IsLocalDiffeomorph (𝓡 K.lim.dim) (𝓡 (K.chart n).dim) ∞
      (K.toCarrier n), ∀ t ∈ Icc a' b', ∀ y ∈ Q', ∀ v : TangentSpace (𝓡 K.lim.dim) y,
        (K.lim.metric t).inner y v v ≤
          2 * (localPullMetric ((K.chart n).metric t) (K.toCarrier n) hn).inner y v v := by
  set δ : ℝ := 1 / (2 * ((K.lim.dim : ℝ) + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  have hδn : (K.lim.dim : ℝ) * δ ≤ 1 / 2 := by
    rw [hδdef, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  filter_upwards [K.metric_tendsto Q' hQ' a' b' hIcc 0 δ hδ] with n hmt
  obtain ⟨hloc, hclose⟩ := hmt
  refine ⟨hloc, fun t ht y hy v => ?_⟩
  have hd := (derivNorm_le_sup hQ' (le_refl 0)
    (localPullMetric ((K.chart n).metric t) (K.toCarrier n) hloc)
    (K.lim.metric t) (K.lim.metric t) hy).trans_lt (hclose t ht)
  have hb := metricQuadFormDiff_le_metricDerivNorm
    (localPullMetric ((K.chart n).metric t) (K.toCarrier n) hloc)
    (K.lim.metric t) (K.lim.metric t) y v
  have hfin : Module.finrank ℝ (TangentSpace (𝓡 K.lim.dim) y) = K.lim.dim :=
    finrank_euclideanSpace_fin
  rw [hfin] at hb
  have hnn : 0 ≤ (K.lim.metric t).inner y v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact ((K.lim.metric t).pos y v hv).le
  have hnm : (K.lim.dim : ℝ) * metricDerivNorm 0
      (localPullMetric ((K.chart n).metric t) (K.toCarrier n) hloc)
      (K.lim.metric t) (K.lim.metric t) y ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hd.le (Nat.cast_nonneg _)).trans hδn
  have h3 := mul_le_mul_of_nonneg_right hnm hnn
  have h4 := (abs_le.1 hb).1
  linarith

end Chart

/-- **Ball capture through a slice of a window chart**: let `j : N → c.Carrier` be an
injective local diffeomorphism into the manifold of a window chart `c` of a limit row and `t` a
chart time. If `h ≤ Λ j^* (c.metric t)` on a compact closed ball `B̄_h(p, r₀)`, then every point
of the `g(T + t)`-ball of radius `r₀ / √Λ` about `ι_t (j p)` is `ι_t (j p')` for some `p'` in
that closed ball, `ι_t` the slice read in the row manifold
(`ball_subset_image_of_metric_lower_on_opens` through `ι_t ∘ j`, an injective local
diffeomorphism pulling `g(T + t)` back to `j^* (c.metric t)`). -/
theorem LimitRow.windowRegularChart_ball_capture [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (X : LimitRow.{u} E Y) (a : ℝ) (hlt : X.shiftStart < a)
    (c : (X.slabPair.restrict
      (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.RegularChart)
    (t : c.times) {n : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] [T2Space N]
    {j : N → c.Carrier} (hj : IsLocalDiffeomorph (𝓡 n) (𝓡 c.dim) ∞ j)
    (hjinj : Function.Injective j) (h : SmoothRiemannianMetric (𝓡 n) N) {Λ r₀ : ℝ}
    (hΛ : 0 < Λ) (hr₀ : 0 < r₀) {p : N} (hcpt : IsCompact (riemannianClosedBallOf h p r₀))
    (hlow : ∀ y ∈ riemannianClosedBallOf h p r₀, ∀ v : TangentSpace (𝓡 n) y,
      h.inner y v v ≤ Λ * (localPullMetric (c.metric t) j hj).inner y v v)
    (y : X.M)
    (hy : riemannianEDistOf (I := 𝓘(ℝ, E)) (X.S.base.metric (X.T + t))
      (show X.M from (c.slice t (j p)).val) y < ENNReal.ofReal (r₀ / Real.sqrt Λ)) :
    ∃ p' ∈ riemannianClosedBallOf h p r₀, (show X.M from (c.slice t (j p')).val) = y := by
  have hz : X.shiftStart < ((c.toSpaceTime (j p, t)).time : ℝ) :=
    hlt.trans (c.toSpaceTime (j p, t)).time.2.1.2.1
  obtain ⟨ψ, y', ht, hψ, hdim⟩ := X.exists_windowRegularChart_dim a (c.toSpaceTime (j p, t)) hz
  have hd : c.dim = Module.finrank ℝ E :=
    (RegularChart.dim_eq_of_toSpaceTime_eq_of_mem c ψ t.2 ht hψ.symm).trans hdim
  have hιiso := LimitRow.windowRegularChart_slice_inner X a hlt c t
  have hιs := LimitRow.contMDiff_windowRegularChart_slice X a hlt c t
  have hιloc := isLocalDiffeomorph_of_isometric (c.metric t) (X.S.base.metric (X.T + t)) hd
    hιs hιiso
  let ι : c.Carrier → X.M := fun z => (show X.M from (c.slice t z).val)
  let f : N → X.M := ι ∘ j
  have hfloc : IsLocalDiffeomorph (𝓡 n) 𝓘(ℝ, E) ∞ f := fun z =>
    (hj z).comp (hg := hιloc (j z))
  have hfinj : Function.Injective f := fun z₁ z₂ hf =>
    hjinj (c.injective_slice _ (Subtype.val_injective hf))
  have hfmet : ∀ z (v : TangentSpace (𝓡 n) z),
      (X.S.base.metric (X.T + t)).inner (f z) (mfderiv (𝓡 n) 𝓘(ℝ, E) f z v)
        (mfderiv (𝓡 n) 𝓘(ℝ, E) f z v) = (localPullMetric (c.metric t) j hj).inner z v v := by
    intro z v
    rw [localPullMetric_inner]
    have hcomp : mfderiv (𝓡 n) 𝓘(ℝ, E) f z =
        (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) ι (j z)).comp (mfderiv (𝓡 n) (𝓡 c.dim) j z) :=
      mfderiv_comp z ((hιs _).mdifferentiableAt (by simp))
        ((hj.contMDiff z).mdifferentiableAt (by simp))
    rw [hcomp, ContinuousLinearMap.comp_apply]
    exact hιiso _ _ _
  let U : TopologicalSpace.Opens N := ⊤
  let f' : U → X.M := fun z => f z
  have hf' : IsLocalDiffeomorph (𝓡 n) 𝓘(ℝ, E) ∞ f' :=
    DifferentialGeometry.isLocalDiffeomorph_restrict_open U (hfloc.isLocalDiffeomorphOn _)
  have hinj' : Function.Injective f' := fun z₁ z₂ hf => Subtype.ext (hfinj hf)
  have hsq : 0 < Real.sqrt Λ := Real.sqrt_pos.2 hΛ
  have hcap := ball_subset_image_of_metric_lower_on_opens (X.S.base.metric (X.T + t)) h U f'
    hf' hinj' ⟨p, trivial⟩ hr₀ hsq hcpt (fun _ _ => trivial) (fun z hz v => by
      rw [Real.sq_sqrt hΛ.le]
      rw [show mfderiv (𝓡 n) 𝓘(ℝ, E) f' z = mfderiv (𝓡 n) 𝓘(ℝ, E) f z.val from
        DifferentialGeometry.mfderiv_restrict_open f U z]
      change h.inner z.val v v ≤ Λ * (X.S.base.metric (X.T + t)).inner (f z.val)
        (mfderiv (𝓡 n) 𝓘(ℝ, E) f z.val v) (mfderiv (𝓡 n) 𝓘(ℝ, E) f z.val v)
      exact le_of_le_of_eq (hlow z.val hz v) (congrArg (fun r => Λ * r) (hfmet z.val v).symm))
  obtain ⟨z, hz, hzy⟩ := hcap hy
  exact ⟨z.val, hz, hzy⟩

/-- **The capture child of the per-chart curvature-radius floor** (Bamler II Theorem 9.21(a);
see the module docstring). -/
theorem limitRowLocalChartsRadiusCapture :
    LimitRowLocalChartsRadiusCaptureStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS τ hτ K L hL hLW
  have hR : R.times = Iic 0 := hZ.2.1
  obtain ⟨Qt, hQt, hcover⟩ := exists_compact_chartCoords hR K hL hLW
  rcases Qt.eq_empty_or_nonempty with hQe | ⟨q₀, hq₀⟩
  · refine ⟨∅, isCompact_empty, empty_subset _, 1, one_pos,
      Eventually.of_forall fun k x hx => ?_⟩
    obtain ⟨q, hq, -⟩ := hcover x hx
    exact absurd (hQe ▸ hq) (notMem_empty q)
  -- the chart times
  set T : Set ℝ := (fun q : K.lim.Carrier × K.lim.times => (q.2 : ℝ)) '' Qt with hTdef
  have hT : IsCompact T := hQt.image (continuous_subtype_val.comp continuous_snd)
  have hTn : T.Nonempty := ⟨_, q₀, hq₀, rfl⟩
  have hTs : T ⊆ K.lim.times := by rintro _ ⟨q, -, rfl⟩; exact q.2.2
  have hαT : sInf T ∈ T := hT.sInf_mem hTn
  have hβT : sSup T ∈ T := hT.sSup_mem hTn
  set α := sInf T with hα
  set β := sSup T with hβ
  have hαβ : α ≤ β := csInf_le hT.bddBelow hβT
  obtain ⟨η, hη, hthick⟩ := exists_thickening_of_isCompact K.lim.ordConnected_times hT hTn
    fun t ht => lrglLim_times_mem_nhds hlim hZ K q₀.1 (hTs ht)
  have hlo : α - 3 * η ∈ K.lim.times := hthick ⟨le_rfl, by linarith⟩
  have hhi : β + 3 * η ∈ K.lim.times := hthick ⟨by linarith, le_rfl⟩
  set O : Set ℝ := Ioo (α - 3 * η) (β + 3 * η) with hOdef
  have hOs : O ⊆ K.lim.times := fun s hs =>
    K.lim.ordConnected_times.out hlo hhi (Ioo_subset_Icc_self hs)
  set a' : ℝ := α - 2 * η with ha'def
  set b' : ℝ := β + 2 * η with hb'def
  have ha' : a' ∈ K.lim.times := hOs ⟨by linarith, by linarith⟩
  have hb' : b' ∈ K.lim.times := hOs ⟨by linarith, by linarith⟩
  have hab' : a' < b' := by linarith
  have hIcc : Icc a' b' ⊆ K.lim.times := K.lim.ordConnected_times.out ha' hb'
  -- the spatial compacta and the metric distortion
  set Q : Set K.lim.Carrier := Prod.fst '' Qt with hQdef
  have hQ : IsCompact Q := hQt.image continuous_fst
  obtain ⟨r₀, hr₀, Q', hQ', hball⟩ := exists_uniform_riemannianClosedBallOf (K.lim.metric b') hQ
  obtain ⟨C₀, hC₀, hcurv⟩ := K.lim.exists_curvDerivNorm_le_of_isCompact ha' hb' hab' hQ'
  set Λ := slabDistortion K.lim.dim C₀ a' b' with hΛdef
  have hΛ1 : 1 ≤ Λ := one_le_slabDistortion hC₀ hab'.le
  have hcmp : ∀ y ∈ Q', ∀ t ∈ Icc a' b', ∀ v : TangentSpace (𝓡 K.lim.dim) y,
      (K.lim.metric b').inner y v v ≤ Λ * (K.lim.metric t).inner y v v := by
    intro y hy t ht v
    have h := RicciFlow.Geometry.ChartCutoff.metric_inner_le_of_curvDerivNorm_le K.lim.metric
      K.lim.isRicciFlowOn hab' hIcc (x := y) (K := C₀) (fun σ hσ => hcurv σ hσ y hy)
      (right_mem_Icc.2 hab'.le) ht v
    rwa [finrank_euclideanSpace_fin] at h
  -- the radius
  have hsq : 0 < Real.sqrt (2 * Λ) := Real.sqrt_pos.2 (by linarith)
  set ρ : ℝ := min (r₀ / Real.sqrt (2 * Λ)) (Real.sqrt η) with hρdef
  have hρ : 0 < ρ := lt_min (div_pos hr₀ hsq) (Real.sqrt_pos.2 hη)
  have hρ2 : ρ ^ 2 ≤ η := by
    calc ρ ^ 2 ≤ (Real.sqrt η) ^ 2 := pow_le_pow_left₀ hρ.le (min_le_right _ _) 2
      _ = η := Real.sq_sqrt hη.le
  -- the window identification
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
  set Fm : K.lim.Carrier × K.lim.times → R.flow.SpaceTime :=
    fun q => (e (K.lim.toSpaceTime q)).val with hFmdef
  have hFc : Continuous Fm :=
    continuous_subtype_val.comp (e.continuous.comp K.lim.isOpenEmbedding_toSpaceTime.continuous)
  have hFsw : ∀ q, ((Fm q).time : ℝ) ∈ Ioo a 0 := fun q => (K.lim.times_subset q.2.2).1.2
  have hFwin : ∀ q, K.lim.toSpaceTime q =
      limitRowWindowPoint Z φ R M a (Fm q).time.2 (hFsw q) (Fm q).point := fun q => rfl
  have hFW : ∀ q, Fm q ∈ lrglChartDom K := fun q => ⟨hFsw q, q, hFwin q⟩
  -- the compact `L'`
  set Tη : Set K.lim.times := {σ | (σ : ℝ) ∈ Icc (α - η) (β + η)} with hTηdef
  have hTη : IsCompact Tη := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    convert isCompact_Icc (a := α - η) (b := β + η) using 1
    ext s
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact hσ
    · intro hs
      exact ⟨⟨s, hOs ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩, hs, rfl⟩
  refine ⟨Fm '' (Q' ×ˢ Tη), (hQ'.prod hTη).image hFc, by rintro _ ⟨q, -, rfl⟩; exact hFW q,
    ρ, hρ, ?_⟩
  -- the stage estimates
  filter_upwards [K.eventually_embedding,
    convergenceChart_eventually_metric_le_two_pull K hQ' hIcc] with k hemb hmt
  obtain ⟨hloc, hpull⟩ := hmt
  set X := Z (φ (τ k + M)) with hXdef
  intro x hx s hs y hy
  obtain ⟨q, hq, hqx⟩ := hcover x hx
  have htT : (q.2 : ℝ) ∈ T := ⟨q, hq, rfl⟩
  have hαt : α ≤ q.2 := csInf_le hT.bddBelow htT
  have htβ : (q.2 : ℝ) ≤ β := le_csSup hT.bddAbove htT
  have ht' : (q.2 : ℝ) ∈ Icc a' b' := ⟨by linarith, by linarith⟩
  have htk : (q.2 : ℝ) ∈ (K.chart k).times := hemb.1 q.2.2
  have hpQ : q.1 ∈ Q := ⟨q, hq, rfl⟩
  rw [lrglMap_eq K k (hLW hx) q hqx htk] at hy
  have htime : (q.2 : ℝ) = x.time := congrArg (fun z => (z.time : ℝ)) hqx
  rw [← htime] at hy hs
  have hΛ2 : 0 < 2 * Λ := by linarith
  obtain ⟨p', hp', hp'y⟩ := LimitRow.windowRegularChart_ball_capture X a (hlt (τ k))
    (K.chart k) ⟨q.2, htk⟩ hloc hemb.2.1 (K.lim.metric b') hΛ2 hr₀ (hball q.1 hpQ).1
    (fun z hz v => by
      have hzQ : z ∈ Q' := (hball q.1 hpQ).2 hz
      have h1 := hcmp z hzQ q.2 ht' v
      have h2 := mul_le_mul_of_nonneg_left (hpull q.2 ht' z hzQ v)
        (by linarith : (0 : ℝ) ≤ Λ)
      linarith) y (lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
  have hzQ : p' ∈ Q' := (hball q.1 hpQ).2 hp'
  -- the time-`s` point
  have hs2 := abs_le.1 (hs.trans hρ2)
  have hs'O : s - X.T ∈ O := ⟨by linarith [hs2.1], by linarith [hs2.2]⟩
  have hs'K : s - X.T ∈ K.lim.times := hOs hs'O
  set q' : K.lim.Carrier × K.lim.times := (p', ⟨s - X.T, hs'K⟩) with hq'def
  refine ⟨Fm q', ⟨q', ⟨hzQ, by linarith [hs2.1], by linarith [hs2.2]⟩, rfl⟩, rfl, ?_⟩
  rw [lrglMap_eq K k (hFW q') q' (hFwin q') (hemb.1 hs'K)]
  have htO : (q.2 : ℝ) ∈ O := ⟨by linarith, by linarith⟩
  have hstatic := LimitRow.windowRegularChart_slice_eq_of_mem X a (hlt (τ k)) (K.chart k)
    (hS.hConcentrated (some (τ k))) isOpen_Ioo ordConnected_Ioo (hOs.trans hemb.1)
    (K.toCarrier k p') hs'O htO
  exact hstatic.trans hp'y

end RicciFlow.Bamler.Structure
