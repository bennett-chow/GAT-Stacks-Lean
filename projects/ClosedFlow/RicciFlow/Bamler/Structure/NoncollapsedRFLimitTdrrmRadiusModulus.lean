/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitTdrrmExtension

/-! # The radius modulus child of `Lem_tdrrm`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.4836–4846 (the uniform charts of
Lemma 9.23, the `2`-Lipschitz maps `ψ_k`, worldlines, `r_Rm` `1`-Lipschitz in space and
`|∂_t r_Rm²| ≤ C(n)`). `NoncollapsedRFLimitTdrrmRadiusModulusStatement` is proved.

* `tdrrm_spatial_modulus`: at `x ∈ ℛ*(κ)` one neighbourhood `U` of `x`, chosen before the
  subsequence, such that families converging to points of `U` are eventually close in the rows
  to a family converging to `x`, at the time of the latter. `U` is the image of a product of a
  ball and a time window in a reference chart `K₀` of the uniform chart clause
  (`uniformChartAt_of_export`). Along a further subsequence of every subsequence, another chart
  `K` covers the clause's neighbourhood; the worldline of a point of `U` in `K₀` is one in `K`
  (time-independent slice transitions of the `H_n`-concentrated limit,
  `exists_worldline_of_transitionsTimeIndependent`), and a short path of `K₀` at the time of `x`
  is chained through `K` (`eventually_le_of_local_chain`): the slice maps of both charts are local
  isometries, and `ψ_k` is eventually `2`-Lipschitz near each point of `K`
  (`exists_local_eventually_edist_le_pair`). Row worldlines (`row_chart_worldline`) move the
  row points between times.
* `noncollapsedRFLimitTdrrmRadiusModulus`: the curvature radius is `1`-Lipschitz in space and
  `|∂_t r_Rm²| ≤ C(n)` (`curvatureRadius_le_add_riemannianEDistOf`,
  `curvatureRadius_le_add_sqrt_time`); the value `⊤` is handled by those bounds.

Box #6, `bamStruct_thm_2_5*`, `Cor_RRstar_RR`, `Box210NullEveryStatement`, the radius and Nash
transfers and `ℛ = ℛ*` are not used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped Topology ENNReal NNReal Manifold ContDiff

namespace RicciFlow.Bamler.Structure

/-! ## A chain estimate along `[0, 1]` -/

/-- **Chaining a local bound along `[0, 1]`.** If `D k` satisfies the triangle inequality, `ℓ` is
additive on `[0, 1]`, and near every point of `[0, 1]` eventually `D k a b ≤ 2 ℓ a b` for
`a ≤ b` close to it, then eventually `D k 0 1 ≤ 2 ℓ 0 1` (a Lebesgue number and a uniform
partition). -/
theorem eventually_le_of_local_chain {D : ℕ → ℝ → ℝ → ℝ≥0∞} {ℓ : ℝ → ℝ → ℝ≥0∞}
    (htri : ∀ k a b c, D k a c ≤ D k a b + D k b c)
    (hadd : ∀ a b c : ℝ, 0 ≤ a → a ≤ b → b ≤ c → c ≤ 1 → ℓ a b + ℓ b c = ℓ a c)
    (hloc : ∀ s ∈ Icc (0 : ℝ) 1, ∃ O ∈ 𝓝 s, ∀ᶠ k in atTop, ∀ a ∈ O, ∀ b ∈ O,
      a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b → D k a b ≤ 2 * ℓ a b) :
    ∀ᶠ k in atTop, D k 0 1 ≤ 2 * ℓ 0 1 := by
  choose O hO hev using hloc
  obtain ⟨lam, hlam, hleb⟩ := lebesgue_number_lemma_of_metric (s := Icc (0 : ℝ) 1)
    (c := fun i : Icc (0 : ℝ) 1 => interior (O i i.2)) isCompact_Icc
    (fun _ => isOpen_interior)
    (fun s hs => mem_iUnion.mpr ⟨⟨s, hs⟩, mem_interior_iff_mem_nhds.mpr (hO s hs)⟩)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hlam
  set N : ℕ := m + 1 with hN
  have hNpos : (0 : ℝ) < N := by positivity
  let pt : ℕ → ℝ := fun j => (j : ℝ) / N
  have hpt_mem : ∀ j ≤ N, pt j ∈ Icc (0 : ℝ) 1 := by
    intro j hj
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hNpos]
    exact_mod_cast hj
  have hstep : ∀ j : Fin N, ∃ i : Icc (0 : ℝ) 1, pt j ∈ O i i.2 ∧ pt (j + 1) ∈ O i i.2 := by
    intro j
    obtain ⟨i, hi⟩ := hleb (pt j) (hpt_mem j j.2.le)
    refine ⟨i, interior_subset (hi (Metric.mem_ball_self hlam)), interior_subset (hi ?_)⟩
    rw [Metric.mem_ball, Real.dist_eq]
    have : pt (j + 1) - pt j = 1 / N := by
      simp only [pt]
      push_cast
      field_simp
      ring
    rw [this, abs_of_pos (by positivity)]
    simpa [hN] using hm
  choose i hi using hstep
  filter_upwards [Filter.eventually_all.mpr fun j : Fin N => hev (i j) (i j).2] with k hk
  have key : ∀ j, 1 ≤ j → j ≤ N → D k 0 (pt j) ≤ 2 * ℓ 0 (pt j) := by
    intro j hj1
    induction j, hj1 using Nat.le_induction with
    | base =>
      intro h1
      have h := hk ⟨0, by omega⟩ (pt 0) (hi ⟨0, by omega⟩).1 (pt 1) (hi ⟨0, by omega⟩).2
        (hpt_mem 0 (by omega)) (hpt_mem 1 h1) (by simp only [pt]; gcongr; norm_num)
      simpa [pt] using h
    | succ j hj ih =>
      intro hjN
      have h := hk ⟨j, by omega⟩ (pt j) (hi ⟨j, by omega⟩).1 (pt (j + 1)) (hi ⟨j, by omega⟩).2
        (hpt_mem j (by omega)) (hpt_mem (j + 1) hjN) (by simp only [pt]; gcongr; norm_num)
      have hadd' := hadd 0 (pt j) (pt (j + 1)) le_rfl (hpt_mem j (by omega)).1
        (by simp only [pt]; gcongr; norm_num) (hpt_mem (j + 1) hjN).2
      calc D k 0 (pt (j + 1)) ≤ D k 0 (pt j) + D k (pt j) (pt (j + 1)) := htri _ _ _ _
        _ ≤ 2 * ℓ 0 (pt j) + 2 * ℓ (pt j) (pt (j + 1)) := add_le_add (ih (by omega)) h
        _ = 2 * ℓ 0 (pt (j + 1)) := by rw [← mul_add, hadd']
  have h := key N (by omega) le_rfl
  have hone : pt N = 1 := div_self hNpos.ne'
  rwa [hone] at h

open Bundle in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Additivity of `metricPathELength`. -/
theorem metricPathELength_add' {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    (g : SmoothRiemannianMetric (𝓡 m) M) (γ : ℝ → M) {a b c : ℝ} (h : a ≤ b) (h' : b ≤ c) :
    metricPathELength (I := 𝓡 m) g γ a b + metricPathELength (I := 𝓡 m) g γ b c =
      metricPathELength (I := 𝓡 m) g γ a c := by
  let _ : RiemannianBundle (fun z : M => TangentSpace (𝓡 m) z) := ⟨g.toRiemannianMetric⟩
  exact Manifold.pathELength_add h h'

/-! ## Worldlines across two charts of a flow with time-independent transitions -/

/-- **Worldlines are chart independent.** If slice transitions are time independent and the
worldline of `y` in `φ` lies over a closed window in the image of `ψ`, then it is a worldline
of `ψ`: one point `z` of `ψ` with `φ(y, s) = ψ(z, s)` over the window. -/
theorem exists_worldline_of_transitionsTimeIndependent {I : Set ℝ} {F : MetricFlow I}
    (hF : F.TransitionsTimeIndependent) (φ ψ : F.RegularChart) (y : φ.Carrier) {a b : ℝ}
    (hab : a ≤ b) (hφ : Icc a b ⊆ φ.openTimes) (hψ : Icc a b ⊆ ψ.openTimes)
    (hr : ∀ s (hs : s ∈ Icc a b), φ.toSpaceTime (y, ⟨s, (hφ hs).1⟩) ∈ range ψ.toSpaceTime) :
    ∃ z : ψ.Carrier, ∀ s (hs : s ∈ Icc a b),
      φ.toSpaceTime (y, ⟨s, (hφ hs).1⟩) = ψ.toSpaceTime (z, ⟨s, (hψ hs).1⟩) := by
  have hspec : ∀ s : Icc a b, ∃ c : ψ.Carrier,
      ψ.toSpaceTime (c, ⟨s, (hψ s.2).1⟩) = φ.toSpaceTime (y, ⟨s, (hφ s.2).1⟩) := by
    intro s
    obtain ⟨⟨c, t⟩, hct⟩ := hr s s.2
    have ht : t = ⟨s, (hψ s.2).1⟩ :=
      Subtype.ext (congrArg (fun z : F.SpaceTime => (z.time : ℝ)) hct)
    rw [ht] at hct
    exact ⟨c, hct⟩
  choose f hf using hspec
  have hloc : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq f).mpr
    intro s
    obtain ⟨χ, U, hU, J, hJ, hmap⟩ := hF φ ψ y (f s) s (hφ s.2) (hψ s.2) (hf s).symm
    have hyU : y ∈ U := mem_of_mem_nhds hU
    have heq : f s = χ y := congrArg Prod.fst <| ψ.injective_toSpaceTime <| by
      have h1 := hmap y hyU s (hφ s.2).1 (hψ s.2).1 (mem_of_mem_nhdsWithin
        (φ.times_subset (hφ s.2).1) hJ)
      exact (hf s).trans h1
    have hc : Tendsto (fun r : Icc a b => (r : ℝ)) (𝓝 s) (𝓝[I] (s : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.tendsto s,
        Eventually.of_forall fun r => φ.times_subset (hφ r.2).1⟩
    filter_upwards [hc hJ] with r hrJ
    have h2 : f r = χ y := congrArg Prod.fst <| ψ.injective_toSpaceTime <|
      (hf r).trans (hmap y hyU r (hφ r.2).1 (hψ r.2).1 hrJ)
    exact h2.trans heq.symm
  let : PreconnectedSpace (Icc a b) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  refine ⟨f ⟨a, left_mem_Icc.mpr hab⟩, fun s hs => ?_⟩
  rw [← hloc.apply_eq_of_preconnectedSpace ⟨s, hs⟩ ⟨a, left_mem_Icc.mpr hab⟩]
  exact (hf ⟨s, hs⟩).symm

/-! ## A symmetric local distance bound in a convergence chart -/

section PairDistance

open RicciFlow.Geometry DifferentialGeometry.CheegerGromovCompactness
  DifferentialGeometry.Geometry.Metric

universe u v

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- The limit metrics near `t₀` are at most twice the metric at `t₀` on a compact ball (copy of
the private comparison in `ConvergenceChartLocalDistance`). -/
private theorem local_time_comparison'
    (K : ConvergenceChart P C J) {t₀ : ℝ} (ht₀ : t₀ ∈ interior K.lim.times)
    (p : K.lim.Carrier) {R : ℝ}
    (hB : IsCompact (riemannianClosedBallOf (K.lim.metric t₀) p R)) :
    ∃ δ : ℝ, 0 < δ ∧ Icc (t₀ - δ) (t₀ + δ) ⊆ interior K.lim.times ∧
      ∀ (t : Icc (t₀ - δ) (t₀ + δ)),
        ∀ z ∈ riemannianClosedBallOf (K.lim.metric t₀) p R,
          ∀ v : TangentSpace (𝓡 K.lim.dim) z,
            (K.lim.metric t).inner z v v ≤ 2 * (K.lim.metric t₀).inner z v v := by
  have hcmp := K.lim.isRicciFlowOn.eventually_inner_comparison ht₀ hB
    (by norm_num : (1 : ℝ) < 2)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (isOpen_interior.mem_nhds ht₀) hcmp)
  have hwindow : Icc (t₀ - δ / 2) (t₀ + δ / 2) ⊆ interior K.lim.times := by
    intro t ht
    apply (hδsub ?_).1
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have htime (t : Icc (t₀ - δ / 2) (t₀ + δ / 2)) :
      ∀ z ∈ riemannianClosedBallOf (K.lim.metric t₀) p R,
        ∀ v : TangentSpace (𝓡 K.lim.dim) z,
          (K.lim.metric t).inner z v v ≤ 2 * (K.lim.metric t₀).inner z v v := by
    have hmem : (t : ℝ) ∈ Metric.ball t₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [t.2.1, t.2.2]
    exact fun z hz v => ((hδsub hmem).2 z hz v).2
  exact ⟨δ / 2, half_pos hδ, hwindow, htime⟩

/-- **A symmetric local distance bound in a convergence chart**: near an interior chart point
`p`, for all late stages and times of a closed window, the stage slice distance of two points
near `p` is at most twice their limit distance at `t₀` (the buffered-ball form of
`ConvergenceChart.exists_local_eventually_edist_le`). -/
theorem exists_local_eventually_edist_le_pair
    (K : ConvergenceChart P C J) {t₀ : ℝ} (ht₀ : t₀ ∈ interior K.lim.times)
    (p : K.lim.Carrier) :
    ∃ r : ℝ, 0 < r ∧ ∃ δ : ℝ, 0 < δ ∧ Icc (t₀ - δ) (t₀ + δ) ⊆ interior K.lim.times ∧
      ∀ᶠ k in atTop, ∃ hw : Icc (t₀ - δ) (t₀ + δ) ⊆ (K.chart k).openTimes,
        ∀ (t : Icc (t₀ - δ) (t₀ + δ)) (a b : K.lim.Carrier),
          riemannianEDistOf (K.lim.metric t₀) p a < ENNReal.ofReal r →
          riemannianEDistOf (K.lim.metric t₀) p b < ENNReal.ofReal r →
          edist ((K.chart k).slice ⟨t, (hw t.2).1⟩ (K.toCarrier k a))
            ((K.chart k).slice ⟨t, (hw t.2).1⟩ (K.toCarrier k b)) ≤
            ENNReal.ofReal 2 * riemannianEDistOf (K.lim.metric t₀) a b := by
  let : Nonempty K.lim.Carrier := ⟨p⟩
  obtain ⟨R, hR, hB, _⟩ :=
    exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds
      (K.lim.metric t₀) p univ_mem
  obtain ⟨δ, hδ, hwindow, htime⟩ := local_time_comparison' K ht₀ p hB
  refine ⟨R / 4, by positivity, δ, hδ, hwindow, ?_⟩
  filter_upwards [K.metric_tendsto _ hB (t₀ - δ) (t₀ + δ)
    (fun t ht => interior_subset (hwindow ht)) 0 (1 / 2) (by norm_num),
    K.eventually_embedding] with k hclose hemb
  have hw : Icc (t₀ - δ) (t₀ + δ) ⊆ (K.chart k).openTimes := by
    intro t ht
    have hlim := hwindow ht
    exact ⟨hemb.1 (interior_subset hlim), mem_nhdsWithin_of_mem_nhds
      (mem_of_superset (mem_interior_iff_mem_nhds.mp hlim) hemb.1)⟩
  refine ⟨hw, ?_⟩
  intro t a b ha hb
  obtain ⟨hdiff, hclose⟩ := hclose
  let Φ := partialDiffeomorphOfInjOnOpen (K.toCarrier k) isOpen_univ
    (hdiff.isLocalDiffeomorphOn _) hemb.2.1.injOn
  have hup : ∀ z ∈ riemannianClosedBallOf (K.lim.metric t₀) p R,
      ∀ v : TangentSpace (𝓡 K.lim.dim) z,
        ((K.chart k).metric t).inner (K.toCarrier k z)
          (mfderiv (𝓡 K.lim.dim) (𝓡 (K.chart k).dim) (K.toCarrier k) z v)
          (mfderiv (𝓡 K.lim.dim) (𝓡 (K.chart k).dim) (K.toCarrier k) z v) ≤
            2 ^ 2 * (K.lim.metric t₀).inner z v v := by
    intro z hz v
    have hh := (inner_comparison_of_metricDerivNormSupOn_lt hB (by norm_num : (1 : ℝ) < 2)
      (lt_of_lt_of_le (hclose (t : ℝ) t.2) (by norm_num)) hz v).2
    rw [localPullMetric_inner] at hh
    simpa only [pow_two, mul_assoc] using hh.trans
      (mul_le_mul_of_nonneg_left (htime t z hz v) (by norm_num : (0 : ℝ) ≤ 2))
  have hd := PDE.RicciFlow.Perelman.KappaSolutions.edistOf_map_le_of_metric_upper_on_buffered_ball
    (K.lim.metric t₀) ((K.chart k).metric (t : ℝ)) Φ p a b (R := R) (r := R / 4) (L := 2)
    (by positivity) (by linarith) (by norm_num) (fun _ _ => mem_univ _) hup ha.le hb.le
  exact ((K.chart k).edist_slice_le_riemannianEDistOf ⟨(t : ℝ), (hw t.2).1⟩
    (K.toCarrier k a) (K.toCarrier k b)).trans hd

/-- Near an interior chart point, stage slices of nearby chart points are eventually close
(copy of the private `chart_spatial_proximity'` of `NoncollapsedRFLimitTdrrmUnique`). -/
private theorem chart_spatial_proximity'' (K : ConvergenceChart P C J) {t₀ : ℝ}
    (ht₀ : t₀ ∈ interior K.lim.times)
    (p : K.lim.Carrier) {q : ℕ → K.lim.Carrier} {t : ℕ → ℝ}
    (hq : Tendsto q atTop (𝓝 p)) (ht : Tendsto t atTop (𝓝 t₀)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ hk : t k ∈ (K.chart k).times,
      edist ((K.chart k).slice ⟨t k, hk⟩ (K.toCarrier k p))
        ((K.chart k).slice ⟨t k, hk⟩ (K.toCarrier k (q k))) < ENNReal.ofReal ε := by
  obtain ⟨R, hR, _, δ, hδ, _, hb⟩ := K.exists_local_eventually_edist_le ht₀ p
  have htime : ∀ᶠ k in atTop, t k ∈ Icc (t₀ - δ) (t₀ + δ) :=
    ht.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have hqR := hq.eventually (RicciFlow.Geometry.eventually_riemannianEDistOf_lt (K.lim.metric t₀) p
    (ENNReal.ofReal_pos.mpr hR))
  have hqε := hq.eventually (RicciFlow.Geometry.eventually_riemannianEDistOf_lt (K.lim.metric t₀) p
    (ENNReal.ofReal_pos.mpr (half_pos hε)))
  filter_upwards [hb, htime, hqR, hqε] with k hbk htk hRk hεk hk
  obtain ⟨hw, hh⟩ := hbk
  calc
    _ ≤ ENNReal.ofReal 2 * riemannianEDistOf (K.lim.metric t₀) p (q k) :=
      hh ⟨t k, htk⟩ (q k) hRk
    _ < ENNReal.ofReal 2 * ENNReal.ofReal (ε / 2) := by
      simpa only [mul_comm] using ENNReal.mul_lt_mul_left
        (by norm_num : ENNReal.ofReal (2 : ℝ) ≠ 0) ENNReal.ofReal_ne_top hεk
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring

end PairDistance

/-- Equal chart points at one time have equal slices. -/
theorem slice_eq_of_toSpaceTime_eq {I : Set ℝ} {F : MetricFlow I} (φ ψ : F.RegularChart)
    {t : ℝ} (hφ : t ∈ φ.times) (hψ : t ∈ ψ.times) {y : φ.Carrier} {z : ψ.Carrier}
    (h : φ.toSpaceTime (y, ⟨t, hφ⟩) = ψ.toSpaceTime (z, ⟨t, hψ⟩)) :
    φ.slice ⟨t, hφ⟩ y = ψ.slice ⟨t, hψ⟩ z := by
  simp only [RegularChart.toSpaceTime, SpaceTime.mk.injEq, heq_eq_eq, true_and] at h
  exact h

/-- Interior times are open times. -/
theorem mem_openTimes_of_mem_interior {I : Set ℝ} {F : MetricFlow I} (φ : F.RegularChart)
    {t : ℝ} (h : t ∈ interior φ.times) : t ∈ φ.openTimes :=
  ⟨interior_subset h, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp h)⟩

/-- **The spatial and temporal modulus at a point of `ℛ*(κ)`** (l.4836–4846). For `δ > 0` there
is a neighbourhood `U` of `x` such that every `q ∈ U` has time within `δ` of that of `x` and, for
every family `zs` converging to `q` along `κ`, eventually the row distance from `ys_k` to `zs_k`
at the time of `ys_k` is `< δ`. -/
theorem tdrrm_spatial_modulus {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial)
    {κ : ℕ → ℕ} (hκ : StrictMono κ) {x : L.flow.SpaceTime}
    (hx : x ∈ L.tdrrmSmoothSet hS hIn κ)
    (ys : ∀ k, (pairFamily L.toSmoothSeq Tinf L.limit (some (κ k))).flow.SpaceTime)
    (hys : L.TdrrmConverges κ x ys) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U ∈ 𝓝 x, ∀ q ∈ U, |(q.time : ℝ) - x.time| < δ ∧
      ∀ zs : ∀ k, (pairFamily L.toSmoothSeq Tinf L.limit (some (κ k))).flow.SpaceTime,
      L.TdrrmConverges κ q zs →
      ∀ᶠ k in atTop, riemannianEDistOf (L.g (κ k) (ys k).time)
        (L.rowPoint (κ k) (ys k)) (L.rowPoint (κ k) (zs k)) < ENNReal.ofReal δ := by
  classical
  have hS' := hS.comp_strictMono hκ
  have htL : (x.time : ℝ) ∈ limitTimes Tinf := L.limit.subset x.time.2
  obtain ⟨W, hW, hcharts⟩ := uniformChartAt_of_export
    (P := fun o => pairFamily L.toSmoothSeq Tinf L.limit (o.map κ))
    (C := L.C.reindex (Option.map κ)) (J := ∅) _ _ _
    (lemma923_chart_uniform_bounded hS' _ _ _) x hx (limitTimes_exists_gt htL)
  have hTI : L.flow.TransitionsTimeIndependent :=
    MetricFlow.transitionsTimeIndependent_of_isHConcentrated
      RicciFlow.Analysis.Heat.localInitialRegularity (L.pairs_isHConcentrated none)
  -- the reference chart `K₀` and the neighbourhood `U`
  obtain ⟨ns₀, hns₀, K₀, hcover₀, hbelow₀⟩ := hcharts id strictMono_id
  obtain ⟨⟨p₀, ⟨t₀, ht₀K⟩⟩, hpt₀⟩ := hcover₀ (mem_of_mem_nhds hW)
  have ht₀x : t₀ = x.time := congrArg (fun z : L.flow.SpaceTime => (z.time : ℝ)) hpt₀
  have hint₀ : t₀ ∈ interior K₀.lim.times := by
    obtain ⟨s, hs, hts⟩ := hbelow₀ (K₀.lim.toSpaceTime (p₀, ⟨t₀, ht₀K⟩)) ⟨_, rfl⟩
    exact K₀.mem_interior_times (hS'.comp_strictMono (strictMono_id.comp hns₀)) p₀ ht₀K
      (L.fullyDefined hs) hts
  obtain ⟨ε₁, hε₁, hε₁sub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hint₀)
  have hWx : W ∈ 𝓝 (K₀.lim.toSpaceTime (p₀, ⟨t₀, ht₀K⟩)) := by rw [hpt₀]; exact hW
  have hpre : K₀.lim.toSpaceTime ⁻¹' W ∈ 𝓝 (p₀, (⟨t₀, ht₀K⟩ : K₀.lim.times)) :=
    K₀.lim.isOpenEmbedding_toSpaceTime.continuous.continuousAt.preimage_mem_nhds hWx
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp hpre
  obtain ⟨r₀, hr₀, hr₀u⟩ :=
    Geometry.Metric.exists_pos_riemannianClosedBallOf_subset_of_mem_nhds
      (K₀.lim.metric t₀) p₀ hu
  obtain ⟨εv, hεv, hεvsub⟩ := Metric.mem_nhds_iff.mp hv
  set r : ℝ := min r₀ (δ / 8) with hr_def
  have hr : 0 < r := lt_min hr₀ (by positivity)
  set δ' : ℝ := min (min εv (ε₁ / 2)) δ with hδ'_def
  have hδ' : 0 < δ' := lt_min (lt_min hεv (half_pos hε₁)) hδ
  have hbox : ∀ (a : K₀.lim.Carrier) (s : K₀.lim.times),
      riemannianEDistOf (K₀.lim.metric t₀) p₀ a < ENNReal.ofReal r → |(s : ℝ) - t₀| < εv →
      K₀.lim.toSpaceTime (a, s) ∈ W := by
    intro a s ha hs
    apply huv
    refine ⟨hr₀u (ha.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))).le, hεvsub ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    exact hs
  have hopen₀ : ∀ s : ℝ, |s - t₀| < ε₁ / 2 → s ∈ K₀.lim.openTimes := by
    intro s hs
    apply mem_openTimes_of_mem_interior
    apply hε₁sub
    rw [Metric.mem_ball, Real.dist_eq]
    linarith
  refine ⟨K₀.lim.toSpaceTime '' ({a | riemannianEDistOf (K₀.lim.metric t₀) p₀ a <
    ENNReal.ofReal r} ×ˢ {s : K₀.lim.times | |(s : ℝ) - t₀| < δ'}), ?_, ?_⟩
  · rw [← hpt₀]
    refine K₀.lim.isOpenEmbedding_toSpaceTime.isOpenMap.image_mem_nhds (prod_mem_nhds
      (RicciFlow.Geometry.eventually_riemannianEDistOf_lt _ p₀ (ENNReal.ofReal_pos.mpr hr)) ?_)
    exact (isOpen_lt (continuous_abs.comp (continuous_subtype_val.sub continuous_const))
      continuous_const).mem_nhds (by simpa using hδ')
  rintro q ⟨⟨p', s'⟩, ⟨hp', hs'⟩, rfl⟩
  have hs'δ : |(s' : ℝ) - t₀| < δ' := hs'
  refine ⟨?_, fun zs hzs => ?_⟩
  · change |(s' : ℝ) - x.time| < δ
    rw [← ht₀x]
    exact hs'δ.trans_le (min_le_right _ _)
  have hseg : ∀ s ∈ Icc (min (s' : ℝ) t₀) (max (s' : ℝ) t₀), |s - t₀| ≤ |(s' : ℝ) - t₀| := by
    intro s hs
    have h3 := neg_abs_le ((s' : ℝ) - t₀)
    have h4 := le_abs_self ((s' : ℝ) - t₀)
    rcases le_total (s' : ℝ) t₀ with h | h
    · rw [min_eq_left h, max_eq_right h] at hs
      rw [abs_le]
      constructor <;> linarith [hs.1, hs.2]
    · rw [min_eq_right h, max_eq_left h] at hs
      rw [abs_le]
      constructor <;> linarith [hs.1, hs.2]
  have hφwin : Icc (min (s' : ℝ) t₀) (max (s' : ℝ) t₀) ⊆ K₀.lim.openTimes := fun s hs =>
    hopen₀ s ((hseg s hs).trans_lt (hs'δ.trans_le ((min_le_left _ _).trans (min_le_right _ _))))
  have hWseg : ∀ s (hs : s ∈ Icc (min (s' : ℝ) t₀) (max (s' : ℝ) t₀)),
      K₀.lim.toSpaceTime (p', ⟨s, (hφwin hs).1⟩) ∈ W := fun s hs =>
    hbox p' _ hp' ((hseg s hs).trans_lt (hs'δ.trans_le ((min_le_left _ _).trans
      (min_le_left _ _))))
  apply eventually_of_forall_subseq
  intro σ hσ
  obtain ⟨ns, hns, K, hWK, hbelowK⟩ := hcharts σ hσ
  have hm : StrictMono (σ ∘ ns) := hσ.comp hns
  refine ⟨ns, hns, ?_⟩
  have hintK : ∀ z : K.lim.Carrier × K.lim.times, (z.2 : ℝ) ∈ interior K.lim.times := by
    intro z
    obtain ⟨s, hs, hts⟩ := hbelowK (K.lim.toSpaceTime z) ⟨z, rfl⟩
    exact K.mem_interior_times (hS'.comp_strictMono hm) z.1 z.2.2 (L.fullyDefined hs) hts
  have hintKW : ∀ w ∈ W, (w.time : ℝ) ∈ interior K.lim.times := by
    intro w hw
    obtain ⟨z, hz⟩ := hWK hw
    rw [← hz]
    exact hintK z
  obtain ⟨⟨p, ⟨tx, htxK⟩⟩, hpx⟩ := hWK (mem_of_mem_nhds hW)
  have htx : tx = t₀ :=
    (congrArg (fun z : L.flow.SpaceTime => (z.time : ℝ)) hpx).trans ht₀x.symm
  subst tx
  have hintKt₀ : t₀ ∈ interior K.lim.times := hintK (p, ⟨t₀, htxK⟩)
  have hψwin : Icc (min (s' : ℝ) t₀) (max (s' : ℝ) t₀) ⊆ K.lim.openTimes := fun s hs =>
    mem_openTimes_of_mem_interior _ (hintKW _ (hWseg s hs))
  have hseg_s' : (s' : ℝ) ∈ Icc (min (s' : ℝ) t₀) (max (s' : ℝ) t₀) :=
    ⟨min_le_left _ _, le_max_left _ _⟩
  have hseg_t₀ : t₀ ∈ Icc (min (s' : ℝ) t₀) (max (s' : ℝ) t₀) :=
    ⟨min_le_right _ _, le_max_right _ _⟩
  obtain ⟨b, hb⟩ := exists_worldline_of_transitionsTimeIndependent hTI K₀.lim K.lim p'
    min_le_max hφwin hψwin fun s hs => hWK (hWseg s hs)
  have hq : K₀.lim.toSpaceTime (p', s') = K.lim.toSpaceTime (b, ⟨s', (hψwin hseg_s').1⟩) :=
    hb s' hseg_s'
  have hbt₀ : K₀.lim.toSpaceTime (p', ⟨t₀, ht₀K⟩) = K.lim.toSpaceTime (b, ⟨t₀, htxK⟩) :=
    hb t₀ hseg_t₀
  -- the converging families in the chart `K`
  have hyκ := (pointConvergesWithin_congr (C := (L.C.reindex (Option.map κ)).reindex
    (Option.map (σ ∘ ns))) (extend_comp (P := fun o => pairFamily L.toSmoothSeq Tinf L.limit
      (o.map κ)) (σ ∘ ns) x ys) ∅).mp (hys.comp_strictMono hm)
  have hzκ := (pointConvergesWithin_congr (C := (L.C.reindex (Option.map κ)).reindex
    (Option.map (σ ∘ ns))) (extend_comp (P := fun o => pairFamily L.toSmoothSeq Tinf L.limit
      (o.map κ)) (σ ∘ ns) _ zs) ∅).mp (hzs.comp_strictMono hm)
  rw [← hpx] at hyκ
  rw [hq] at hzκ
  obtain ⟨qy, hey, hqy⟩ := (K.convergesIff_self p ⟨t₀, htxK⟩ _).mp hyκ
  obtain ⟨qz, hez, hqz⟩ := (K.convergesIff_self b ⟨s', (hψwin hseg_s').1⟩ _).mp hzκ
  set τ : ℕ → ℝ := fun k => (qy k).2 with hτ_def
  have hτ : Tendsto τ atTop (𝓝 t₀) := (continuous_snd.tendsto (p, t₀)).comp hqy
  -- the path in `K₀` and its points in `K`
  obtain ⟨γ, hγ0, hγ1, hγs, hγl⟩ := exists_lt_of_edistOf_lt (K₀.lim.metric t₀) hp'
  have hstay : ∀ s ∈ Icc (0 : ℝ) 1,
      riemannianEDistOf (K₀.lim.metric t₀) p₀ (γ s) < ENNReal.ofReal r := by
    intro s hs
    have h := edistOf_le_metricPathELength (K₀.lim.metric t₀) hs.1
      (hγs.mono (Icc_subset_Icc le_rfl hs.2))
    rw [hγ0] at h
    exact (h.trans (metricPathELength_mono _ γ le_rfl hs.2)).trans_lt hγl
  let cl : ℝ → ℝ := fun s => max 0 (min 1 s)
  have hcl : ∀ s, cl s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcl_eq : ∀ s ∈ Icc (0 : ℝ) 1, cl s = s := fun s hs => by
    simp only [cl, min_eq_right hs.2, max_eq_right hs.1]
  let gg : ℝ → K₀.lim.Carrier := fun s => γ (cl s)
  have hggc : Continuous gg :=
    hγs.continuousOn.comp_continuous (by fun_prop) hcl
  have hspec : ∀ s : ℝ, ∃ c : K.lim.Carrier,
      K.lim.toSpaceTime (c, ⟨t₀, htxK⟩) = K₀.lim.toSpaceTime (gg s, ⟨t₀, ht₀K⟩) := by
    intro s
    obtain ⟨⟨c, t⟩, hct⟩ := hWK (hbox (gg s) ⟨t₀, ht₀K⟩ (hstay _ (hcl s)) (by simpa using hεv))
    have ht : t = ⟨t₀, htxK⟩ :=
      Subtype.ext (congrArg (fun z : L.flow.SpaceTime => (z.time : ℝ)) hct)
    exact ⟨c, ht ▸ hct⟩
  choose a ha using hspec
  have hacont : Continuous a := by
    have h1 : Continuous (fun s => (a s, (⟨t₀, htxK⟩ : K.lim.times))) := by
      rw [K.lim.isOpenEmbedding_toSpaceTime.isInducing.continuous_iff]
      have : (K.lim.toSpaceTime ∘ fun s => (a s, (⟨t₀, htxK⟩ : K.lim.times))) =
          fun s => K₀.lim.toSpaceTime (gg s, ⟨t₀, ht₀K⟩) := funext ha
      rw [this]
      exact K₀.lim.isOpenEmbedding_toSpaceTime.continuous.comp (hggc.prodMk continuous_const)
    exact continuous_fst.comp h1
  have hgg0 : gg 0 = p₀ := by
    rw [show gg 0 = γ 0 from congrArg γ (hcl_eq 0 ⟨le_rfl, zero_le_one⟩), hγ0]
  have hgg1 : gg 1 = p' := by
    rw [show gg 1 = γ 1 from congrArg γ (hcl_eq 1 ⟨zero_le_one, le_rfl⟩), hγ1]
  have ha0 : a 0 = p := by
    have h : K.lim.toSpaceTime (a 0, ⟨t₀, htxK⟩) = K.lim.toSpaceTime (p, ⟨t₀, htxK⟩) :=
      (ha 0).trans (by rw [hgg0]; exact hpt₀.trans hpx.symm)
    exact congrArg Prod.fst (K.lim.injective_toSpaceTime h)
  have ha1 : a 1 = b := by
    have h : K.lim.toSpaceTime (a 1, ⟨t₀, htxK⟩) = K.lim.toSpaceTime (b, ⟨t₀, htxK⟩) :=
      (ha 1).trans (by rw [hgg1]; exact hbt₀)
    exact congrArg Prod.fst (K.lim.injective_toSpaceTime h)
  -- the chain estimate at time `t₀`
  let i : ℕ → ℕ := fun k => κ ((σ ∘ ns) k)
  let D : ℕ → ℝ → ℝ → ℝ≥0∞ := fun k s₁ s₂ =>
    if h : t₀ ∈ (K.chart k).times then
      riemannianEDistOf (L.g (i k) (τ k))
        (L.rowPoint (i k) ((K.chart k).toSpaceTime (K.toCarrier k (a s₁), ⟨t₀, h⟩)))
        (L.rowPoint (i k) ((K.chart k).toSpaceTime (K.toCarrier k (a s₂), ⟨t₀, h⟩)))
    else 0
  have hDdef : ∀ k s₁ s₂ (h : t₀ ∈ (K.chart k).times), D k s₁ s₂ =
      riemannianEDistOf (L.g (i k) (τ k))
        (L.rowPoint (i k) ((K.chart k).toSpaceTime (K.toCarrier k (a s₁), ⟨t₀, h⟩)))
        (L.rowPoint (i k) ((K.chart k).toSpaceTime (K.toCarrier k (a s₂), ⟨t₀, h⟩))) :=
    fun k s₁ s₂ h => by simp only [D, h, ↓reduceDIte]
  let ℓ : ℝ → ℝ → ℝ≥0∞ := fun s₁ s₂ =>
    metricPathELength (I := 𝓡 K₀.lim.dim) (K₀.lim.metric t₀) γ s₁ s₂
  have hchain : ∀ᶠ k in atTop, D k 0 1 ≤ 2 * ℓ 0 1 := by
    refine eventually_le_of_local_chain (fun k a₁ a₂ a₃ => ?_)
      (fun a₁ a₂ a₃ _ h₁ h₂ _ => metricPathELength_add' _ γ h₁ h₂) ?_
    · by_cases h : t₀ ∈ (K.chart k).times
      · rw [hDdef k a₁ a₃ h, hDdef k a₁ a₂ h, hDdef k a₂ a₃ h]
        exact riemannianEDistOf_triangle _ _ _ _
      · simp [D, h]
    intro s hs
    obtain ⟨rc, hrc, δc, hδc, hwinc, hevc⟩ := exists_local_eventually_edist_le_pair K hintKt₀
      (a s)
    obtain ⟨UK, hUK, hisoK⟩ := K.lim.localIsometry ⟨t₀, htxK⟩ (a s)
    obtain ⟨U₀, hU₀, hiso₀⟩ := K₀.lim.localIsometry ⟨t₀, ht₀K⟩ (gg s)
    have hballc := RicciFlow.Geometry.eventually_riemannianEDistOf_lt (K.lim.metric t₀) (a s)
      (ENNReal.ofReal_pos.mpr hrc)
    refine ⟨a ⁻¹' (UK ∩ {z | riemannianEDistOf (K.lim.metric t₀) (a s) z < ENNReal.ofReal rc})
      ∩ gg ⁻¹' U₀, inter_mem (hacont.continuousAt.preimage_mem_nhds (inter_mem hUK hballc))
      (hggc.continuousAt.preimage_mem_nhds hU₀), ?_⟩
    have ht₀w : t₀ ∈ Icc (t₀ - δc) (t₀ + δc) := ⟨by linarith, by linarith⟩
    filter_upwards [hevc, hτ.eventually (Icc_mem_nhds (by linarith) (by linarith) :
      Icc (t₀ - δc) (t₀ + δc) ∈ 𝓝 t₀)] with k hk hτk
    obtain ⟨hw, hbd⟩ := hk
    intro s₁ hs₁ s₂ hs₂ hs₁I hs₂I hs₁₂
    have hdt : t₀ ∈ (K.chart k).times := (hw ht₀w).1
    rw [hDdef k s₁ s₂ hdt]
    have e1 : L.rowPoint (i k) ((K.chart k).toSpaceTime (K.toCarrier k (a s₁), ⟨t₀, hdt⟩)) =
        L.rowPoint (i k) ((K.chart k).toSpaceTime (K.toCarrier k (a s₁), ⟨τ k, (hw hτk).1⟩)) :=
      L.row_chart_worldline (i k) (K.chart k) hw (K.toCarrier k (a s₁)) ⟨t₀, ht₀w⟩ ⟨τ k, hτk⟩
    have e2 : L.rowPoint (i k) ((K.chart k).toSpaceTime (K.toCarrier k (a s₂), ⟨t₀, hdt⟩)) =
        L.rowPoint (i k) ((K.chart k).toSpaceTime (K.toCarrier k (a s₂), ⟨τ k, (hw hτk).1⟩)) :=
      L.row_chart_worldline (i k) (K.chart k) hw (K.toCarrier k (a s₂)) ⟨t₀, ht₀w⟩ ⟨τ k, hτk⟩
    rw [e1, e2]
    have h1 := hbd ⟨τ k, hτk⟩ (a s₁) (a s₂) hs₁.1.2 hs₂.1.2
    have hK : riemannianEDistOf (K.lim.metric t₀) (a s₁) (a s₂) =
        edist (K₀.lim.slice ⟨t₀, ht₀K⟩ (gg s₁)) (K₀.lim.slice ⟨t₀, ht₀K⟩ (gg s₂)) := by
      rw [← slice_eq_of_toSpaceTime_eq _ _ htxK ht₀K (ha s₁),
        ← slice_eq_of_toSpaceTime_eq _ _ htxK ht₀K (ha s₂)]
      exact (hisoK _ hs₁.1.1 _ hs₂.1.1).symm
    have h₀ : edist (K₀.lim.slice ⟨t₀, ht₀K⟩ (gg s₁)) (K₀.lim.slice ⟨t₀, ht₀K⟩ (gg s₂)) ≤
        ℓ s₁ s₂ := by
      rw [hiso₀ _ hs₁.2 _ hs₂.2]
      have h := edistOf_le_metricPathELength (K₀.lim.metric t₀) hs₁₂
        (hγs.mono (Icc_subset_Icc hs₁I.1 hs₂I.2))
      simpa only [gg, hcl_eq s₁ hs₁I, hcl_eq s₂ hs₂I] using h
    calc _ = edist ((K.chart k).slice ⟨τ k, (hw hτk).1⟩ (K.toCarrier k (a s₁)))
          ((K.chart k).slice ⟨τ k, (hw hτk).1⟩ (K.toCarrier k (a s₂))) := rfl
      _ ≤ ENNReal.ofReal 2 * riemannianEDistOf (K.lim.metric t₀) (a s₁) (a s₂) := h1
      _ ≤ 2 * ℓ s₁ s₂ := by
        rw [hK, ENNReal.ofReal_ofNat]
        exact mul_le_mul' le_rfl h₀
  -- a common window for the row worldlines
  have hlo : min (s' : ℝ) t₀ ∈ interior K.lim.times :=
    hintKW _ (hWseg _ ⟨le_rfl, min_le_max⟩)
  have hhi : max (s' : ℝ) t₀ ∈ interior K.lim.times :=
    hintKW _ (hWseg _ ⟨min_le_max, le_rfl⟩)
  obtain ⟨η₁, hη₁, hη₁s⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hlo)
  obtain ⟨η₂, hη₂, hη₂s⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hhi)
  have hm₁ := min_le_left η₁ η₂
  have hm₂ := min_le_right η₁ η₂
  have hmpos : 0 < min η₁ η₂ := lt_min hη₁ hη₂
  set η : ℝ := min η₁ η₂ / 2 with hη_def
  have hA : min (s' : ℝ) t₀ - η ∈ interior K.lim.times := hη₁s (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith)
  have hB : max (s' : ℝ) t₀ + η ∈ interior K.lim.times := hη₂s (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith)
  have hwin : Icc (min (s' : ℝ) t₀ - η) (max (s' : ℝ) t₀ + η) ⊆ interior K.lim.times :=
    K.lim.ordConnected_times.interior.out hA hB
  have hstage : ∀ᶠ k in atTop,
      Icc (min (s' : ℝ) t₀ - η) (max (s' : ℝ) t₀ + η) ⊆ (K.chart k).openTimes := by
    filter_upwards [K.eventually_embedding] with k hk z hz
    have hzlim := hwin hz
    exact ⟨hk.1 (interior_subset hzlim), mem_nhdsWithin_of_mem_nhds
      (mem_of_superset (mem_interior_iff_mem_nhds.mp hzlim) hk.1)⟩
  have hlo₁ := min_le_left (s' : ℝ) t₀
  have hlo₂ := min_le_right (s' : ℝ) t₀
  have hhi₁ := le_max_left (s' : ℝ) t₀
  have hhi₂ := le_max_right (s' : ℝ) t₀
  have ht₀win : t₀ ∈ Icc (min (s' : ℝ) t₀ - η) (max (s' : ℝ) t₀ + η) :=
    ⟨by linarith, by linarith⟩
  have hτw : ∀ᶠ k in atTop, τ k ∈ Icc (min (s' : ℝ) t₀ - η) (max (s' : ℝ) t₀ + η) :=
    hτ.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have hzw : ∀ᶠ k in atTop, (qz k).2 ∈ Icc (min (s' : ℝ) t₀ - η) (max (s' : ℝ) t₀ + η) :=
    ((continuous_snd.tendsto (b, (s' : ℝ))).comp hqz).eventually
      (Icc_mem_nhds (by linarith) (by linarith))
  have hpy := chart_spatial_proximity'' K hintKt₀ p
    ((continuous_fst.tendsto (p, t₀)).comp hqy) hτ (by positivity : 0 < δ / 4)
  have hpz := chart_spatial_proximity'' K hintKt₀ b
    ((continuous_fst.tendsto (b, (s' : ℝ))).comp hqz) hτ (by positivity : 0 < δ / 4)
  have hmid : 2 * ℓ 0 1 < ENNReal.ofReal (δ / 4) := by
    have h1 : 2 * ℓ 0 1 < 2 * ENNReal.ofReal r := by
      rw [mul_comm 2 (ℓ 0 1), mul_comm 2 (ENNReal.ofReal r)]
      exact ENNReal.mul_lt_mul_left (by norm_num) (by norm_num) hγl
    refine h1.trans_le ?_
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    have : r ≤ δ / 8 := min_le_right _ _
    linarith
  filter_upwards [hchain, hey, hez, hstage, hτw, hzw, hpy, hpz] with
    k hD hyk hzk hsk hτk hzk' hpyk hpzk
  obtain ⟨hky, -, hyeq⟩ := hyk
  obtain ⟨hkz, -, hzeq⟩ := hzk
  change riemannianEDistOf (L.g (i k) (ys ((σ ∘ ns) k)).time)
    (L.rowPoint (i k) (ys ((σ ∘ ns) k))) (L.rowPoint (i k) (zs ((σ ∘ ns) k))) <
      ENNReal.ofReal δ
  rw [← hyeq, ← hzeq]
  have hwz : L.rowPoint (i k) ((K.chart k).toSpaceTime (K.toCarrier k (qz k).1,
        ⟨(qz k).2, hkz⟩)) =
      L.rowPoint (i k) ((K.chart k).toSpaceTime (K.toCarrier k (qz k).1,
        ⟨τ k, (hsk hτk).1⟩)) :=
    L.row_chart_worldline (i k) (K.chart k) hsk _ ⟨(qz k).2, hzk'⟩ ⟨τ k, hτk⟩
  have hwp : L.rowPoint (i k) ((K.chart k).toSpaceTime (K.toCarrier k p, ⟨τ k, (hsk hτk).1⟩)) =
      L.rowPoint (i k) ((K.chart k).toSpaceTime (K.toCarrier k p, ⟨t₀, (hsk ht₀win).1⟩)) :=
    L.row_chart_worldline (i k) (K.chart k) hsk _ ⟨τ k, hτk⟩ ⟨t₀, ht₀win⟩
  have hwb : L.rowPoint (i k) ((K.chart k).toSpaceTime (K.toCarrier k b, ⟨τ k, (hsk hτk).1⟩)) =
      L.rowPoint (i k) ((K.chart k).toSpaceTime (K.toCarrier k b, ⟨t₀, (hsk ht₀win).1⟩)) :=
    L.row_chart_worldline (i k) (K.chart k) hsk _ ⟨τ k, hτk⟩ ⟨t₀, ht₀win⟩
  have hD' := hD
  rw [hDdef k 0 1 (hsk ht₀win).1, ha0, ha1, ← hwp, ← hwb] at hD'
  have hYP : riemannianEDistOf (L.g (i k) (τ k))
      (L.rowPoint (i k) ((K.chart k).toSpaceTime (K.toCarrier k (qy k).1, ⟨τ k, hky⟩)))
      (L.rowPoint (i k) ((K.chart k).toSpaceTime (K.toCarrier k p, ⟨τ k, (hsk hτk).1⟩))) <
      ENNReal.ofReal (δ / 4) := by
    rw [riemannianEDistOf_comm]
    exact hpyk hky
  have hBZ : riemannianEDistOf (L.g (i k) (τ k))
      (L.rowPoint (i k) ((K.chart k).toSpaceTime (K.toCarrier k b, ⟨τ k, (hsk hτk).1⟩)))
      (L.rowPoint (i k) ((K.chart k).toSpaceTime (K.toCarrier k (qz k).1,
        ⟨τ k, (hsk hτk).1⟩))) < ENNReal.ofReal (δ / 4) :=
    hpzk (hsk hτk).1
  rw [hwz]
  calc _ ≤ _ := riemannianEDistOf_triangle _ _
        (L.rowPoint (i k) ((K.chart k).toSpaceTime (K.toCarrier k p, ⟨τ k, (hsk hτk).1⟩))) _
    _ ≤ _ := add_le_add le_rfl (riemannianEDistOf_triangle _ _
        (L.rowPoint (i k) ((K.chart k).toSpaceTime (K.toCarrier k b, ⟨τ k, (hsk hτk).1⟩))) _)
    _ < ENNReal.ofReal (δ / 4) + (ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 4)) :=
        ENNReal.add_lt_add hYP (ENNReal.add_lt_add (hD'.trans_lt hmid) hBZ)
    _ ≤ ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        linarith

/-- One direction of the radius bound, from the spatial and temporal modulus. -/
private theorem radius_le_of_close {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (i : ℕ)
    (y z : (pairFamily L.toSmoothSeq Tinf L.limit (some i)).flow.SpaceTime) {e : ℝ}
    (he : 0 < e) (hd : riemannianEDistOf (L.g i y.time) (L.rowPoint i y) (L.rowPoint i z) <
      ENNReal.ofReal (e / 2))
    (ht : 2 * ((n : ℝ) ^ 2 + 1) * |(z.time : ℝ) - y.time| ≤ (e / 2) ^ 2) :
    L.rowRadius i y ≤ L.rowRadius i z + ENNReal.ofReal e ∧
      L.rowRadius i z ≤ L.rowRadius i y + ENNReal.ofReal e := by
  have hy : (y.time : ℝ) ∈ (L.rowTimeInterval i).carrier := (L.pairs (some i)).subset y.time.2
  have hz : (z.time : ℝ) ∈ (L.rowTimeInterval i).carrier := (L.pairs (some i)).subset z.time.2
  have hsq : ∀ a b : ℝ, |a - b| = |(z.time : ℝ) - y.time| →
      ENNReal.ofReal (Real.sqrt (2 * ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) ^ 2 + 1) *
        |a - b|)) ≤ ENNReal.ofReal (e / 2) := by
    intro a b hab
    rw [finrank_euclideanSpace_fin, hab]
    apply ENNReal.ofReal_le_ofReal
    calc Real.sqrt (2 * ((n : ℝ) ^ 2 + 1) * |(z.time : ℝ) - y.time|)
        ≤ Real.sqrt ((e / 2) ^ 2) := Real.sqrt_le_sqrt ht
      _ = e / 2 := Real.sqrt_sq (by linarith)
  have hsum : ENNReal.ofReal (e / 2) + ENNReal.ofReal (e / 2) = ENNReal.ofReal e := by
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1
    ring
  have hsol := L.rowSolution_isSolutionOn i
  have hi := limitTimes_ordConnected (L.toSmoothSeq.T i)
  constructor
  · have h1 := curvatureRadius_le_add_riemannianEDistOf (L.rowSolution i) (L.rowPoint i y)
      (L.rowPoint i z) y.time
    have h2 := curvatureRadius_le_add_sqrt_time (L.rowSolution i) hsol hi interior_subset hz hy
      (L.rowPoint i z)
    calc L.rowRadius i y
        ≤ curvatureRadius (L.rowSolution i) (L.rowPoint i z) y.time + ENNReal.ofReal (e / 2) :=
          h1.trans (add_le_add le_rfl hd.le)
      _ ≤ L.rowRadius i z + ENNReal.ofReal (e / 2) + ENNReal.ofReal (e / 2) :=
          add_le_add (h2.trans (add_le_add le_rfl (hsq _ _ rfl))) le_rfl
      _ = L.rowRadius i z + ENNReal.ofReal e := by rw [add_assoc, hsum]
  · have h1 := curvatureRadius_le_add_riemannianEDistOf (L.rowSolution i) (L.rowPoint i z)
      (L.rowPoint i y) y.time
    have h2 := curvatureRadius_le_add_sqrt_time (L.rowSolution i) hsol hi interior_subset hy hz
      (L.rowPoint i z)
    rw [riemannianEDistOf_comm] at h1
    calc L.rowRadius i z
        ≤ curvatureRadius (L.rowSolution i) (L.rowPoint i z) y.time + ENNReal.ofReal (e / 2) :=
          h2.trans (add_le_add le_rfl (hsq _ _ (abs_sub_comm _ _)))
      _ ≤ L.rowRadius i y + ENNReal.ofReal (e / 2) + ENNReal.ofReal (e / 2) :=
          add_le_add (h1.trans (add_le_add le_rfl hd.le)) le_rfl
      _ = L.rowRadius i y + ENNReal.ofReal e := by rw [add_assoc, hsum]

/-- **`NoncollapsedRFLimitTdrrmRadiusModulusStatement`** (l.4836–4846). -/
theorem noncollapsedRFLimitTdrrmRadiusModulus : NoncollapsedRFLimitTdrrmRadiusModulusStatement := by
  intro n _ Y₀ τ₀ Tinf L hS hIn κ hκ x hx ys hys ε hε
  by_cases htop : ε = ⊤
  · refine ⟨univ, univ_mem, fun q _ zs _ => Eventually.of_forall fun k => ?_⟩
    simp [htop]
  set e := ε.toReal with he_def
  have hepos : 0 < e := ENNReal.toReal_pos hε.ne' htop
  have hεe : ε = ENNReal.ofReal e := (ENNReal.ofReal_toReal htop).symm
  set C : ℝ := 2 * ((n : ℝ) ^ 2 + 1) with hC
  have hCpos : 0 < C := by positivity
  set δ : ℝ := min (e / 2) ((e / 2) ^ 2 / C) with hδ_def
  have hδ : 0 < δ := lt_min (half_pos hepos) (by positivity)
  obtain ⟨U, hU, hUb⟩ := tdrrm_spatial_modulus L hS hIn hκ hx ys hys hδ
  refine ⟨U, hU, fun q hq zs hzs => ?_⟩
  obtain ⟨hqt, hev⟩ := hUb q hq
  have hgap : Tendsto (fun k => |((zs k).time : ℝ) - (ys k).time|) atTop
      (𝓝 |(q.time : ℝ) - x.time|) := by
    simpa only [SmoothConvergence.extend] using (hzs.1.sub hys.1).abs
  filter_upwards [hev zs hzs, hgap.eventually (gt_mem_nhds hqt)] with k hk hkt
  have hd : riemannianEDistOf (L.g (κ k) (ys k).time) (L.rowPoint (κ k) (ys k))
      (L.rowPoint (κ k) (zs k)) < ENNReal.ofReal (e / 2) :=
    hk.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have ht : C * |((zs k).time : ℝ) - (ys k).time| ≤ (e / 2) ^ 2 := by
    have h1 : |((zs k).time : ℝ) - (ys k).time| ≤ (e / 2) ^ 2 / C :=
      hkt.le.trans (min_le_right _ _)
    rwa [le_div_iff₀ hCpos, mul_comm] at h1
  rw [hεe]
  exact radius_le_of_close L (κ k) (ys k) (zs k) hepos hd ht

end RicciFlow.Bamler.Structure
