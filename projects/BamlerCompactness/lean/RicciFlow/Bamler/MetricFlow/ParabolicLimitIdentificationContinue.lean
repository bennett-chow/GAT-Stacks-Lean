/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicLimitIdentificationLocal

/-!
# Claim 9.24.1 (a), (b): the continuation argument (lane B4ab, checkpoint B4ab-2)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, §9.4,
Theorem 9.24, Claim 9.24.1 (`Cl_Pp_Pinfty`), TeX `synthflow31-arxiv-2.tex` l.6244–6256. Lane B4ab,
checkpoint B4ab-2: route steps R6–R8 of the B4ab plan.

The proof of the claim (l.6254–6255) identifies the two limits in one step. In the atlas form,
B3 (`ConvergenceChart.local_identification`) identifies only a neighbourhood of a base point whose
images already converge, along a subsequence that depends on the point. The continuation argument
below spreads the convergence from the base point over the whole stage ball `B(y₀, ρ)` at the base
time, along one subsequence. It is a **route, a proof repair** of scout S-924B's plan (which
applied B3 at every point without its base-point hypothesis); it is not a ground, and no statement
changes because of it.

The data are B3's (a second local limit `(Q, g')`, stage charts `chart' k`, injective local
diffeomorphisms `ι' k`, offsets `τ k → τ∞`), so that B4ab-3 instantiates them on a parabolic stage
as R2 does. Write `ψ'_k(y) = chart' k (ι' k y, τ k + σ₀)` and `t₀ = τ∞ + σ₀`.

## Main results

- `exists_pos_pointConvergesWithin_of_isCompact` (R6, uniform openness at `σ₀`): for a compact set
  `Λ` of member points at time `t₀` there is `ε > 0` such that, whenever `ψ'_κ(y)` converges within
  `𝔉` to a point of `Λ`, every `y'` with `d(y, y') < ε` converges along a further subsequence to a
  member point. A finite cover of `Λ` by member balls; per member, a uniform capture of the stage
  points in its stage charts, by contradiction (`PointConvergesWithin.of_tendsto_edist`, (c)).
- `exists_strictMono_pointConvergesWithin_of_isOpen` (R7): if every point of an open `O`
  converges along a further subsequence of every subsequence, one further subsequence serves all
  of `O`: a diagonal over a countable dense set, then pinning by B3 and B2 and continuity into the
  Hausdorff regular part.
- `mem_sliceBall_of_forall_pointConvergesWithin` (R8, Lipschitz step): if all of `B(y₀, r)`
  converges along `κ`, the limits lie in the slice ball `B(z, r)` of `R^∞` (B3's isometries, the
  chain distance and `edist_le_riemannianEDistOf_of_locally_le`).
- `exists_strictMono_pointConvergesWithin_riemannianBallOf` (R8): radius induction with the
  length-space step; all of `B(y₀, ρ)` converges along one subsequence, to member points in
  `B(z, ρ)`. R5 (`ParabolicStage.pointConvergesWithin_of_survivesTo`) then extends the convergence
  to the stage part `S` (B4ab-3).

## Labels

All results are **P** (helpers of the continuation route). No definition (D), no named condition
(K).

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): private `exists_riemannianEDistOf_lt_of_lt_add` from
`exists_riemannianEDistOf_lt_of_lt_add` in
`Geometry/Flow/RicciFlow/Surgery/Topology/SpatialBoundedCurvatureAtDistance.lean`. Changes: the same
statement and argument, with the proof rewritten in terms of `riemannianPathELength`.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence

open RicciFlow.Geometry

section Riemannian

variable {m n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M] [T2Space M]

/-- The length-space step (as DG's `exists_riemannianEDistOf_lt_of_lt_add`, whose module is not
imported here): if `d(x, z) < s + δ`, some `y` has `d(x, y) < s` and `d(y, z) < δ`. -/
private theorem exists_riemannianEDistOf_lt_of_lt_add (g : SmoothRiemannianMetric (𝓡 m) M)
    {x z : M} {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (h : riemannianEDistOf g x z < ENNReal.ofReal (s + δ)) :
    ∃ y, riemannianEDistOf g x y < ENNReal.ofReal s ∧
      riemannianEDistOf g y z < ENNReal.ofReal δ := by
  by_cases hxz : riemannianEDistOf g x z < ENNReal.ofReal s
  · exact ⟨z, hxz, by rw [riemannianEDistOf_self]; exact ENNReal.ofReal_pos.2 hδ⟩
  push Not at hxz
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡 m)
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_riemannianPathELength_lt g x z _ h
  set ℓ := riemannianPathELength g γ 0 1 with hℓdef
  have hℓ : ℓ ≠ ⊤ := ne_top_of_lt hlen
  have hℓs : ℓ.toReal < s + δ := ENNReal.toReal_lt_of_lt_ofReal hlen
  set c : ℝ := (max 0 (ℓ.toReal - δ) + s) / 2 with hc
  have hM : max 0 (ℓ.toReal - δ) < s := max_lt hs (by linarith)
  have hcs : c < s := by rw [hc]; linarith
  have hcM : max 0 (ℓ.toReal - δ) < c := by rw [hc]; linarith
  have hc0 : 0 < c := (le_max_left _ _).trans_lt hcM
  have hcℓ : ℓ.toReal - δ < c := (le_max_right _ _).trans_lt hcM
  obtain ⟨t, ht, htc⟩ := intermediate_value_Icc zero_le_one
    ((continuous_riemannianEDistOf g x).comp hγ.continuous).continuousOn
    (show ENNReal.ofReal c ∈ Icc (riemannianEDistOf g x (γ 0)) (riemannianEDistOf g x (γ 1)) from
      ⟨by rw [hγ0, riemannianEDistOf_self]; exact zero_le,
        by rw [hγ1]; exact (ENNReal.ofReal_le_ofReal hcs.le).trans hxz⟩)
  have htc' : riemannianEDistOf g x (γ t) = ENNReal.ofReal c := htc
  have h1 := riemannianEDistOf_le_riemannianPathELength g γ (.of_contMDiffOn hγ.contMDiffOn) ht.2
  have h2 := riemannianEDistOf_le_riemannianPathELength g γ (.of_contMDiffOn hγ.contMDiffOn) ht.1
  rw [hγ1] at h1
  rw [hγ0] at h2
  refine ⟨γ t, by rw [htc']; exact (ENNReal.ofReal_lt_ofReal_iff hs).2 hcs, ?_⟩
  have h3 : ENNReal.ofReal c + riemannianPathELength g γ t 1 <
      ENNReal.ofReal c + ENNReal.ofReal δ := by
    calc ENNReal.ofReal c + riemannianPathELength g γ t 1 ≤ ℓ := by
          rw [hℓdef, ← riemannianPathELength_add g γ ht.1 ht.2, ← htc']
          exact add_le_add h2 le_rfl
      _ < ENNReal.ofReal (c + δ) := by
          rw [← ENNReal.ofReal_toReal hℓ]
          exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
      _ = ENNReal.ofReal c + ENNReal.ofReal δ := ENNReal.ofReal_add hc0.le hδ.le
  exact h1.trans_lt ((ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).1 h3)

/-- A `C¹` map whose differential does not increase the metric on an open set `W` is locally
`1`-Lipschitz there: near-shortest curves between points near `y ∈ W` stay in `W`. -/
private theorem exists_mem_nhds_riemannianEDistOf_map_le {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    (g : SmoothRiemannianMetric (𝓡 m) M) (h : SmoothRiemannianMetric (𝓡 n) N) {f : M → N}
    {W : Set M} (hW : IsOpen W) (hf : ContMDiffOn (𝓡 m) (𝓡 n) 1 f W)
    (hle : ∀ y ∈ W, ∀ v : TangentSpace (𝓡 m) y, h.inner (f y) (mfderiv (𝓡 m) (𝓡 n) f y v)
      (mfderiv (𝓡 m) (𝓡 n) f y v) ≤ g.inner y v v) {y : M} (hy : y ∈ W) :
    ∃ V ∈ 𝓝 y, ∀ a ∈ V, ∀ b ∈ V, riemannianEDistOf h (f a) (f b) ≤ riemannianEDistOf g a b := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡 m)
  obtain ⟨ρ, hρ, hball⟩ :=
    Geometry.Metric.exists_pos_riemannianClosedBallOf_subset_of_mem_nhds g y (hW.mem_nhds hy)
  have h3 : ∀ c : ℝ, ENNReal.ofReal (ρ / 3) + ENNReal.ofReal (c * ρ / 3) =
      ENNReal.ofReal ((1 + c) * ρ / 3) ∨ c < 0 := fun c => by
    rcases lt_or_ge c 0 with hc | hc
    · exact Or.inr hc
    · left; rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  refine ⟨{a | riemannianEDistOf g y a < ENNReal.ofReal (ρ / 3)},
    (isOpen_lt (continuous_riemannianEDistOf g y) continuous_const).mem_nhds
      (by rw [mem_ofPred_eq, riemannianEDistOf_self]; exact ENNReal.ofReal_pos.2 (by positivity)),
    fun a ha b hb => ?_⟩
  have hab : riemannianEDistOf g a b < ENNReal.ofReal (2 * ρ / 3) := by
    calc riemannianEDistOf g a b ≤ riemannianEDistOf g a y + riemannianEDistOf g y b :=
          riemannianEDistOf_triangle g a y b
      _ < ENNReal.ofReal (ρ / 3) + ENNReal.ofReal (1 * ρ / 3) := by
          rw [riemannianEDistOf_comm g a y, one_mul]; exact ENNReal.add_lt_add ha hb
      _ = _ := by rw [(h3 1).resolve_right (by norm_num)]; ring_nf
  refine le_of_forall_gt_imp_ge_of_dense fun R hR => ?_
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ :=
    exists_riemannianPathELength_lt g a b (min R (ENNReal.ofReal (2 * ρ / 3))) (lt_min hR hab)
  have hmaps : MapsTo γ (Icc 0 1) W := fun s hs => hball <| by
    have h1 := riemannianEDistOf_le_riemannianPathELength g γ (.of_contMDiffOn hγ.contMDiffOn)
      hs.1
    rw [hγ0] at h1
    calc riemannianEDistOf g y (γ s) ≤ riemannianEDistOf g y a + riemannianEDistOf g a (γ s) :=
          riemannianEDistOf_triangle _ _ _ _
      _ ≤ ENNReal.ofReal (ρ / 3) + ENNReal.ofReal (2 * ρ / 3) := add_le_add ha.le
          (h1.trans ((riemannianPathELength_mono g γ le_rfl hs.2).trans
            (hlen.le.trans (min_le_right _ _))))
      _ = ENNReal.ofReal ρ := by rw [(h3 2).resolve_right (by norm_num)]; ring_nf
  have hd := riemannianEDistOf_le_riemannianPathELength h (f ∘ γ)
    (.of_contMDiffOn (hf.comp hγ.contMDiffOn hmaps)) zero_le_one
  simp only [Function.comp_apply, hγ0, hγ1] at hd
  refine hd.trans (le_trans ?_ (hlen.le.trans (min_le_left _ _)))
  unfold riemannianPathELength
  refine setLIntegral_mono' measurableSet_Ioo fun s hs =>
    ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
  have hγs : γ s ∈ W := hmaps (Ioo_subset_Icc_self hs)
  rw [mfderiv_comp_apply s ((hf.contMDiffAt (hW.mem_nhds hγs)).mdifferentiableAt one_ne_zero)
    (hγ.contMDiffAt.mdifferentiableAt one_ne_zero)]
  exact hle _ hγs _

end Riemannian

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

section Stage

variable {m : ℕ} {Q : Type w} [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Q]
  [IsManifold (𝓡 m) ∞ Q] [T2Space Q]
  (g' : ℝ → SmoothRiemannianMetric (𝓡 m) Q) {a b : ℝ}
  (τ : ℕ → ℝ) (τInf : ℝ) (hτ : Tendsto τ atTop (𝓝 τInf))
  (chart' : ∀ k, (P (some k)).flow.RegularChart) (ι' : ∀ k, Q → (chart' k).Carrier)
  (htimes : ∀ k, ∀ σ ∈ Icc a b, τ k + σ ∈ (chart' k).times)
  (hinj : ∀ k, Function.Injective (ι' k))
  (hld : ∀ k, IsLocalDiffeomorph (𝓡 m) (𝓡 (chart' k).dim) ∞ (ι' k))
  (hmetric : ∀ L : Set Q, IsCompact L → ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
    ∀ σ ∈ Icc a b, metricDerivNormSupOn L j
      (localPullMetric ((chart' k).metric (τ k + σ)) (ι' k) (hld k)) (g' σ) (g' σ) < ε)

include hτ hinj hmetric

/-- **Uniform capture** (R6, one member): for large `k`, if `ψ'_k(y)` lies in the stage chart of
`K` with a coordinate in `B̄(p, R/2)`, then `ψ'_k(y')` lies there with a coordinate in `B(p, R)`,
for every `y'` with `d(y, y') < ε`, uniformly in `y` (with `B̄(y, ε₀) ⊆ L`). By contradiction:
along a subsequence the coordinates converge, (c) gives convergence within, the perturbation
`d(ψ'(y), ψ'(y')) ≤ 2 d(y, y') → 0` keeps it, and (c) again captures `ψ'(y')`. -/
private theorem exists_pos_eventually_capture (K : ConvergenceChart P C J)
    {σ₀ : ℝ} (hσ₀ : σ₀ ∈ Icc a b) (hint : τInf + σ₀ ∈ interior K.lim.times)
    (p : K.lim.Carrier) {R : ℝ} (hR : 0 < R)
    (hc : IsCompact (riemannianClosedBallOf (K.lim.metric (τInf + σ₀)) p R))
    {L : Set Q} (hL : IsCompact L) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ k in atTop, ∀ y y' : Q, riemannianClosedBallOf (g' σ₀) y ε₀ ⊆ L →
      riemannianEDistOf (g' σ₀) y y' < ENNReal.ofReal ε →
      ∀ q ∈ riemannianClosedBallOf (K.lim.metric (τInf + σ₀)) p (R / 2),
      ∀ h : τ k + σ₀ ∈ (K.chart k).times,
      (K.chart k).toSpaceTime (K.toCarrier k q, ⟨_, h⟩) =
        (chart' k).toSpaceTime (ι' k y, ⟨_, htimes k σ₀ hσ₀⟩) →
      ∃ q' ∈ riemannianBallOf (K.lim.metric (τInf + σ₀)) p R,
        (K.chart k).toSpaceTime (K.toCarrier k q', ⟨_, h⟩) =
          (chart' k).toSpaceTime (ι' k y', ⟨_, htimes k σ₀ hσ₀⟩) := by
  have hup : ∀ᶠ k in atTop, ∀ z ∈ L, ∀ v : TangentSpace (𝓡 m) z,
      ((chart' k).metric (τ k + σ₀)).inner (ι' k z)
        (mfderiv (𝓡 m) (𝓡 (chart' k).dim) (ι' k) z v)
        (mfderiv (𝓡 m) (𝓡 (chart' k).dim) (ι' k) z v) ≤ 2 ^ 2 * (g' σ₀).inner z v v := by
    filter_upwards [hmetric _ hL 0 (1 - 4⁻¹) (by norm_num)] with j hj z hz v
    have h := (inner_comparison_of_metricDerivNormSupOn_lt hL (by norm_num : (1 : ℝ) < 4)
      (hj σ₀ hσ₀) hz v).2
    rw [localPullMetric_inner] at h
    calc _ ≤ 4 * (g' σ₀).inner z v v := h
      _ = 2 ^ 2 * (g' σ₀).inner z v v := by norm_num
  have hc2 : IsCompact (riemannianClosedBallOf (K.lim.metric (τInf + σ₀)) p (R / 2)) :=
    hc.of_isClosed_subset (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)
      (riemannianClosedBallOf_mono _ _ (by linarith))
  suffices key : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ k in atTop, ∀ x : Q × Q × K.lim.Carrier,
      (riemannianClosedBallOf (g' σ₀) x.1 ε₀ ⊆ L ∧
        riemannianEDistOf (g' σ₀) x.1 x.2.1 < ENNReal.ofReal ε ∧
        x.2.2 ∈ riemannianClosedBallOf (K.lim.metric (τInf + σ₀)) p (R / 2)) →
      ∀ h : τ k + σ₀ ∈ (K.chart k).times,
        (K.chart k).toSpaceTime (K.toCarrier k x.2.2, ⟨_, h⟩) =
          (chart' k).toSpaceTime (ι' k x.1, ⟨_, htimes k σ₀ hσ₀⟩) →
        ∃ q' ∈ riemannianBallOf (K.lim.metric (τInf + σ₀)) p R,
          (K.chart k).toSpaceTime (K.toCarrier k q', ⟨_, h⟩) =
            (chart' k).toSpaceTime (ι' k x.2.1, ⟨_, htimes k σ₀ hσ₀⟩) by
    obtain ⟨ε, hε, hev⟩ := key
    exact ⟨ε, hε, hev.mono fun k hk y y' hy hyy' q hq => hk (y, y', q) ⟨hy, hyy', hq⟩⟩
  refine Filter.exists_pos_eventually_forall_of_forall_strictMono _ _ fun κ hκ x hx => ?_
  by_contra hne
  push Not at hne
  choose hk heq hneq using hne
  have : Nonempty Q := ⟨(x 0).1⟩
  have := Manifold.metrizableSpace (𝓡 K.lim.dim) K.lim.Carrier
  obtain ⟨ps, hps, φ, hφ, hφt⟩ := hc2.tendsto_subseq fun k => (hx k).2.2
  set mm : ℕ → ℕ := κ ∘ φ with hmm
  have hm : StrictMono mm := hκ.comp hφ
  have hτm : Tendsto (fun n => τ (mm n) + σ₀) atTop (𝓝 (τInf + σ₀)) :=
    (hτ.comp hm.tendsto_atTop).add_const σ₀
  -- the points `ψ'(y)` converge within to `K.lim(ps, t₀)` (by (c))
  have hc1 := (K.converges_iff mm hm ps ⟨_, interior_subset hint⟩ (fun n =>
    (chart' (mm n)).toSpaceTime (ι' (mm n) (x (φ n)).1, ⟨_, htimes (mm n) σ₀ hσ₀⟩))).mpr
    ⟨fun n => ((x (φ n)).2.2, τ (mm n) + σ₀), by
      filter_upwards [hτm.eventually (isOpen_interior.mem_nhds hint)] with n hn
      exact ⟨hk (φ n), interior_subset hn, heq (φ n)⟩, hφt.prodMk_nhds hτm⟩
  -- the points `ψ'(y')` are close to them in the slices
  let Fι : ∀ k, PartialDiffeomorph (𝓡 m) (𝓡 (chart' k).dim) Q (chart' k).Carrier ∞ :=
    fun k => partialDiffeomorphOfInjOnOpen (ι' k) isOpen_univ ((hld k).isLocalDiffeomorphOn _)
      (hinj k).injOn
  have hr0 : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * (1 / ((φ n : ℝ) + 1)))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (hr0.const_mul 2)
    rwa [mul_zero, ENNReal.ofReal_zero] at this
  have hd : Tendsto (fun n => edist
      ((chart' (mm n)).slice ⟨_, htimes (mm n) σ₀ hσ₀⟩ (ι' (mm n) (x (φ n)).2.1))
      ((chart' (mm n)).slice ⟨_, htimes (mm n) σ₀ hσ₀⟩ (ι' (mm n) (x (φ n)).1))) atTop
      (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hm.tendsto_atTop.eventually hup, hr0.eventually (gt_mem_nhds hε₀)]
      with n hn hnε
    refine (RegularChart.edist_slice_le_riemannianEDistOf _ _ _ _).trans ?_
    rw [riemannianEDistOf_comm, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hyy := (hx (φ n)).2.1
    exact (PDE.RicciFlow.Perelman.KappaSolutions.edistOf_map_le_of_metric_upper_on_ball _ _
      (Fι (mm n)) _ _ hε₀ zero_lt_two (fun _ _ => mem_univ _)
      (fun z hz v => hn z ((hx (φ n)).1 hz) v)
      (hyy.trans ((ENNReal.ofReal_lt_ofReal_iff hε₀).2 hnε))).trans (mul_le_mul' le_rfl hyy.le)
  let w := K.lim.toSpaceTime (ps, ⟨_, interior_subset hint⟩)
  let x' : ∀ o : Option ℕ, (P (o.map mm)).flow.Slice ((extend (P := fun o => P (o.map mm)) w
      (fun n => (chart' (mm n)).toSpaceTime (ι' (mm n) (x (φ n)).1,
        ⟨_, htimes (mm n) σ₀ hσ₀⟩)) o).time) := fun o => match o with
    | none => w.point
    | some n => (chart' (mm n)).slice ⟨_, htimes (mm n) σ₀ hσ₀⟩ (ι' (mm n) (x (φ n)).2.1)
  have hc2 := (pointConvergesWithin_congr (F := fun o => (P (o.map mm)).flow)
    (X := fun o => ⟨_, x' o⟩) (Y := extend (P := fun o => P (o.map mm)) w
      (fun n => (chart' (mm n)).toSpaceTime (ι' (mm n) (x (φ n)).2.1,
        ⟨_, htimes (mm n) σ₀ hσ₀⟩)))
    (funext fun o => by cases o <;> rfl) J).mp (hc1.of_tendsto_edist (x' := x') rfl hd)
  -- (c) captures `ψ'(y')` with coordinates tending to `ps`, eventually in `B(p, R)`
  obtain ⟨q'', hq''ev, hq''⟩ := (K.converges_iff mm hm ps ⟨_, interior_subset hint⟩ _).mp hc2
  obtain ⟨n, ⟨hn1, -, hn2⟩, hn3⟩ := (hq''ev.and (hq''.fst_nhds.eventually
    (eventually_riemannianEDistOf_lt (K.lim.metric (τInf + σ₀)) ps
      (ENNReal.ofReal_pos.2 (half_pos hR))))).exists
  have htn : (q'' n).2 = τ (mm n) + σ₀ := by
    simpa only [RegularChart.toSpaceTime_time] using congrArg (fun z => (z.time : ℝ)) hn2
  refine hneq (φ n) (q'' n).1 ?_ ((congrArg (fun u : (K.chart (mm n)).times =>
    (K.chart (mm n)).toSpaceTime (K.toCarrier (mm n) (q'' n).1, u))
      (Subtype.ext htn.symm : (⟨_, hk (φ n)⟩ : (K.chart (mm n)).times) = ⟨_, hn1⟩)).trans hn2)
  calc riemannianEDistOf (K.lim.metric (τInf + σ₀)) p (q'' n).1
      ≤ riemannianEDistOf (K.lim.metric (τInf + σ₀)) p ps +
        riemannianEDistOf (K.lim.metric (τInf + σ₀)) ps (q'' n).1 :=
        riemannianEDistOf_triangle _ _ _ _
    _ < ENNReal.ofReal (R / 2) + ENNReal.ofReal (R / 2) :=
        ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hps) hps hn3
    _ = ENNReal.ofReal R := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1
        ring

/-- **Uniform openness at `σ₀`** (route step R6 of Claim 9.24.1, TeX l.6244–6256; a proof repair
of S-924B's route). Let `Λ` be a compact set of points `K.lim(p, t₀)` of atlas members at the
interior time `t₀ = τ∞ + σ₀`, and `L` a compact set of `Q`. There is `ε > 0` with: whenever
`ψ'_{κ k}(y) → x ∈ Λ` within `𝔉` along `κ` (and `B̄(y, ε₀) ⊆ L`), every `y'` with
`d_{g'_{σ₀}}(y, y') < ε` has `ψ'_{κ (κ' k)}(y') → K'.lim(p', t₀)` within `𝔉` along a further `κ'`,
for a member `K'`. A finite cover of `Λ` by member balls, the uniform capture of each, and
compactness of the coordinate balls. Label **P**. -/
theorem exists_pos_pointConvergesWithin_of_isCompact {σ₀ : ℝ} (hσ₀ : σ₀ ∈ Icc a b)
    {L : Set Q} (hL : IsCompact L) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {Λ : Set (P none).flow.SpaceTime} (hΛ : IsCompact Λ)
    (hmem : ∀ x ∈ Λ, ∃ K : ConvergenceChart P C J, ∃ p : K.lim.Carrier,
      ∃ ht : τInf + σ₀ ∈ interior K.lim.times,
        K.lim.toSpaceTime (p, ⟨_, interior_subset ht⟩) = x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ κ : ℕ → ℕ, StrictMono κ → ∀ y y' : Q,
      riemannianClosedBallOf (g' σ₀) y ε₀ ⊆ L →
      riemannianEDistOf (g' σ₀) y y' < ENNReal.ofReal ε → ∀ x ∈ Λ,
      (C.reindex (Option.map κ)).PointConvergesWithin
        (fun o => (extend (P := fun o => P (o.map κ)) x
          (fun k => (chart' (κ k)).toSpaceTime (ι' (κ k) y, ⟨_, htimes (κ k) σ₀ hσ₀⟩)) o).time)
        (fun o => (extend (P := fun o => P (o.map κ)) x
          (fun k => (chart' (κ k)).toSpaceTime (ι' (κ k) y, ⟨_, htimes (κ k) σ₀ hσ₀⟩)) o).point)
        J →
      ∃ κ' : ℕ → ℕ, StrictMono κ' ∧ ∃ K : ConvergenceChart P C J, ∃ p : K.lim.Carrier,
        ∃ ht : τInf + σ₀ ∈ interior K.lim.times,
        (C.reindex (Option.map (κ ∘ κ'))).PointConvergesWithin
          (fun o => (extend (P := fun o => P (o.map (κ ∘ κ')))
            (K.lim.toSpaceTime (p, ⟨_, interior_subset ht⟩))
            (fun k => (chart' (κ (κ' k))).toSpaceTime
              (ι' (κ (κ' k)) y', ⟨_, htimes (κ (κ' k)) σ₀ hσ₀⟩)) o).time)
          (fun o => (extend (P := fun o => P (o.map (κ ∘ κ')))
            (K.lim.toSpaceTime (p, ⟨_, interior_subset ht⟩))
            (fun k => (chart' (κ (κ' k))).toSpaceTime
              (ι' (κ (κ' k)) y', ⟨_, htimes (κ (κ' k)) σ₀ hσ₀⟩)) o).point) J := by
  choose K p ht hKp using hmem
  have hR : ∀ x (hx : x ∈ Λ), ∃ R : ℝ, 0 < R ∧
      IsCompact (riemannianClosedBallOf ((K x hx).lim.metric (τInf + σ₀)) (p x hx) R) :=
    fun x hx => (Geometry.Metric.exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds
      _ (p x hx) univ_mem).imp fun R hR => ⟨hR.1, hR.2.1⟩
  choose R hRpos hRc using hR
  obtain ⟨t, hcover⟩ := hΛ.elim_nhds_subcover' (fun x hx => (K x hx).lim.toSpaceTime ''
    (riemannianBallOf ((K x hx).lim.metric (τInf + σ₀)) (p x hx) (R x hx / 2) ×ˢ univ))
    fun x hx => ((K x hx).lim.isOpenEmbedding_toSpaceTime.isOpenMap _
      ((LocalFlowLimitAdapter.isOpen_riemannianBallOf _ _ _).prod isOpen_univ)).mem_nhds
      ⟨(p x hx, ⟨_, interior_subset (ht x hx)⟩), ⟨show riemannianEDistOf _ _ _ < _ by
        rw [riemannianEDistOf_self]; exact ENNReal.ofReal_pos.2 (half_pos (hRpos x hx)),
        trivial⟩, hKp x hx⟩
  choose εf hεf hεfP using fun x : Λ => exists_pos_eventually_capture g' τ τInf hτ chart' ι'
    htimes hinj hld hmetric (K x x.2) hσ₀ (ht x x.2) (p x x.2) (hRpos x x.2) (hRc x x.2) hL hε₀
  obtain ⟨ε, hεt, hε⟩ := ((t.eventually_all.2 fun x _ => Ioc_mem_nhdsGT (hεf x)).and
    self_mem_nhdsWithin).exists
  refine ⟨ε, hε, fun κ hκ y y' hy hyy' x hx hconv => ?_⟩
  -- `x` is a point of one member ball of the cover, at time `t₀`
  obtain ⟨i, hi, ⟨p', s⟩, ⟨hp', -⟩, hxs⟩ := mem_iUnion₂.1 (hcover hx)
  have hs : (s : ℝ) = τInf + σ₀ := by
    have h1 := congrArg (fun z => (z.time : ℝ)) hxs
    have h2 := congrArg (fun z => (z.time : ℝ)) (hKp x hx)
    simp only [RegularChart.toSpaceTime_time] at h1 h2
    rw [h1, ← h2]
  obtain rfl : (K i i.2).lim.toSpaceTime (p', ⟨_, interior_subset (ht i i.2)⟩) = x :=
    (congrArg (fun u => (K i i.2).lim.toSpaceTime (p', u)) (Subtype.ext hs.symm)).trans hxs
  -- the coordinates of `ψ'(y)`, then the captured coordinates of `ψ'(y')`
  have : Nonempty Q := ⟨y⟩
  have : Nonempty (K i i.2).lim.Carrier := ⟨p'⟩
  have := Manifold.metrizableSpace (𝓡 (K i i.2).lim.dim) (K i i.2).lim.Carrier
  obtain ⟨q, hqev, hq⟩ :=
    ((K i i.2).converges_iff κ hκ p' ⟨_, interior_subset (ht i i.2)⟩ _).mp hconv
  have hτκ : Tendsto (fun n => τ (κ n) + σ₀) atTop (𝓝 (τInf + σ₀)) :=
    (hτ.comp hκ.tendsto_atTop).add_const σ₀
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hqev.and ((hq.fst_nhds.eventually
    ((LocalFlowLimitAdapter.isOpen_riemannianBallOf _ _ _).mem_nhds hp')).and
      (hκ.tendsto_atTop.eventually (hεfP i))))
  have hcap : ∀ n, N ≤ n →
      ∃ q' ∈ riemannianBallOf ((K i i.2).lim.metric (τInf + σ₀)) (p i i.2) (R i i.2),
      ∃ h : τ (κ n) + σ₀ ∈ ((K i i.2).chart (κ n)).times,
        ((K i i.2).chart (κ n)).toSpaceTime ((K i i.2).toCarrier (κ n) q', ⟨_, h⟩) =
          (chart' (κ n)).toSpaceTime (ι' (κ n) y', ⟨_, htimes (κ n) σ₀ hσ₀⟩) := by
    intro n hn
    obtain ⟨⟨h1, -, h2⟩, h3, h4⟩ := hN n hn
    have htq : (q n).2 = τ (κ n) + σ₀ := by
      simpa only [RegularChart.toSpaceTime_time] using congrArg (fun z => (z.time : ℝ)) h2
    have h1' : τ (κ n) + σ₀ ∈ ((K i i.2).chart (κ n)).times := htq ▸ h1
    obtain ⟨q', hq', he⟩ := h4 y y' hy (hyy'.trans_le (ENNReal.ofReal_le_ofReal (hεt i hi).2))
      (q n).1 (le_of_lt h3) h1' ((congrArg (fun u : ((K i i.2).chart (κ n)).times =>
        ((K i i.2).chart (κ n)).toSpaceTime ((K i i.2).toCarrier (κ n) (q n).1, u))
          (Subtype.ext htq.symm : (⟨_, h1'⟩ : ((K i i.2).chart (κ n)).times) = ⟨_, h1⟩)).trans h2)
    exact ⟨q', hq', h1', he⟩
  choose! q' hq' hq't hq'e using hcap
  obtain ⟨p'', -, φ, hφ, hφt⟩ := (hRc i i.2).tendsto_subseq (x := fun n => q' (n + N))
    fun n => show riemannianEDistOf _ (p i i.2) (q' (n + N)) ≤ _ from
      le_of_lt (hq' (n + N) (Nat.le_add_left _ _))
  have hκ' : StrictMono fun j => φ j + N := fun _ _ h => Nat.add_lt_add_right (hφ h) N
  refine ⟨fun j => φ j + N, hκ', K i i.2, p'', ht i i.2, ((K i i.2).converges_iff
    (κ ∘ fun j => φ j + N) (hκ.comp hκ') p'' ⟨_, interior_subset (ht i i.2)⟩ _).mpr
    ⟨fun j => (q' (φ j + N), τ (κ (φ j + N)) + σ₀), ?_,
      hφt.prodMk_nhds (hτκ.comp hκ'.tendsto_atTop)⟩⟩
  filter_upwards [(hτκ.comp hκ'.tendsto_atTop).eventually
    (isOpen_interior.mem_nhds (ht i i.2))] with j hj
  exact ⟨hq't _ (Nat.le_add_left _ _), interior_subset hj, hq'e _ (Nat.le_add_left _ _)⟩

/-- **Pinning near a convergent point** (B3 with B2): if `ψ'_κ(y) → K.lim(p, t₀)` within, there
are an open `W ∋ y` and a smooth isometric `χ` with `χ y = p` such that the limit of every
`y' ∈ W` that converges along `κ` to a member point is `K.lim(χ y', t₀)`. -/
private theorem exists_local_pin {H : ℝ≥0} (hS : Setting P C J H)
    {σ₀ : ℝ} (hσ₀ : σ₀ ∈ Ioo a b) {κ : ℕ → ℕ} (hκ : StrictMono κ)
    (K : ConvergenceChart P C J) (p : K.lim.Carrier) (ht : τInf + σ₀ ∈ interior K.lim.times)
    (y : Q)
    (hy : (C.reindex (Option.map κ)).PointConvergesWithin
      (fun o => (extend (P := fun o => P (o.map κ)) (K.lim.toSpaceTime (p, ⟨_, interior_subset ht⟩))
        (fun k => (chart' (κ k)).toSpaceTime (ι' (κ k) y,
          ⟨_, htimes (κ k) σ₀ (Ioo_subset_Icc_self hσ₀)⟩)) o).time)
      (fun o => (extend (P := fun o => P (o.map κ)) (K.lim.toSpaceTime (p, ⟨_, interior_subset ht⟩))
        (fun k => (chart' (κ k)).toSpaceTime (ι' (κ k) y,
          ⟨_, htimes (κ k) σ₀ (Ioo_subset_Icc_self hσ₀)⟩)) o).point) J) :
    ∃ W : Set Q, IsOpen W ∧ y ∈ W ∧ ∃ χ : Q → K.lim.Carrier, χ y = p ∧
      ContMDiffOn (𝓡 m) (𝓡 K.lim.dim) ∞ χ W ∧
      (∀ y' ∈ W, ∀ e₁ e₂ : TangentSpace (𝓡 m) y',
        (K.lim.metric (τInf + σ₀)).inner (χ y') (mfderiv (𝓡 m) (𝓡 K.lim.dim) χ y' e₁)
          (mfderiv (𝓡 m) (𝓡 K.lim.dim) χ y' e₂) = (g' σ₀).inner y' e₁ e₂) ∧
      ∀ y' ∈ W, ∀ (K' : ConvergenceChart P C J) (p' : K'.lim.Carrier)
        (ht' : τInf + σ₀ ∈ interior K'.lim.times),
        (C.reindex (Option.map κ)).PointConvergesWithin
          (fun o => (extend (P := fun o => P (o.map κ))
            (K'.lim.toSpaceTime (p', ⟨_, interior_subset ht'⟩))
            (fun k => (chart' (κ k)).toSpaceTime (ι' (κ k) y',
              ⟨_, htimes (κ k) σ₀ (Ioo_subset_Icc_self hσ₀)⟩)) o).time)
          (fun o => (extend (P := fun o => P (o.map κ))
            (K'.lim.toSpaceTime (p', ⟨_, interior_subset ht'⟩))
            (fun k => (chart' (κ k)).toSpaceTime (ι' (κ k) y',
              ⟨_, htimes (κ k) σ₀ (Ioo_subset_Icc_self hσ₀)⟩)) o).point) J →
        K.lim.toSpaceTime (χ y', ⟨_, interior_subset ht⟩) =
          K'.lim.toSpaceTime (p', ⟨_, interior_subset ht'⟩) := by
  have hσ₀I : σ₀ ∈ Icc a b := Ioo_subset_Icc_self hσ₀
  obtain ⟨κ₁, hκ₁, W, hWo, hyW, δ, hδ, -, -, χ, hχy, hχs, -, hiso, hb, -⟩ :=
    (K.comp hκ).local_identification (hS.comp_strictMono hκ) g' (fun k => τ (κ k)) τInf
      (hτ.comp hκ.tendsto_atTop) (fun k => chart' (κ k)) (fun k => ι' (κ k))
      (fun k σ hσ => htimes (κ k) σ hσ) (fun k => hinj (κ k)) (fun k => hld (κ k))
      (fun L hL j ε hε => hκ.tendsto_atTop.eventually (hmetric L hL j ε hε)) y p σ₀ hσ₀ ht
      ⟨fun k => (chart' (κ k)).toSpaceTime (ι' (κ k) y, ⟨_, htimes (κ k) σ₀ hσ₀I⟩),
        fun k h => rfl, hy⟩
  have hσ₀δ : σ₀ ∈ Ioo (σ₀ - δ) (σ₀ + δ) := ⟨by linarith, by linarith⟩
  refine ⟨W, hWo, hyW, χ, hχy, hχs, hiso σ₀ hσ₀δ, fun y' hy' K' p' ht' hc' => ?_⟩
  exact ConvergenceChart.eq_of_pointConvergesWithin ((hS.comp_strictMono hκ).comp_strictMono hκ₁)
    ((K.comp hκ).comp hκ₁) ((K'.comp hκ).comp hκ₁) (t := ⟨_, interior_subset ht⟩)
    (t' := ⟨_, interior_subset ht'⟩) ht ht'
    (hb y' hy' σ₀ hσ₀δ (interior_subset ht)
      (fun k => (chart' (κ k)).toSpaceTime (ι' (κ k) y', ⟨_, htimes (κ k) σ₀ hσ₀I⟩))
      fun k h => rfl)
    ((pointConvergesWithin_congr (extend_comp (P := fun o => P (o.map κ)) κ₁ _ _) J).mp
      (hc'.comp_strictMono hκ₁))

/-- **One subsequence on an open set** (route step R7 of Claim 9.24.1, TeX l.6244–6256; a proof
repair of S-924B's route). If every point `y` of an open `O ⊆ Q` has, along a further subsequence
of every subsequence, `ψ'(y) → K.lim(p, t₀)` within `𝔉` for some atlas member `K` at the interior
time `t₀ = τ∞ + σ₀`, then along a further subsequence `κ'` of any `κ` all of `O` converges. A
diagonal over a countable dense subset (`exists_strictMono_diagonal_of_eventuallyEq`); the limits
along two further subsequences agree, since by B3 and B2 they are values of continuous maps into
the Hausdorff regular part that agree on the dense set. Label **P**. -/
theorem exists_strictMono_pointConvergesWithin_of_isOpen [TopologicalSpace.SeparableSpace Q]
    {H : ℝ≥0} (hS : Setting P C J H) {σ₀ : ℝ} (hσ₀ : σ₀ ∈ Ioo a b) {O : Set Q} (hO : IsOpen O)
    (hG : ∀ y ∈ O, ∀ κ : ℕ → ℕ, StrictMono κ → ∃ κ' : ℕ → ℕ, StrictMono κ' ∧
      ∃ K : ConvergenceChart P C J, ∃ p : K.lim.Carrier,
        ∃ ht : τInf + σ₀ ∈ interior K.lim.times,
        (C.reindex (Option.map (κ ∘ κ'))).PointConvergesWithin
          (fun o => (extend (P := fun o => P (o.map (κ ∘ κ')))
            (K.lim.toSpaceTime (p, ⟨_, interior_subset ht⟩))
            (fun k => (chart' (κ (κ' k))).toSpaceTime (ι' (κ (κ' k)) y,
              ⟨_, htimes (κ (κ' k)) σ₀ (Ioo_subset_Icc_self hσ₀)⟩)) o).time)
          (fun o => (extend (P := fun o => P (o.map (κ ∘ κ')))
            (K.lim.toSpaceTime (p, ⟨_, interior_subset ht⟩))
            (fun k => (chart' (κ (κ' k))).toSpaceTime (ι' (κ (κ' k)) y,
              ⟨_, htimes (κ (κ' k)) σ₀ (Ioo_subset_Icc_self hσ₀)⟩)) o).point) J)
    {κ : ℕ → ℕ} (hκ : StrictMono κ) :
    ∃ κ' : ℕ → ℕ, StrictMono κ' ∧ ∀ y ∈ O, ∃ K : ConvergenceChart P C J, ∃ p : K.lim.Carrier,
      ∃ ht : τInf + σ₀ ∈ interior K.lim.times,
        (C.reindex (Option.map (κ ∘ κ'))).PointConvergesWithin
          (fun o => (extend (P := fun o => P (o.map (κ ∘ κ')))
            (K.lim.toSpaceTime (p, ⟨_, interior_subset ht⟩))
            (fun k => (chart' (κ (κ' k))).toSpaceTime (ι' (κ (κ' k)) y,
              ⟨_, htimes (κ (κ' k)) σ₀ (Ioo_subset_Icc_self hσ₀)⟩)) o).time)
          (fun o => (extend (P := fun o => P (o.map (κ ∘ κ')))
            (K.lim.toSpaceTime (p, ⟨_, interior_subset ht⟩))
            (fun k => (chart' (κ (κ' k))).toSpaceTime (ι' (κ (κ' k)) y,
              ⟨_, htimes (κ (κ' k)) σ₀ (Ioo_subset_Icc_self hσ₀)⟩)) o).point) J := by
  have hσ₀I : σ₀ ∈ Icc a b := Ioo_subset_Icc_self hσ₀
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense Q
  rcases (D ∩ O).eq_empty_or_nonempty with hDO | hDO
  · refine ⟨id, strictMono_id, fun y hy => ?_⟩
    obtain ⟨z, hzO, hzD⟩ := hDd.inter_open_nonempty O hO ⟨y, hy⟩
    exact ((hDO ▸ (⟨hzD, hzO⟩ : z ∈ D ∩ O)) : z ∈ (∅ : Set Q)).elim
  obtain ⟨e, he⟩ := (hDc.mono inter_subset_left).exists_eq_range hDO
  have heO : ∀ k, e k ∈ O := fun k => by
    have : e k ∈ D ∩ O := by rw [he]; exact mem_range_self k
    exact this.2
  -- one subsequence for the dense set, in the coordinates of members (invariant under
  -- subsequences and under eventual equality)
  obtain ⟨d, hd, hdQ⟩ := exists_strictMono_diagonal_of_eventuallyEq
    (Q := fun k f => ∃ K : ConvergenceChart P C J, ∃ p : K.lim.Carrier,
      ∃ _ : τInf + σ₀ ∈ interior K.lim.times, ∃ q : ℕ → K.lim.Carrier × ℝ,
        (∀ᶠ n in atTop, ∃ h : (q n).2 ∈ (K.chart (κ (f n))).times, (q n).2 ∈ K.lim.times ∧
          (K.chart (κ (f n))).toSpaceTime (K.toCarrier (κ (f n)) (q n).1, ⟨(q n).2, h⟩) =
            (chart' (κ (f n))).toSpaceTime (ι' (κ (f n)) (e k), ⟨_, htimes _ σ₀ hσ₀I⟩)) ∧
        Tendsto q atTop (𝓝 (p, τInf + σ₀)))
    (fun k g hg => by
      obtain ⟨κ', hκ', K, p, ht, hc⟩ := hG (e k) (heO k) (κ ∘ g) (hκ.comp hg)
      obtain ⟨q, hq, hqt⟩ := (K.converges_iff (κ ∘ g ∘ κ') (hκ.comp (hg.comp hκ')) p
        ⟨_, interior_subset ht⟩ _).mp hc
      exact ⟨κ', hκ', K, p, ht, q, hq, hqt⟩)
    (fun k f _ hQ ψ hψ => by
      obtain ⟨K, p, ht, q, hq, hqt⟩ := hQ
      exact ⟨K, p, ht, q ∘ ψ, hψ.tendsto_atTop.eventually hq, hqt.comp hψ.tendsto_atTop⟩)
    (fun k f f' hff' hQ => by
      obtain ⟨K, p, ht, q, hq, hqt⟩ := hQ
      refine ⟨K, p, ht, q, ?_, hqt⟩
      filter_upwards [hq, hff'] with n hn hfn
      rw [← hfn]
      exact hn)
  -- every point of `O` converges along `κ ∘ d`: pin the limits on the dense set
  refine ⟨d, hd, fun y hy => ?_⟩
  obtain ⟨κ₁, hκ₁, K₁, p₁, ht₁, hc₁⟩ := hG y hy (κ ∘ d) (hκ.comp hd)
  refine ⟨K₁, p₁, ht₁, pointConvergesWithin_of_forall_subseq fun σ hσ => ?_⟩
  obtain ⟨τ', hτ', K₂, p₂, ht₂, hc₂⟩ := hG y hy ((κ ∘ d) ∘ σ) ((hκ.comp hd).comp hσ)
  -- limits read through a member and a map `χ`, as points of the Hausdorff regular part
  let F : ∀ K : ConvergenceChart P C J, τInf + σ₀ ∈ interior K.lim.times →
      (Q → K.lim.Carrier) → Q → (P none).flow.regularPart := fun K ht χ z =>
    ⟨K.lim.toSpaceTime (χ z, ⟨_, interior_subset ht⟩),
      K.lim.isRegularPoint _ (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht))⟩
  have hF : ∀ K ht (χ : Q → K.lim.Carrier) (W : Set Q), ContinuousOn χ W →
      ContinuousOn (F K ht χ) W := fun K ht χ W hχ =>
    IsInducing.subtypeVal.continuousOn_iff.2
      (K.lim.isOpenEmbedding_toSpaceTime.continuous.comp_continuousOn
        (hχ.prodMk continuousOn_const))
  have hw : K₂.lim.toSpaceTime (p₂, ⟨_, interior_subset ht₂⟩) =
      K₁.lim.toSpaceTime (p₁, ⟨_, interior_subset ht₁⟩) := by
    obtain ⟨W₁, hW₁, hyW₁, χ₁, hχ₁, hχ₁s, -, hpin₁⟩ := exists_local_pin g' τ τInf hτ chart' ι'
      htimes hinj hld hmetric hS hσ₀ ((hκ.comp hd).comp hκ₁) K₁ p₁ ht₁ y hc₁
    obtain ⟨W₂, hW₂, hyW₂, χ₂, hχ₂, hχ₂s, -, hpin₂⟩ := exists_local_pin g' τ τInf hτ chart' ι'
      htimes hinj hld hmetric hS hσ₀ (((hκ.comp hd).comp hσ).comp hτ') K₂ p₂ ht₂ y hc₂
    have hEq := Set.EqOn.of_subset_closure (s := W₁ ∩ W₂ ∩ O ∩ D) (f := F K₂ ht₂ χ₂)
      (g := F K₁ ht₁ χ₁) (fun z hz => ?_) (hF K₂ ht₂ χ₂ _ (hχ₂s.continuousOn.mono fun _ h => h.1.2))
      (hF K₁ ht₁ χ₁ _ (hχ₁s.continuousOn.mono fun _ h => h.1.1)) inter_subset_left
      (hDd.open_subset_closure_inter ((hW₁.inter hW₂).inter hO)) ⟨⟨hyW₁, hyW₂⟩, hy⟩
    · have h := congrArg Subtype.val hEq
      simp only [F, hχ₁, hχ₂] at h
      exact h
    obtain ⟨⟨⟨hz₁, hz₂⟩, hzO⟩, hzD⟩ := hz
    obtain ⟨k, rfl⟩ : z ∈ range e := he ▸ ⟨hzD, hzO⟩
    obtain ⟨K, p, ht, q, hq, hqt⟩ := hdQ k
    have hc := (K.converges_iff (κ ∘ d) (hκ.comp hd) p ⟨_, interior_subset ht⟩ _).mpr ⟨q, hq, hqt⟩
    exact Subtype.ext ((hpin₂ _ hz₂ K p ht (pointConvergesWithin_reindex_comp
      (hσ.comp hτ') hc)).trans (hpin₁ _ hz₁ K p ht (pointConvergesWithin_reindex_comp hκ₁ hc)).symm)
  refine ⟨τ', hτ', (pointConvergesWithin_congr
    (extend_comp (P := fun o => P (o.map (κ ∘ d))) (σ ∘ τ') _ _) J).mpr ?_⟩
  rw [← hw]
  obtain ⟨q, hq, hqt⟩ := (K₂.converges_iff (((κ ∘ d) ∘ σ) ∘ τ')
    (((hκ.comp hd).comp hσ).comp hτ') p₂ _ _).mp hc₂
  exact ((K₂.comp (hκ.comp hd)).converges_iff (σ ∘ τ') (hσ.comp hτ') p₂ _ _).mpr ⟨q, hq, hqt⟩

/-- **The limits lie in the slice ball** (route step R8, the Lipschitz step, of Claim 9.24.1, TeX
l.6244–6256; a proof repair of S-924B's route). If every `y ∈ B(y₀, r)` has `ψ'_κ(y)` converging
within `𝔉` to a member point at time `t₀ = τ∞ + σ₀`, and `ψ'_κ(y₀) → z = K₀.lim(p₀, t₀)`, then
these limits lie in the slice ball `B(z, r)` of `R^∞`. Near each point they are `K.lim(χ ·, t₀)`
with `χ` isometric (B3, B2), so the limit map is locally `1`-Lipschitz into the chain distance of
`R^∞_{t₀}` (`sliceEDist_le`), hence `1`-Lipschitz on `B(y₀, r)` for its own distance
(`edist_le_riemannianEDistOf_of_locally_le`). Label **P**. -/
theorem mem_sliceBall_of_forall_pointConvergesWithin {H : ℝ≥0} (hS : Setting P C J H)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P) {σ₀ : ℝ} (hσ₀ : σ₀ ∈ Ioo a b) {κ : ℕ → ℕ}
    (hκ : StrictMono κ) (y₀ : Q) {r : ℝ}
    (hX : ∀ y ∈ riemannianBallOf (g' σ₀) y₀ r, ∃ K : ConvergenceChart P C J,
      ∃ p : K.lim.Carrier, ∃ ht : τInf + σ₀ ∈ interior K.lim.times,
        (C.reindex (Option.map κ)).PointConvergesWithin
          (fun o => (extend (P := fun o => P (o.map κ))
            (K.lim.toSpaceTime (p, ⟨_, interior_subset ht⟩))
            (fun k => (chart' (κ k)).toSpaceTime (ι' (κ k) y,
              ⟨_, htimes (κ k) σ₀ (Ioo_subset_Icc_self hσ₀)⟩)) o).time)
          (fun o => (extend (P := fun o => P (o.map κ))
            (K.lim.toSpaceTime (p, ⟨_, interior_subset ht⟩))
            (fun k => (chart' (κ k)).toSpaceTime (ι' (κ k) y,
              ⟨_, htimes (κ k) σ₀ (Ioo_subset_Icc_self hσ₀)⟩)) o).point) J)
    (z : (P none).flow.regularPart) (K₀ : ConvergenceChart P C J) (p₀ : K₀.lim.Carrier)
    (ht₀ : τInf + σ₀ ∈ interior K₀.lim.times)
    (hz : K₀.lim.toSpaceTime (p₀, ⟨_, interior_subset ht₀⟩) = z)
    (hc₀ :
      (C.reindex (Option.map κ)).PointConvergesWithin
        (fun o => (extend (P := fun o => P (o.map κ)) (z : (P none).flow.SpaceTime)
          (fun k => (chart' (κ k)).toSpaceTime (ι' (κ k) y₀,
            ⟨_, htimes (κ k) σ₀ (Ioo_subset_Icc_self hσ₀)⟩)) o).time)
        (fun o => (extend (P := fun o => P (o.map κ)) (z : (P none).flow.SpaceTime)
          (fun k => (chart' (κ k)).toSpaceTime (ι' (κ k) y₀,
            ⟨_, htimes (κ k) σ₀ (Ioo_subset_Icc_self hσ₀)⟩)) o).point) J) :
    ∀ y ∈ riemannianBallOf (g' σ₀) y₀ r, ∃ K : ConvergenceChart P C J, ∃ p : K.lim.Carrier,
      ∃ ht : τInf + σ₀ ∈ interior K.lim.times,
        (C.reindex (Option.map κ)).PointConvergesWithin
          (fun o => (extend (P := fun o => P (o.map κ))
            (K.lim.toSpaceTime (p, ⟨_, interior_subset ht⟩))
            (fun k => (chart' (κ k)).toSpaceTime (ι' (κ k) y,
              ⟨_, htimes (κ k) σ₀ (Ioo_subset_Icc_self hσ₀)⟩)) o).time)
          (fun o => (extend (P := fun o => P (o.map κ))
            (K.lim.toSpaceTime (p, ⟨_, interior_subset ht⟩))
            (fun k => (chart' (κ k)).toSpaceTime (ι' (κ k) y,
              ⟨_, htimes (κ k) σ₀ (Ioo_subset_Icc_self hσ₀)⟩)) o).point) J ∧
        K.lim.toSpaceTime (p, ⟨_, interior_subset ht⟩) ∈
          Subtype.val '' (regularSpacetime hI hIn hcompat none).sliceBall z r := by
  intro y hy
  have hreg : ∀ (K : ConvergenceChart P C J) (q : K.lim.Carrier)
      (ht : τInf + σ₀ ∈ interior K.lim.times),
      K.lim.toSpaceTime (q, ⟨_, interior_subset ht⟩) ∈ (P none).flow.regularPart :=
    fun K q ht => K.lim.isRegularPoint _
      (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht))
  set 𝓢 := regularSpacetime hI hIn hcompat none with h𝓢
  have hzt : 𝓢.time z = τInf + σ₀ := by
    change (((z : (P none).flow.SpaceTime)).time : ℝ) = _
    rw [← hz]
    rfl
  have hy₀ : y₀ ∈ riemannianBallOf (g' σ₀) y₀ r := by
    change riemannianEDistOf _ y₀ y₀ < _
    rw [riemannianEDistOf_self]
    exact zero_le.trans_lt (show riemannianEDistOf (g' σ₀) y₀ y < _ from hy)
  let O : TopologicalSpace.Opens Q :=
    ⟨_, LocalFlowLimitAdapter.isOpen_riemannianBallOf (g' σ₀) y₀ r⟩
  choose K' p' ht' hc' using hX
  -- the limit map into the slice space `(R^∞_{t₀}, d_{g_{t₀}})`
  let f : O → 𝓢.SliceSpace (𝓢.time z) := fun x => 𝓢.toSliceSpace
    ⟨⟨(K' x x.2).lim.toSpaceTime (p' x x.2, ⟨_, interior_subset (ht' x x.2)⟩),
      hreg _ _ (ht' x x.2)⟩, hzt.symm⟩
  have hloc : ∀ x : O, ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U,
      edist (f a) (f b) ≤ riemannianEDistOf ((g' σ₀).restrictOpen O) a b := by
    intro x
    obtain ⟨W, hWo, hxW, χ, -, hχs, hiso, hpin⟩ := exists_local_pin g' τ τInf hτ chart' ι' htimes
      hinj hld hmetric hS hσ₀ hκ (K' x x.2) (p' x x.2) (ht' x x.2) x (hc' x x.2)
    obtain ⟨V, hV, hVlip⟩ := exists_mem_nhds_riemannianEDistOf_map_le (g' σ₀)
      ((K' x x.2).lim.metric (τInf + σ₀)) hWo (hχs.of_le (by norm_num))
      (fun y hy v => (hiso y hy v v).le) hxW
    refine ⟨Subtype.val ⁻¹' (W ∩ V), continuous_subtype_val.continuousAt.preimage_mem_nhds
      (inter_mem (hWo.mem_nhds hxW) hV), fun a ha b hb => ?_⟩
    have hopen : τInf + σ₀ ∈ (K' x x.2).lim.openTimes := ⟨interior_subset (ht' x x.2),
      mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (ht' x x.2))⟩
    have hfa : ∀ c : O, (c : Q) ∈ W →
        𝓢.ofSliceSpace (f c) = (K' x x.2).lim.toRegularPartChart (χ c, ⟨_, hopen⟩) :=
      fun c hc => Subtype.ext (hpin c hc (K' c c.2) (p' c c.2) (ht' c c.2) (hc' c c.2)).symm
    rw [𝓢.edist_sliceSpace, hfa a ha.1, hfa b hb.1]
    refine (𝓢.sliceEDist_le ⟨_, rfl⟩ _ _ ⟨_, hopen⟩ hzt.symm).trans ?_
    rw [hzt]
    exact (hVlip a ha.2 b hb.2).trans (riemannianEDistOf_le_restrictOpen _ _ a b)
  have hlt := (edist_le_riemannianEDistOf_of_locally_le ((g' σ₀).restrictOpen O) hloc
    ⟨y₀, hy₀⟩ ⟨y, hy⟩).trans_lt
      (Geometry.Metric.riemannianEDistOf_restrictOpen_lt_of_riemannianBallOf_subset (g' σ₀) O
        ⟨y₀, hy₀⟩ ⟨y, hy⟩ subset_rfl hy)
  -- the limit of `y₀` is `z`
  obtain ⟨W₀, -, hy₀W, χ₀, hχ₀, -, -, hpin₀⟩ := exists_local_pin g' τ τInf hτ chart' ι' htimes
    hinj hld hmetric hS hσ₀ hκ (K' y₀ hy₀) (p' y₀ hy₀) (ht' y₀ hy₀) y₀ (hc' y₀ hy₀)
  have e₀ : 𝓢.ofSliceSpace (f ⟨y₀, hy₀⟩) = z := Subtype.ext (by
    change (K' y₀ hy₀).lim.toSpaceTime (p' y₀ hy₀, _) = _
    rw [← hχ₀]
    exact (hpin₀ y₀ hy₀W K₀ p₀ ht₀ (by rw [hz]; exact hc₀)).trans hz)
  rw [𝓢.edist_sliceSpace, e₀] at hlt
  exact ⟨K' y hy, p' y hy, ht' y hy, hc' y hy, ⟨_, hreg _ _ (ht' y hy)⟩, ⟨hzt.symm, hlt⟩, rfl⟩

/-- **All of `B(y₀, ρ)` converges along one subsequence** (route step R8 of Claim 9.24.1, TeX
l.6244–6256; a proof repair of S-924B's route). Let `ψ'_k(y₀) → z` within `𝔉` at the time
`t₀ = τ∞ + σ₀`, let the stage balls `B(y₀, ρ')` and the slice balls `B(z, ρ')` of `R^∞` be
relatively compact for `ρ' < ρ` (`hball`, and `IsOpenUnscathed` clause 1), and let every point of
`B(z, ρ)` be a point `K.lim(p, t₀)` of an atlas member (`hatlas`, from R1). Then along one
subsequence `κ` every `ψ'_{κ k}(y)`, `y ∈ B(y₀, ρ)`, converges within `𝔉` to such a member point,
which lies in `B(z, ρ)`. Radius induction: if `B(y₀, s)` converges along a further subsequence of
every subsequence, R7 gives one, the limits lie in `B(z, s)`, and R6 at those points with the
length-space step reaches `B(y₀, s + ε/2)`. Label **P**. -/
theorem exists_strictMono_pointConvergesWithin_riemannianBallOf
    [TopologicalSpace.SeparableSpace Q] {H : ℝ≥0} (hS : Setting P C J H)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P) {σ₀ : ℝ} (hσ₀ : σ₀ ∈ Ioo a b) (y₀ : Q)
    (z : (P none).flow.regularPart)
    (hbase : C.PointConvergesWithin
      (fun o => (extend (z : (P none).flow.SpaceTime) (fun k => (chart' k).toSpaceTime
        (ι' k y₀, ⟨_, htimes k σ₀ (Ioo_subset_Icc_self hσ₀)⟩)) o).time)
      (fun o => (extend (z : (P none).flow.SpaceTime) (fun k => (chart' k).toSpaceTime
        (ι' k y₀, ⟨_, htimes k σ₀ (Ioo_subset_Icc_self hσ₀)⟩)) o).point) J)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ∀ ρ' < ρ, IsCompact (closure (riemannianBallOf (g' σ₀) y₀ ρ')))
    (hcpt : ∀ ρ' < ρ, IsCompact (closure (((↑) : (regularSpacetime hI hIn hcompat none).slice
      ((regularSpacetime hI hIn hcompat none).time z) → (P none).flow.regularPart) ⁻¹'
        (regularSpacetime hI hIn hcompat none).sliceBall z ρ')))
    (hatlas : ∀ x ∈ (regularSpacetime hI hIn hcompat none).sliceBall z ρ,
      ∃ K : ConvergenceChart P C J, ∃ p : K.lim.Carrier,
        ∃ ht : τInf + σ₀ ∈ interior K.lim.times,
          K.lim.toSpaceTime (p, ⟨_, interior_subset ht⟩) = (x : (P none).flow.SpaceTime)) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∀ y ∈ riemannianBallOf (g' σ₀) y₀ ρ,
      ∃ K : ConvergenceChart P C J, ∃ p : K.lim.Carrier,
        ∃ ht : τInf + σ₀ ∈ interior K.lim.times,
        (C.reindex (Option.map κ)).PointConvergesWithin
          (fun o => (extend (P := fun o => P (o.map κ))
            (K.lim.toSpaceTime (p, ⟨_, interior_subset ht⟩))
            (fun k => (chart' (κ k)).toSpaceTime (ι' (κ k) y,
              ⟨_, htimes (κ k) σ₀ (Ioo_subset_Icc_self hσ₀)⟩)) o).time)
          (fun o => (extend (P := fun o => P (o.map κ))
            (K.lim.toSpaceTime (p, ⟨_, interior_subset ht⟩))
            (fun k => (chart' (κ k)).toSpaceTime (ι' (κ k) y,
              ⟨_, htimes (κ k) σ₀ (Ioo_subset_Icc_self hσ₀)⟩)) o).point) J ∧
        K.lim.toSpaceTime (p, ⟨_, interior_subset ht⟩) ∈
          Subtype.val '' (regularSpacetime hI hIn hcompat none).sliceBall z ρ := by
  have hσ₀I : σ₀ ∈ Icc a b := Ioo_subset_Icc_self hσ₀
  set 𝓢 := regularSpacetime hI hIn hcompat none with h𝓢
  obtain ⟨K₀, p₀, ht₀, hz₀⟩ := hatlas z (𝓢.mem_sliceBall_self hρ)
  have hbz : ∀ κ : ℕ → ℕ, StrictMono κ →
      (C.reindex (Option.map κ)).PointConvergesWithin
        (fun o => (extend (P := fun o => P (o.map κ)) (z : (P none).flow.SpaceTime)
          (fun k => (chart' (κ k)).toSpaceTime (ι' (κ k) y₀,
            ⟨_, htimes (κ k) σ₀ (Ioo_subset_Icc_self hσ₀)⟩)) o).time)
        (fun o => (extend (P := fun o => P (o.map κ)) (z : (P none).flow.SpaceTime)
          (fun k => (chart' (κ k)).toSpaceTime (ι' (κ k) y₀,
            ⟨_, htimes (κ k) σ₀ (Ioo_subset_Icc_self hσ₀)⟩)) o).point) J :=
    fun κ hκ => (pointConvergesWithin_congr (extend_comp κ _ _) J).mp (hbase.comp_strictMono hκ)
  -- every `y ∈ B(y₀, ρ)` converges along a further subsequence of every subsequence
  have hG : ∀ y ∈ riemannianBallOf (g' σ₀) y₀ ρ, ∀ κ : ℕ → ℕ, StrictMono κ →
      ∃ κ' : ℕ → ℕ, StrictMono κ' ∧ ∃ K : ConvergenceChart P C J, ∃ p : K.lim.Carrier,
        ∃ ht : τInf + σ₀ ∈ interior K.lim.times,
          (C.reindex (Option.map (κ ∘ κ'))).PointConvergesWithin
            (fun o => (extend (P := fun o => P (o.map (κ ∘ κ')))
              (K.lim.toSpaceTime (p, ⟨_, interior_subset ht⟩))
              (fun k => (chart' (κ (κ' k))).toSpaceTime (ι' (κ (κ' k)) y,
                ⟨_, htimes (κ (κ' k)) σ₀ (Ioo_subset_Icc_self hσ₀)⟩)) o).time)
            (fun o => (extend (P := fun o => P (o.map (κ ∘ κ')))
              (K.lim.toSpaceTime (p, ⟨_, interior_subset ht⟩))
              (fun k => (chart' (κ (κ' k))).toSpaceTime (ι' (κ (κ' k)) y,
                ⟨_, htimes (κ (κ' k)) σ₀ (Ioo_subset_Icc_self hσ₀)⟩)) o).point) J := by
    intro y hy
    -- a radius `ρ' < ρ` with `y ∈ B(y₀, ρ')`
    have hlt : riemannianEDistOf (g' σ₀) y₀ y < ENNReal.ofReal ρ := hy
    have hd := ENNReal.toReal_lt_of_lt_ofReal hlt
    have hd0 : 0 ≤ (riemannianEDistOf (g' σ₀) y₀ y).toReal := ENNReal.toReal_nonneg
    obtain ⟨ρ', hρ'0, hρ', hyρ'⟩ : ∃ ρ', 0 < ρ' ∧ ρ' < ρ ∧ y ∈ riemannianBallOf (g' σ₀) y₀ ρ' :=
      ⟨((riemannianEDistOf (g' σ₀) y₀ y).toReal + ρ) / 2, by linarith, by linarith,
        (ENNReal.ofReal_toReal (ne_top_of_lt hlt)).symm.trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))⟩
    have hsub : ∀ y ∈ riemannianBallOf (g' σ₀) y₀ ρ', riemannianClosedBallOf (g' σ₀) y
        ((ρ - ρ') / 4) ⊆ closure (riemannianBallOf (g' σ₀) y₀ ((ρ' + ρ) / 2)) := fun y hy w hw =>
      subset_closure <| calc
        riemannianEDistOf (g' σ₀) y₀ w ≤ riemannianEDistOf (g' σ₀) y₀ y +
            riemannianEDistOf (g' σ₀) y w := riemannianEDistOf_triangle _ _ _ _
        _ < ENNReal.ofReal ρ' + ENNReal.ofReal ((ρ - ρ') / 4) :=
            ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw) hy hw
        _ ≤ ENNReal.ofReal ((ρ' + ρ) / 2) := by
            rw [← ENNReal.ofReal_add hρ'0.le (by linarith)]
            exact ENNReal.ofReal_le_ofReal (by linarith)
    obtain ⟨ε, hε, hR6⟩ := exists_pos_pointConvergesWithin_of_isCompact g' τ τInf hτ chart' ι'
      htimes hinj hld hmetric hσ₀I (hball ((ρ' + ρ) / 2) (by linarith))
      (by linarith : 0 < (ρ - ρ') / 4)
      ((hcpt ρ' hρ').image (continuous_subtype_val.comp continuous_subtype_val)) (by
        rintro _ ⟨w, hw, rfl⟩
        exact hatlas w.1 (𝓢.closure_sliceBall_subset hρ' hw))
    have hinΛ : ∀ s ≤ ρ', ∀ x ∈ Subtype.val '' 𝓢.sliceBall z s, x ∈
        (Subtype.val ∘ Subtype.val) '' closure (((↑) : 𝓢.slice (𝓢.time z) →
          (P none).flow.regularPart) ⁻¹' 𝓢.sliceBall z ρ') := by
      rintro s hs _ ⟨w, hw, rfl⟩
      exact ⟨⟨w, hw.1⟩, subset_closure (𝓢.sliceBall_mono z hs hw), rfl⟩
    -- the radius induction
    have hind : ∀ n : ℕ, ∀ y ∈ riemannianBallOf (g' σ₀) y₀ (min ((n + 1) * (ε / 2)) ρ'),
        ∀ κ : ℕ → ℕ, StrictMono κ → ∃ κ' : ℕ → ℕ, StrictMono κ' ∧ ∃ K : ConvergenceChart P C J,
          ∃ p : K.lim.Carrier, ∃ ht : τInf + σ₀ ∈ interior K.lim.times,
            (C.reindex (Option.map (κ ∘ κ'))).PointConvergesWithin
              (fun o => (extend (P := fun o => P (o.map (κ ∘ κ')))
                (K.lim.toSpaceTime (p, ⟨_, interior_subset ht⟩))
                (fun k => (chart' (κ (κ' k))).toSpaceTime (ι' (κ (κ' k)) y,
                  ⟨_, htimes (κ (κ' k)) σ₀ (Ioo_subset_Icc_self hσ₀)⟩)) o).time)
              (fun o => (extend (P := fun o => P (o.map (κ ∘ κ')))
                (K.lim.toSpaceTime (p, ⟨_, interior_subset ht⟩))
                (fun k => (chart' (κ (κ' k))).toSpaceTime (ι' (κ (κ' k)) y,
                  ⟨_, htimes (κ (κ' k)) σ₀ (Ioo_subset_Icc_self hσ₀)⟩)) o).point) J := by
      intro n
      induction n with
      | zero =>
        intro y hy κ hκ
        have hy₀ : y₀ ∈ riemannianBallOf (g' σ₀) y₀ ρ' := by
          change riemannianEDistOf _ y₀ y₀ < _
          rw [riemannianEDistOf_self]
          exact ENNReal.ofReal_pos.2 hρ'0
        exact hR6 κ hκ y₀ y (hsub y₀ hy₀) (lt_of_lt_of_le
          (show riemannianEDistOf (g' σ₀) y₀ y < _ from hy) (ENNReal.ofReal_le_ofReal
          ((min_le_left _ _).trans (by push_cast; linarith)))) _
          (hinΛ ρ' le_rfl _ ⟨z, 𝓢.mem_sliceBall_self hρ'0, rfl⟩) (hbz κ hκ)
      | succ n ih =>
        intro y' hy' κ hκ
        have hs : 0 < min ((n + 1) * (ε / 2)) ρ' := lt_min (by positivity) hρ'0
        have hmin : min ((((n + 1 : ℕ) : ℝ) + 1) * (ε / 2)) ρ' ≤
            min (((n : ℝ) + 1) * (ε / 2)) ρ' + ε / 2 := by
          push_cast
          rcases le_total (((n : ℝ) + 1) * (ε / 2)) ρ' with h | h
          · rw [min_eq_left h]
            exact (min_le_left _ _).trans (le_of_eq (by ring))
          · rw [min_eq_right h]
            exact (min_le_right _ _).trans (by linarith)
        obtain ⟨κ₁, hκ₁, hall⟩ := exists_strictMono_pointConvergesWithin_of_isOpen g' τ τInf hτ
          chart' ι' htimes hinj hld hmetric hS hσ₀
          (LocalFlowLimitAdapter.isOpen_riemannianBallOf _ _ _) ih hκ
        obtain ⟨y, hy, hyy'⟩ := exists_riemannianEDistOf_lt_of_lt_add (g' σ₀) hs (half_pos hε)
          (lt_of_lt_of_le (show riemannianEDistOf (g' σ₀) y₀ y' < _ from hy')
            (ENNReal.ofReal_le_ofReal hmin))
        obtain ⟨K, p, ht, hc, hmem⟩ := mem_sliceBall_of_forall_pointConvergesWithin g' τ τInf hτ
          chart' ι' htimes hinj hld hmetric hS hI hIn hcompat hσ₀ (hκ.comp hκ₁) y₀ hall z K₀ p₀
          ht₀ hz₀ (hbz _ (hκ.comp hκ₁)) y hy
        obtain ⟨κ₂, hκ₂, K', p', ht', hc'⟩ := hR6 (κ ∘ κ₁) (hκ.comp hκ₁) y y'
          (hsub y (lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal (min_le_right _ _))))
          (hyy'.trans ((ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self hε))) _
          (hinΛ _ (min_le_right _ _) _ hmem) hc
        exact ⟨κ₁ ∘ κ₂, hκ₁.comp hκ₂, K', p', ht', hc'⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (ρ' / (ε / 2))
    have hρn : min (((n : ℝ) + 1) * (ε / 2)) ρ' = ρ' := min_eq_right (by
      have := (div_lt_iff₀ (half_pos hε)).1 hn
      nlinarith)
    exact hind n y (by rw [hρn]; exact hyρ')
  obtain ⟨κ, hκ, hall⟩ := exists_strictMono_pointConvergesWithin_of_isOpen g' τ τInf hτ chart' ι'
    htimes hinj hld hmetric hS hσ₀ (LocalFlowLimitAdapter.isOpen_riemannianBallOf _ _ _) hG
    strictMono_id
  exact ⟨κ, hκ, mem_sliceBall_of_forall_pointConvergesWithin g' τ τInf hτ chart' ι' htimes hinj
    hld hmetric hS hI hIn hcompat hσ₀ hκ y₀ hall z K₀ p₀ ht₀ hz₀ (hbz κ hκ)⟩

end Stage

end Bamler.MetricFlow.SmoothConvergence
