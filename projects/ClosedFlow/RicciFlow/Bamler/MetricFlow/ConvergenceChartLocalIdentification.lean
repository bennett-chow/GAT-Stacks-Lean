/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartLocalIdentificationGeneric
import RicciFlow.Bamler.MetricFlow.ConvergenceChartSubseq
import RicciFlow.Bamler.MetricFlow.LocalLimitW1Convergence
import RicciFlow.Bamler.MetricFlow.RegularSliceDistance
import RicciFlow.Bamler.MetricFlow.RegularPartIntrinsicBall
import RicciFlow.Bamler.MetricFlow.SliceBallDimension
import RicciFlow.Bamler.Spacetime.RegularPartUnconditional
import RicciFlow.Bamler.Spacetime.FlowBox
import RicciFlow.Bamler.Spacetime.MyersSteenrodLocal
import RicciFlow.Geometry.Manifold.IsolatedPoints
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitAdapterVolume
import DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorphDistance
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
/-! # Claim 9.24.1, the local core (lane B3)

`ConvergenceChart.local_identification` (Bamler, *Compactness theory of the space of super Ricci
flows*, Theorem 9.24, proof of Claim 9.24.1, TeX l.6232–6275, in the atlas form with the V-9
corrections): a second local limit, whose base points converge within `𝔉` to a point of an atlas
member `K` at an interior time, is identified near the base point with `K` by a smooth injective
isometry `χ`, along a further subsequence `κ`. Statement verbatim from scout S-924B's probe
(Part 3, "B3"), in this namespace; the proof follows S-924B §2 "B3" with the generic lemmas of
`ConvergenceChartLocalIdentificationGeneric`.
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

attribute [local instance] borelOf

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **Claim 9.24.1, locally** (Theorem 9.24, proof of Claim 9.24.1, TeX l.6232–6275; scout
S-924B §2 "B3", statement verbatim from the S-924B probe). A second local limit (manifold `Q`,
flow `g'` on the relative window `[a, b]`, stage charts `chart' k` with injective local
diffeomorphisms `ι' k`, offsets `τ k → τ∞`, metric convergence in F0's format), whose base
points `ψ'_k(y₀, σ₀)` converge within `𝔉` to `K.lim(p₀, τ∞ + σ₀)` at an interior chart time, is
identified with the atlas member `K` near `(y₀, σ₀)`: along a further subsequence `κ` there are
`W ∋ y₀`, `δ > 0` and a smooth injective `χ` with `χ^* g^∞_{τ∞+σ} = g'_σ`, (b)
`ψ'_{κ k}(y, σ) → K.lim(χ y, τ∞ + σ)` within `𝔉`, and (a) every locally uniform limit of the
canonical stage densities read through `ψ'` is `v^∞ ∘ K.lim ∘ χ`.

Proof (S-924B §2 "B3"): the dimension of `Q` is that of `K.lim` (`K.converges_iff` at the base
point); by stability of convergence under small slice perturbations
(`PointConvergesWithin.of_tendsto_edist`) and `K.converges_iff` along every subsequence, the
stage points `ψ'_k(y, τ_k + σ₀)` lie in the stage charts of `K` uniformly on a ball, giving maps
`h_k = T k`; they are time independent (H-concentration, `toSpaceTime_eq_of_transitions-
TimeIndependent`) and local isometries of the pulled-back metrics
(`RegularChart.transition_isometry`), hence uniformly bi-Lipschitz; Arzelà–Ascoli
(`exists_subseq_tendsto_of_riemannianEDistOf_le`) gives `κ` and `χ`, which preserves distances
locally, hence is a smooth isometry (local Myers–Steenrod; dimension `0` separately). (b) is
`K.converges_iff` along `κ`; (a) is the density line `nonterminalDensity_tendsto` composed with
the convergent coordinates, with the continuity of the limit density
(`RegularChart.continuousAt_pullFun_nonterminalDensity`). V-9 (Claim 2): `v^i ∘ ψ'_i → v'`
fails at `t_max`, so the window sits at interior times of `K.lim` (`hint`) and (a) uses the
canonical densities there; S-924B (finding 2): (b) holds only along a subsequence `κ` and the
identification is local (stage charts may differ from `K`'s by isometries of the limit).
Label **C given** its hypotheses (statement-level). -/
theorem ConvergenceChart.local_identification {H : ℝ≥0} (hS : Setting P C J H)
    (K : ConvergenceChart P C J)
    {m : ℕ} {Q : Type w} [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Q]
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
    (y₀ : Q) (p₀ : K.lim.Carrier) (σ₀ : ℝ) (hσ₀ : σ₀ ∈ Ioo a b)
    (hint : τInf + σ₀ ∈ interior K.lim.times)
    (hbase : ∃ xs : ∀ k, (P (some k)).flow.SpaceTime,
      (∀ k (h : τ k + σ₀ ∈ (chart' k).times), xs k = (chart' k).toSpaceTime (ι' k y₀, ⟨_, h⟩)) ∧
      C.PointConvergesWithin
        (fun o => (extend (K.lim.toSpaceTime (p₀, ⟨τInf + σ₀, interior_subset hint⟩)) xs o).time)
        (fun o => (extend (K.lim.toSpaceTime (p₀, ⟨τInf + σ₀, interior_subset hint⟩)) xs o).point)
        J) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ W : Set Q, IsOpen W ∧ y₀ ∈ W ∧ ∃ δ : ℝ, 0 < δ ∧
      Ioo (σ₀ - δ) (σ₀ + δ) ⊆ Ioo a b ∧
      (∀ σ ∈ Ioo (σ₀ - δ) (σ₀ + δ), τInf + σ ∈ interior K.lim.times) ∧
      ∃ χ : Q → K.lim.Carrier, χ y₀ = p₀ ∧ ContMDiffOn (𝓡 m) (𝓡 K.lim.dim) ∞ χ W ∧ InjOn χ W ∧
        -- `χ` is isometric at every time of the window
        (∀ σ ∈ Ioo (σ₀ - δ) (σ₀ + δ), ∀ y ∈ W, ∀ e₁ e₂ : TangentSpace (𝓡 m) y,
          (K.lim.metric (τInf + σ)).inner (χ y) (mfderiv (𝓡 m) (𝓡 K.lim.dim) χ y e₁)
              (mfderiv (𝓡 m) (𝓡 K.lim.dim) χ y e₂) = (g' σ).inner y e₁ e₂) ∧
        -- Claim 9.24.1(b), locally, along `κ`
        (∀ y ∈ W, ∀ σ ∈ Ioo (σ₀ - δ) (σ₀ + δ), ∀ hσ : τInf + σ ∈ K.lim.times,
          ∀ xs : ∀ k, (P (some k)).flow.SpaceTime,
          (∀ k (h : τ k + σ ∈ (chart' k).times), xs k = (chart' k).toSpaceTime (ι' k y, ⟨_, h⟩)) →
          (C.reindex (Option.map κ)).PointConvergesWithin
            (fun o => (extend (P := fun o => P (o.map κ)) (K.lim.toSpaceTime (χ y, ⟨_, hσ⟩))
              (fun k => xs (κ k)) o).time)
            (fun o => (extend (P := fun o => P (o.map κ)) (K.lim.toSpaceTime (χ y, ⟨_, hσ⟩))
              (fun k => xs (κ k)) o).point) J) ∧
        -- Claim 9.24.1(a), locally: `v' = v^∞ ∘ K.lim ∘ χ` (canonical densities)
        (∀ v' : ℝ × Q → ℝ,
          TendstoLocallyUniformlyOn (fun k z => pullFun (chart' k) (ι' k)
              (nonterminalDensity (hS.ordConnected_times (some k)) (P (some k)).conjugate)
              (τ k + z.1, z.2)) v' atTop (Ioo a b ×ˢ univ) →
          ∀ y ∈ W, ∀ σ ∈ Ioo (σ₀ - δ) (σ₀ + δ), ∀ hσ : τInf + σ ∈ K.lim.times,
            v' (σ, y) = nonterminalDensity (hS.ordConnected_times none) (P none).conjugate
              (K.lim.toSpaceTime (χ y, ⟨_, hσ⟩))) := by
  have hσ₀I : σ₀ ∈ Icc a b := Ioo_subset_Icc_self hσ₀
  obtain ⟨xs, hxs, hconv⟩ := hbase
  obtain rfl : xs = fun k => (chart' k).toSpaceTime (ι' k y₀, ⟨_, htimes k σ₀ hσ₀I⟩) :=
    funext fun k => hxs k _
  obtain ⟨q, hqev, hq⟩ := (K.convergesIff_self p₀ ⟨_, interior_subset hint⟩ _).1 hconv
  -- the dimension of `Q` is that of the limit chart
  obtain ⟨k₁, ⟨_, -, hqeq⟩, -, -, hldk⟩ := (hqev.and K.eventually_embedding).exists
  obtain rfl : m = K.lim.dim := (dim_eq_of_isLocalDiffeomorphAt (hld k₁ y₀)).trans
    ((RegularChart.dim_eq_of_toSpaceTime_eq_of_mem _ _ _ _ hqeq).symm.trans
      (dim_eq_of_isLocalDiffeomorphAt (hldk p₀)).symm)
  -- the time window
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.isOpen_iff.mp isOpen_Ioo σ₀ hσ₀
  obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.isOpen_iff.mp isOpen_interior _ hint
  obtain ⟨δ, hδ, hδ₁, hδ₂⟩ : ∃ δ : ℝ, 0 < δ ∧ 4 * δ ≤ ε₁ ∧ 4 * δ ≤ ε₂ :=
    ⟨min ε₁ ε₂ / 4, div_pos (lt_min hε₁ hε₂) (by norm_num), by linarith [min_le_left ε₁ ε₂],
      by linarith [min_le_right ε₁ ε₂]⟩
  have hwa : ∀ σ, σ₀ - 3 * δ ≤ σ → σ ≤ σ₀ + 3 * δ → σ ∈ Ioo a b := fun σ h1 h2 =>
    hb₁ (by rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith)
  have hwl : ∀ s, τInf + σ₀ - 3 * δ ≤ s → s ≤ τInf + σ₀ + 3 * δ → s ∈ interior K.lim.times :=
    fun s h1 h2 =>
      hb₂ (by rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith)
  have hwI : ∀ σ ∈ Icc (σ₀ - 2 * δ) (σ₀ + 2 * δ), σ ∈ Icc a b := fun σ hσ =>
    Ioo_subset_Icc_self (hwa σ (by linarith [hσ.1]) (by linarith [hσ.2]))
  have hσ₀w : σ₀ ∈ Icc (σ₀ - 2 * δ) (σ₀ + 2 * δ) := ⟨by linarith, by linarith⟩
  -- compact balls around the base points, and the maps `ι' k` as partial diffeomorphisms
  obtain ⟨ρ, hρ, hC₀, -⟩ :=
    Geometry.Metric.exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds
      (K.lim.metric (τInf + σ₀)) p₀ univ_mem
  obtain ⟨R, hR, hL₀, -⟩ :=
    Geometry.Metric.exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds
      (g' σ₀) y₀ univ_mem
  have : Nonempty Q := ⟨y₀⟩
  have : Nonempty K.lim.Carrier := ⟨p₀⟩
  let Fι : ∀ k, PartialDiffeomorph (𝓡 K.lim.dim) (𝓡 (chart' k).dim) Q (chart' k).Carrier ∞ :=
    fun k => partialDiffeomorphOfInjOnOpen (ι' k) isOpen_univ ((hld k).isLocalDiffeomorphOn _)
      (hinj k).injOn
  have hup : ∀ᶠ j in atTop, ∀ z ∈ riemannianClosedBallOf (g' σ₀) y₀ R,
      ∀ v : TangentSpace (𝓡 K.lim.dim) z, ((chart' j).metric (τ j + σ₀)).inner (ι' j z)
        (mfderiv (𝓡 K.lim.dim) (𝓡 (chart' j).dim) (ι' j) z v)
        (mfderiv (𝓡 K.lim.dim) (𝓡 (chart' j).dim) (ι' j) z v) ≤ 2 ^ 2 * (g' σ₀).inner z v v := by
    filter_upwards [hmetric _ hL₀ 0 (1 - 4⁻¹) (by norm_num)] with j hj z hz v
    have h := (inner_comparison_of_metricDerivNormSupOn_lt hL₀ (by norm_num : (1 : ℝ) < 4)
      (hj σ₀ hσ₀I) hz v).2
    rw [localPullMetric_inner] at h
    calc _ ≤ 4 * (g' σ₀).inner z v v := h
      _ = 2 ^ 2 * (g' σ₀).inner z v v := by norm_num
  -- S-924B step 1: the stage points near `ψ'_k(y₀, σ₀)` lie in the stage charts of `K`,
  -- uniformly on a ball (by contradiction, along subsequences)
  have hdom : ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ᶠ k in atTop, ∀ y : Q,
      riemannianEDistOf (I := 𝓡 K.lim.dim) (g' σ₀) y₀ y < ENNReal.ofReal R₀ →
      ∃ q' : K.lim.Carrier,
        riemannianEDistOf (I := 𝓡 K.lim.dim) (K.lim.metric (τInf + σ₀)) p₀ q' < ENNReal.ofReal ρ ∧
        ∃ h : τ k + σ₀ ∈ (K.chart k).times, (K.chart k).toSpaceTime (K.toCarrier k q', ⟨_, h⟩) =
          (chart' k).toSpaceTime (ι' k y, ⟨_, htimes k σ₀ hσ₀I⟩) := by
    refine Filter.exists_pos_eventually_forall_of_forall_strictMono
      (fun r y => riemannianEDistOf (I := 𝓡 K.lim.dim) (g' σ₀) y₀ y < ENNReal.ofReal r) _
      fun κ hκ x hx => ?_
    have hc1 := (pointConvergesWithin_congr (extend_comp κ
      (K.lim.toSpaceTime (p₀, ⟨_, interior_subset hint⟩)) _) J).mp (hconv.comp_strictMono hκ)
    have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2)
      rwa [mul_zero, ENNReal.ofReal_zero] at this
    have hd : Tendsto (fun n => edist
        ((chart' (κ n)).slice ⟨_, htimes (κ n) σ₀ hσ₀I⟩ (ι' (κ n) (x n)))
        ((chart' (κ n)).slice ⟨_, htimes (κ n) σ₀ hσ₀I⟩ (ι' (κ n) y₀))) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [hκ.tendsto_atTop.eventually hup,
        tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hR)] with n hn hnR
      refine (RegularChart.edist_slice_le_riemannianEDistOf _ _ _ _).trans ?_
      rw [riemannianEDistOf_comm, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact (PDE.RicciFlow.Perelman.KappaSolutions.edistOf_map_le_of_metric_upper_on_ball _ _
        (Fι (κ n)) y₀ (x n) hR zero_lt_two (fun _ _ => mem_univ _) hn
        ((hx n).trans ((ENNReal.ofReal_lt_ofReal_iff hR).2 hnR))).trans
        (mul_le_mul' le_rfl (hx n).le)
    let x' : ∀ o : Option ℕ, (P (o.map κ)).flow.Slice ((extend (P := fun o => P (o.map κ))
        (K.lim.toSpaceTime (p₀, ⟨_, interior_subset hint⟩)) (fun k => (chart' (κ k)).toSpaceTime
          (ι' (κ k) y₀, ⟨_, htimes (κ k) σ₀ hσ₀I⟩)) o).time) := fun o => match o with
      | none => (K.lim.toSpaceTime (p₀, ⟨_, interior_subset hint⟩)).point
      | some n => (chart' (κ n)).slice ⟨_, htimes (κ n) σ₀ hσ₀I⟩ (ι' (κ n) (x n))
    have hc2 := (pointConvergesWithin_congr (F := fun o => (P (o.map κ)).flow)
      (X := fun o => ⟨_, x' o⟩) (Y := extend (P := fun o => P (o.map κ))
        (K.lim.toSpaceTime (p₀, ⟨_, interior_subset hint⟩))
        (fun n => (chart' (κ n)).toSpaceTime (ι' (κ n) (x n), ⟨_, htimes (κ n) σ₀ hσ₀I⟩)))
      (funext fun o => by cases o <;> rfl) J).mp (hc1.of_tendsto_edist (x' := x') rfl hd)
    obtain ⟨q'', hq''ev, hq''⟩ := (K.converges_iff κ hκ p₀ ⟨_, interior_subset hint⟩ _).mp hc2
    obtain ⟨k, ⟨hk1, -, hk2⟩, hk3⟩ := (hq''ev.and (hq''.fst_nhds.eventually
      (eventually_riemannianEDistOf_lt (K.lim.metric (τInf + σ₀)) p₀
        (ENNReal.ofReal_pos.2 hρ)))).exists
    have htk : (q'' k).2 = τ (κ k) + σ₀ := by
      simpa only [RegularChart.toSpaceTime_time] using congrArg (fun z => (z.time : ℝ)) hk2
    exact ⟨k, (q'' k).1, hk3, htk ▸ hk1, (congrArg (fun u : (K.chart (κ k)).times =>
      (K.chart (κ k)).toSpaceTime (K.toCarrier (κ k) (q'' k).1, u)) (Subtype.ext htk.symm :
        (⟨_, htk ▸ hk1⟩ : (K.chart (κ k)).times) = ⟨_, hk1⟩)).trans hk2⟩
  obtain ⟨R₀, hR₀, hdomev⟩ := hdom
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hdomev.and (K.eventually_embedding.and
    ((hτ.eventually (Ioo_mem_nhds (by linarith : τInf - δ < τInf)
      (by linarith : τInf < τInf + δ))).and hqev)))
  choose! T hT using fun k (hk : N ≤ k) => (hN k hk).1
  set U := riemannianBallOf (I := 𝓡 K.lim.dim) (g' σ₀) y₀ R₀
  have hUo : IsOpen U := LocalFlowLimitAdapter.isOpen_riemannianBallOf _ _ _
  have hy₀U : y₀ ∈ U := by
    change riemannianEDistOf _ y₀ y₀ < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 hR₀
  -- S-924B step 2: the maps `T k` are time independent and isometric for the pulled metrics
  have hKint : ∀ k, N ≤ k → ∀ σ ∈ Icc (σ₀ - 2 * δ) (σ₀ + 2 * δ),
      τ k + σ ∈ interior K.lim.times := fun k hk σ hσ =>
    hwl _ (by linarith [(hN k hk).2.2.1.1, hσ.1]) (by linarith [(hN k hk).2.2.1.2, hσ.2])
  have hKt : ∀ k, N ≤ k → ∀ σ ∈ Icc (σ₀ - 2 * δ) (σ₀ + 2 * δ), τ k + σ ∈ (K.chart k).times :=
    fun k hk σ hσ => (hN k hk).2.1.1 (interior_subset (hKint k hk σ hσ))
  have hTI : ∀ k, N ≤ k → ∀ y ∈ U, ∀ σ ∈ Icc (σ₀ - 2 * δ) (σ₀ + 2 * δ),
      ∀ (h₁ : τ k + σ ∈ (chart' k).times) (h₂ : τ k + σ ∈ (K.chart k).times),
      (chart' k).toSpaceTime (ι' k y, ⟨_, h₁⟩) =
        (K.chart k).toSpaceTime (K.toCarrier k (T k y), ⟨_, h₂⟩) := by
    intro k hk y hy σ hσ h₁ h₂
    obtain ⟨_, h0⟩ := (hT k hk y hy).2
    have hOT : ∀ {o : Option ℕ} (φ : (P o).flow.RegularChart) {s : ℝ}, s ∈ interior φ.times →
        s ∈ φ.openTimes := by
      intro _ _ _ h
      exact ⟨interior_subset h, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp h)⟩
    have hsub : Ioo (τ k + (σ₀ - 3 * δ)) (τ k + (σ₀ + 3 * δ)) ⊆ (chart' k).times :=
      fun s' hs' => by
        simpa using htimes k (s' - τ k) (Ioo_subset_Icc_self
          (hwa _ (by linarith [hs'.1]) (by linarith [hs'.2])))
    have hmem : Icc (τ k + (σ₀ - 2 * δ)) (τ k + (σ₀ + 2 * δ)) ⊆
        (chart' k).openTimes ∩ (K.chart k).openTimes := fun s hs =>
      ⟨hOT _ (interior_maximal hsub isOpen_Ioo ⟨by linarith [hs.1], by linarith [hs.2]⟩),
        hOT _ (interior_mono (hN k hk).2.1.1 (hwl s (by linarith [hs.1, (hN k hk).2.2.1.1])
          (by linarith [hs.2, (hN k hk).2.2.1.2])))⟩
    exact RegularChart.toSpaceTime_eq_of_transitionsTimeIndependent
      (IsHConcentrated.transitionsTimeIndependent (hS.hConcentrated _)) _ _
      (fun s hs => (hmem hs).1) (fun s hs => (hmem hs).2) (s₀ := τ k + σ₀)
      ⟨by linarith, by linarith⟩ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ h0.symm
  have hG2 := fun k (hk : N ≤ k) σ (hσ : σ ∈ Icc (σ₀ - 2 * δ) (σ₀ + 2 * δ)) =>
    RegularChart.transition_isometry (chart' k) (K.chart k) (hld k) (hN k hk).2.1.2.2
      (hN k hk).2.1.2.1 (htimes k σ (hwI σ hσ)) (hKt k hk σ hσ) (h := T k) hUo
      (fun y hy => hTI k hk y hy σ hσ _ _)
  have hTinj : ∀ k, N ≤ k → InjOn (T k) U := fun k hk y hy y' hy' he =>
    hinj k (congrArg Prod.fst ((chart' k).injective_toSpaceTime
      ((hTI k hk y hy σ₀ hσ₀w (htimes k σ₀ hσ₀I) (hKt k hk σ₀ hσ₀w)).trans (by
        rw [he]; exact (hTI k hk y' hy' σ₀ hσ₀w (htimes k σ₀ hσ₀I) (hKt k hk σ₀ hσ₀w)).symm))))
  -- S-924B step 3: quadratic and distance bounds for `T k`, with factors tending to `1`
  have hquad : ∀ σ ∈ Icc (σ₀ - 2 * δ) (σ₀ + 2 * δ), ∀ L : Set Q, IsCompact L → L ⊆ U →
      ∀ c : ℝ, 1 < c → ∀ᶠ k in atTop, N ≤ k ∧ ∀ z ∈ L, ∀ v : TangentSpace (𝓡 K.lim.dim) z,
        (g' σ).inner z v v ≤ c * (K.lim.metric (τInf + σ)).inner (T k z)
          (mfderiv (𝓡 K.lim.dim) (𝓡 K.lim.dim) (T k) z v)
          (mfderiv (𝓡 K.lim.dim) (𝓡 K.lim.dim) (T k) z v) ∧
        (K.lim.metric (τInf + σ)).inner (T k z) (mfderiv (𝓡 K.lim.dim) (𝓡 K.lim.dim) (T k) z v)
          (mfderiv (𝓡 K.lim.dim) (𝓡 K.lim.dim) (T k) z v) ≤ c * (g' σ).inner z v v := by
    intro σ hσ L hL hLU c hc
    obtain ⟨e, he0, he1, he2⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ 7 * e ≤ c - 1 :=
      ⟨min 1 ((c - 1) / 7), lt_min one_pos (by linarith), min_le_left _ _,
        by linarith [min_le_right 1 ((c - 1) / 7)]⟩
    have hl : 1 < 1 + e := by linarith
    have hl3 : (1 + e) * ((1 + e) * (1 + e)) ≤ c := by
      nlinarith [mul_le_mul_of_nonneg_left he1 he0.le,
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he1 he0.le) he0.le]
    have hε : 0 < 1 - (1 + e)⁻¹ := by have := inv_lt_one_of_one_lt₀ hl; linarith
    have hl0 : (0 : ℝ) ≤ 1 + e := by linarith
    have key : ∀ {x y z w : ℝ}, 0 ≤ w → x ≤ (1 + e) * y → y ≤ (1 + e) * z →
        z ≤ (1 + e) * w → x ≤ c * w := fun {x y z w} hw h1 h2 h3 =>
      calc x ≤ (1 + e) * y := h1
        _ ≤ (1 + e) * ((1 + e) * ((1 + e) * w)) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 hl0)) hl0
        _ = (1 + e) * ((1 + e) * (1 + e)) * w := by ring
        _ ≤ c * w := mul_le_mul_of_nonneg_right hl3 hw
    have hσint : τInf + σ ∈ interior K.lim.times :=
      hwl _ (by linarith [hσ.1]) (by linarith [hσ.2])
    filter_upwards [eventually_ge_atTop N, hmetric L hL 0 _ hε,
      K.metric_tendsto _ hC₀ (τInf + σ₀ - 3 * δ) (τInf + σ₀ + 3 * δ)
        (fun s hs => interior_subset (hwl s hs.1 hs.2)) 0 _ hε,
      (hτ.add_const σ).eventually (K.lim.isRicciFlowOn.eventually_inner_comparison hσint hC₀ hl)]
      with k hk h1 ⟨hn, h3⟩ h4
    refine ⟨hk, fun z hz v => ?_⟩
    have hTz : T k z ∈ riemannianClosedBallOf (K.lim.metric (τInf + σ₀)) p₀ ρ :=
      (hT k hk z (hLU hz)).1.le
    obtain ⟨a1, a2⟩ := inner_comparison_of_metricDerivNormSupOn_lt hL hl (h1 σ (hwI σ hσ)) hz v
    obtain ⟨b1, b2⟩ := inner_comparison_of_metricDerivNormSupOn_lt hC₀ hl
      (h3 (τ k + σ) ⟨by linarith [(hN k hk).2.2.1.1, hσ.1], by linarith [(hN k hk).2.2.1.2, hσ.2]⟩)
      hTz (mfderiv (𝓡 K.lim.dim) (𝓡 K.lim.dim) (T k) z v)
    obtain ⟨c1, c2⟩ := h4 _ hTz (mfderiv (𝓡 K.lim.dim) (𝓡 K.lim.dim) (T k) z v)
    rw [localPullMetric_inner] at a1 a2 b1 b2
    rw [(hG2 k hk σ hσ).2 z (hLU hz) v v] at b1 b2
    have hW0 := metric_inner_self_nonneg (K.lim.metric (τInf + σ)) (T k z)
      (mfderiv (𝓡 K.lim.dim) (𝓡 K.lim.dim) (T k) z v)
    exact ⟨key hW0 a1 b2 c2, key (metric_inner_self_nonneg (g' σ) z v) c1 b1 a2⟩
  have hEB : ∀ σ ∈ Icc (σ₀ - 2 * δ) (σ₀ + 2 * δ), ∀ x : Q, ∀ R' : ℝ, 0 < R' →
      IsCompact (riemannianClosedBallOf (g' σ) x R') → riemannianClosedBallOf (g' σ) x R' ⊆ U →
      ∀ l : ℝ, 1 < l → l ≤ 2 → ∀ᶠ k in atTop, ∀ a ∈ riemannianClosedBallOf (g' σ) x (R' / 13),
        ∀ b ∈ riemannianClosedBallOf (g' σ) x (R' / 13),
          riemannianEDistOf (K.lim.metric (τInf + σ)) (T k a) (T k b) ≤
            ENNReal.ofReal l * riemannianEDistOf (g' σ) a b ∧
          riemannianEDistOf (g' σ) a b ≤
            ENNReal.ofReal l * riemannianEDistOf (K.lim.metric (τInf + σ)) (T k a) (T k b) := by
    intro σ hσ x R' hR' hc hsub l hl1 hl2
    filter_upwards [hquad σ hσ _ hc hsub (l ^ 2) (by nlinarith)] with k ⟨hk, hq⟩ a ha b hb
    exact riemannianEDistOf_bounds_of_inner_bounds (g' σ) (K.lim.metric (τInf + σ)) hUo
      (hG2 k hk σ hσ).1 (hTinj k hk) x (by positivity) hl1.le
      (by nlinarith [mul_le_mul hl2 hl2 (by linarith) (by norm_num)]) hc hsub hq ha hb
  -- Arzelà–Ascoli: the subsequence `κ` and the limit map `χ`
  obtain ⟨R₁, hR₁, hc₁, hs₁⟩ :=
    Geometry.Metric.exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds
      (g' σ₀) y₀ (hUo.mem_nhds hy₀U)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((hEB σ₀ hσ₀w y₀ R₁ hR₁ hc₁ hs₁ 2 one_lt_two le_rfl).and (eventually_ge_atTop N))
  have hB₁ := riemannianClosedBallOf_mono (g' σ₀) y₀ (by linarith : R₁ / 13 ≤ R₁)
  obtain ⟨κ₀, hκ₀, χ, hχ⟩ := exists_subseq_tendsto_of_riemannianEDistOf_le (g' σ₀)
    (K.lim.metric (τInf + σ₀)) (hc₁.of_isClosed_subset
      (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _) hB₁) hC₀ (fun k => T (k + N₂))
    (fun k a ha => (hT _ (hN₂ (k + N₂) (Nat.le_add_left _ _)).2 a (hs₁ (hB₁ ha))).1.le)
    (c := Real.toNNReal 2) (fun k a ha b hb => ((hN₂ (k + N₂) (Nat.le_add_left _ _)).1 a ha b hb).1)
  set κ : ℕ → ℕ := fun k => κ₀ k + N₂
  have hκ : StrictMono κ := fun _ _ h => Nat.add_lt_add_right (hκ₀ h) N₂
  have hκN : ∀ k, N ≤ κ k := fun k => (hN₂ (κ k) (Nat.le_add_left _ _)).2
  set W := riemannianBallOf (I := 𝓡 K.lim.dim) (g' σ₀) y₀ (R₁ / 13)
  have hWo : IsOpen W := LocalFlowLimitAdapter.isOpen_riemannianBallOf _ _ _
  have hWB : W ⊆ riemannianClosedBallOf (g' σ₀) y₀ (R₁ / 13) := fun z hz => by
    change riemannianEDistOf _ y₀ z < _ at hz
    exact hz.le
  have hWU : W ⊆ U := hWB.trans (hB₁.trans hs₁)
  have hy₀W : y₀ ∈ W := by
    change riemannianEDistOf _ y₀ y₀ < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 (by positivity)
  -- `χ y₀ = p₀`
  have hχ0 : χ y₀ = p₀ := by
    refine tendsto_nhds_unique (hχ y₀ (hWB hy₀W)) ((hq.fst_nhds.comp hκ.tendsto_atTop).congr
      fun k => ?_)
    obtain ⟨-, ⟨-, hinjk, -⟩, -, _, -, hqe⟩ := hN (κ k) (hκN k)
    obtain ⟨_, hTe⟩ := (hT (κ k) (hκN k) y₀ hy₀U).2
    exact hinjk (congrArg Prod.fst ((K.chart (κ k)).injective_toSpaceTime (hqe.trans hTe.symm)))
  -- `χ` preserves distances locally, hence is a smooth isometry (local Myers–Steenrod)
  have hloc : ∀ σ ∈ Icc (σ₀ - 2 * δ) (σ₀ + 2 * δ), ∀ x ∈ W, ∃ V ∈ 𝓝 x, ∀ a ∈ V, ∀ b ∈ V,
      riemannianEDistOf (K.lim.metric (τInf + σ)) (χ a) (χ b) = riemannianEDistOf (g' σ) a b := by
    intro σ hσ x hx
    obtain ⟨Rx, hRx, hcx, hsx⟩ :=
      Geometry.Metric.exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds (g' σ) x
        (hWo.mem_nhds hx)
    have hsub := (riemannianClosedBallOf_mono (g' σ) x (by linarith : Rx / 13 ≤ Rx)).trans hsx
    refine ⟨_, mem_interior_iff_mem_nhds.mp (Geometry.Metric.mem_interior_riemannianClosedBallOf
      (g' σ) x (by positivity : 0 < Rx / 13)), fun a ha b hb => ?_⟩
    refine riemannianEDistOf_eq_of_tendsto (g' σ) _ (hχ a (hWB (hsub ha))) (hχ b (hWB (hsub hb)))
      fun ε hε => ?_
    filter_upwards [hκ₀.tendsto_atTop.eventually ((tendsto_add_atTop_nat N₂).eventually
      (hEB σ hσ x Rx hRx hcx (hsx.trans hWU) (1 + min ε 1) (by linarith [lt_min hε one_pos])
        (by linarith [min_le_right ε 1])))] with k hk
    have hmono : ENNReal.ofReal (1 + min ε 1) ≤ ENNReal.ofReal (1 + ε) :=
      ENNReal.ofReal_le_ofReal (by linarith [min_le_left ε 1])
    obtain ⟨h1, h2⟩ := hk a ha b hb
    exact ⟨h1.trans (mul_le_mul' hmono le_rfl), h2.trans (mul_le_mul' hmono le_rfl)⟩
  have hMS : ∀ σ ∈ Icc (σ₀ - 2 * δ) (σ₀ + 2 * δ),
      ContMDiffOn (𝓡 K.lim.dim) (𝓡 K.lim.dim) ∞ χ W ∧ ∀ y ∈ W,
        ∀ e₁ e₂ : TangentSpace (𝓡 K.lim.dim) y, (K.lim.metric (τInf + σ)).inner (χ y)
          (mfderiv (𝓡 K.lim.dim) (𝓡 K.lim.dim) χ y e₁)
          (mfderiv (𝓡 K.lim.dim) (𝓡 K.lim.dim) χ y e₂) = (g' σ).inner y e₁ e₂ := by
    intro σ hσ
    rcases Nat.eq_zero_or_pos K.lim.dim with h0 | h0
    · refine ⟨fun y _ => (contMDiffAt_const.congr_of_eventuallyEq (eventuallyEq_of_mem
        ((isOpen_singleton_of_eq_zero h0 y).mem_nhds (mem_singleton y)) fun z hz => congrArg χ hz) :
          ContMDiffAt (𝓡 K.lim.dim) (𝓡 K.lim.dim) ∞ χ y).contMDiffWithinAt, fun y _ e₁ e₂ => ?_⟩
      have : Subsingleton (TangentSpace (𝓡 K.lim.dim) y) :=
        subsingleton_euclideanSpace_of_eq_zero h0
      rw [Subsingleton.elim e₁ 0, Subsingleton.elim e₂ 0]
      simp
    · have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin K.lim.dim))) :=
        ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
      exact contMDiffOn_and_inner_mfderiv_eq_of_locally_riemannianEDistOf_eq (g' σ)
        (K.lim.metric (τInf + σ)) (hloc σ hσ)
  have hχinj : InjOn χ W := fun a ha b hb hab => by
    have h := (riemannianEDistOf_bounds_of_tendsto (g' σ₀) (K.lim.metric (τInf + σ₀))
      (hχ a (hWB ha)) (hχ b (hWB hb)) ENNReal.ofReal_ne_top (Eventually.of_forall fun k =>
        (hN₂ (κ₀ k + N₂) (Nat.le_add_left _ _)).1 a (hWB ha) b (hWB hb))).2
    rw [hab, riemannianEDistOf_self, mul_zero] at h
    exact eq_of_riemannianEDistOf_eq_zero' (g' σ₀) (nonpos_iff_eq_zero.mp h)
  have hIoo : ∀ σ ∈ Ioo (σ₀ - δ) (σ₀ + δ), σ ∈ Icc (σ₀ - 2 * δ) (σ₀ + 2 * δ) := fun σ hσ =>
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hσint : ∀ σ ∈ Ioo (σ₀ - δ) (σ₀ + δ), τInf + σ ∈ interior K.lim.times := fun σ hσ =>
    hwl _ (by linarith [hσ.1]) (by linarith [hσ.2])
  refine ⟨κ, hκ, W, hWo, hy₀W, δ, hδ, fun σ hσ => hwa σ (by linarith [hσ.1]) (by linarith [hσ.2]),
    hσint, χ, hχ0, (hMS σ₀ hσ₀w).1, hχinj, fun σ hσ => (hMS σ (hIoo σ hσ)).2, ?_, ?_⟩
  · -- Claim 9.24.1(b): `K.converges_iff` along `κ`
    intro y hy σ hσ hσt xs hxs
    have hτκ := (hτ.comp hκ.tendsto_atTop).add_const σ
    refine (K.converges_iff κ hκ (χ y) ⟨_, hσt⟩ (fun k => xs (κ k))).mpr
      ⟨fun k => (T (κ k) y, τ (κ k) + σ), ?_, (hχ y (hWB hy)).prodMk_nhds hτκ⟩
    have hσI : σ ∈ Icc a b := Ioo_subset_Icc_self (hwa σ (by linarith [hσ.1]) (by linarith [hσ.2]))
    filter_upwards [hτκ.eventually (isOpen_interior.mem_nhds (hσint σ hσ))] with k hk
    exact ⟨(hN _ (hκN k)).2.1.1 (interior_subset hk), interior_subset hk,
      (hTI (κ k) (hκN k) y (hWU hy) σ (hIoo σ hσ) (htimes _ σ hσI) _).symm.trans
        (hxs _ (htimes _ σ hσI)).symm⟩
  · -- Claim 9.24.1(a): the density line along the convergent coordinates
    intro v' hv' y hy σ hσ hσt
    have hτκ := (hτ.comp hκ.tendsto_atTop).add_const σ
    have hσI : σ ∈ Ioo a b := hwa σ (by linarith [hσ.1]) (by linarith [hσ.2])
    have h2 := tendsto_comp_of_locally_uniform_limit_within
      (RegularChart.continuousAt_pullFun_nonterminalDensity (hS.ordConnected_times none)
        (P none).conjugate K.lim (z := (τInf + σ, χ y)) (hσint σ hσ)).continuousWithinAt
      (tendsto_nhdsWithin_iff.2 ⟨hτκ.prodMk_nhds (hχ y (hWB hy)),
        hτκ.eventually (isOpen_interior.mem_nhds (hσint σ hσ))⟩)
      fun u hu => ((ConvergenceChart.nonterminalDensity_tendsto hS K).1 u hu _
        (hσint σ hσ)).imp fun t ht => ⟨ht.1, hκ.tendsto_atTop.eventually ht.2⟩
    refine (tendsto_nhds_unique h2 (((hv'.tendsto_at ⟨hσI, mem_univ y⟩).comp
      hκ.tendsto_atTop).congr fun k => ?_)).symm.trans (dite_eq_left hσt)
    simp only [Function.comp_apply, SmoothConvergence.pullFun,
      dite_eq_left (htimes (κ k) σ (Ioo_subset_Icc_self hσI)),
      dite_eq_left (hKt (κ k) (hκN k) σ (hIoo σ hσ))]
    exact congrArg _ (hTI (κ k) (hκN k) y (hWU hy) σ (hIoo σ hσ) _ _)

end Bamler.MetricFlow.SmoothConvergence
