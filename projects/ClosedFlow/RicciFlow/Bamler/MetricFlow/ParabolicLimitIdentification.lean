/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicLimitIdentificationContinue
import RicciFlow.Bamler.MetricFlow.SliceEDistComparison
import RicciFlow.LinearAlgebra.BilinearIsometry
import DifferentialGeometry.Geometry.Metric.Comparison.IntrinsicBallImage
import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.ManifoldDerivative

/-!
# Claim 9.24.1 (a), (b) on a parabolic stage: the identification of the two limits

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, §9.4,
Theorem 9.24, Claim 9.24.1 (`Cl_Pp_Pinfty`), TeX `synthflow31-arxiv-2.tex` l.6244–6256. Lane B4ab,
checkpoint B4ab-3: route steps R9–R11 of the B4ab plan, the two frozen headlines (the related development comment
review notes) and the derived properties of the identification (same comment, items 1–5).

Write `S = (σ₀ - T⁻′, σ₀ + T⁺′) × B_{g′_{σ₀}}(y₀, ρ)` for the stage part over `P°(x′; ρ, …)`,
`x′ = (σ₀, y₀)`, and `ψ′_k(y, σ)` for the stage chart points.

## Main results

- `ParabolicStage.exists_limitIdentification` (the recentred core): along a further subsequence
  `κ` there is `X : S → R^∞` with `X x′ = z`, injective, onto `P°(z; ρ, -T⁻′, T⁺′)`, chartwise a
  time- and `∂_t`-preserving isometry, (b) `ψ′_{ns (κ k)}(p) → X p` within `𝔉`, and (a)
  `v′ = v^∞ ∘ X` for every locally uniform limit `v′` of the stage densities along `ns`.
- `ParabolicStage.claim9241_ab`: the paper form, at the centre `x′ = (0, center)`, from the core.
- `ParabolicStage.limitIdentification_properties`: for any `X` with the core's image and isometry
  clauses, `ContinuousOn X S`, `t(X(σ, y)) = τ∞ + σ`, the worldlines (`SurvivesTo`), the
  slice-wise image, and `X p ∈ R ∩ R*`.

Route (proof dependencies, not grounds). R8 (B4ab-2) gives one subsequence along which all of
`B(y₀, ρ)` converges at `σ₀`, to points of `B(z, ρ)`; R5 (B4ab-1) carries this along the
worldlines to `S` (clause 2 of `hU`). R9 (injectivity): in the slice manifold of `X^k` the stage
map has a lower metric bound on a compact ball, so its image contains a slice ball of fixed radius
(DG's ball-image lemma), while the member chart through the common limit brings the two stage
points together. R10 (onto): at `σ₀`, `X(σ₀, ·)` read in the slice manifold of `R^∞` is an
injective local isometry (the inverse function theorem on B3's isometric chart maps), so the same
lemma with constant `1` covers `B(z, A)`, `A < ρ` (`hball`); then along the worldlines. R11: B3 at
every point of `S` (R2), pinned by B2 (R4), gives the chartwise isometry and (a).

## Labels

- `ParabolicStage.exists_limitIdentification` and `ParabolicStage.claim9241_ab`: **C**, given
  their hypotheses (`hbase` or `hconv`, the window with `hbot`/`htop`, `hball`, `hU`, `hR`). The
  statement-level grounds: (b) and `X` along a further subsequence `κ` (S-924B finding 2); the
  atlas form's chartwise reading of the isometry; V-9's window below a time of `I^∞`.
- `ParabolicStage.limitIdentification_properties` and the private helpers: **P**.
- No definition (D), no K.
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

/-! ## The ball-image lemma in a slice manifold (R9, R10) -/

/-- **A ball-image lemma in the slice manifold** `SliceManifold F t n` (for R9 and R10): let
`f : Q → SliceManifold F t n` be injective on an open `U`, and near every point of `U` the slice
map of a regular chart `φ` (at `t ∈ φ.openTimes`, `dim φ = n`) after a map `χ` smooth at the
point with `g ≤ c² χ^* g'_{φ,t}` there. Then `f` is a partial diffeomorphism on `U` (the inverse
function theorem: the bound makes `df` injective), with `g ≤ c² f^* g_t`, and for a compact
`B̄_g(y₀, R) ⊆ U` and `c a < R`, the slice-metric ball `B(f y₀, a)` lies in `f(B̄_g(y₀, R))`
(DG's `riemannianBallOf_subset_image_of_metric_lower`). -/
private theorem subset_image_riemannianClosedBallOf {T : Set ℝ} {F : MetricFlow.{u} T} {t : ℝ}
    {n : ℕ} {Q : Type w} [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Q]
    [IsManifold (𝓡 n) ∞ Q] [T2Space Q] (g : SmoothRiemannianMetric (𝓡 n) Q)
    (f : Q → SliceManifold F t n) {U : Set Q} (hU : IsOpen U) (hinj : InjOn f U) {c : ℝ}
    (hc : 0 < c)
    (hloc : ∀ y ∈ U, ∃ φ : F.RegularChart, ∃ ht : t ∈ φ.openTimes, ∃ hn : φ.dim = n,
      ∃ χ : Q → φ.Carrier, ContMDiffAt (𝓡 n) (𝓡 φ.dim) ∞ χ y ∧
        f =ᶠ[𝓝 y] φ.toSliceManifold ht hn ∘ χ ∧ ∀ e : TangentSpace (𝓡 n) y,
          g.inner y e e ≤ c ^ 2 * (φ.metric t).inner (χ y) (mfderiv (𝓡 n) (𝓡 φ.dim) χ y e)
            (mfderiv (𝓡 n) (𝓡 φ.dim) χ y e))
    {y₀ : Q} {R a : ℝ} (hK : IsCompact (riemannianClosedBallOf g y₀ R))
    (hsub : riemannianClosedBallOf g y₀ R ⊆ U) (ha : c * a < R) :
    riemannianBallOf (SliceManifold.metric F t n) (f y₀) a ⊆
      f '' riemannianClosedBallOf g y₀ R := by
  have key : ∀ y ∈ U, ContMDiffAt (𝓡 n) (𝓡 n) ∞ f y ∧ ∀ e : TangentSpace (𝓡 n) y,
      g.inner y e e ≤ c ^ 2 * (SliceManifold.metric F t n).inner (f y)
        (mfderiv (𝓡 n) (𝓡 n) f y e) (mfderiv (𝓡 n) (𝓡 n) f y e) := by
    intro y hy
    obtain ⟨φ, ht, hn, χ, hχ, hf, hlow⟩ := hloc y hy
    have hs := (φ.contMDiff_toSliceManifold ht hn).contMDiffAt (x := χ y)
    refine ⟨(hs.comp y hχ).congr_of_eventuallyEq hf, fun e => ?_⟩
    have h2 : ∀ z, z = φ.toSliceManifold ht hn (χ y) → (SliceManifold.metric F t n).inner z
        (mfderiv (𝓡 φ.dim) (𝓡 n) (φ.toSliceManifold ht hn) (χ y) (mfderiv (𝓡 n) (𝓡 φ.dim) χ y e))
        (mfderiv (𝓡 φ.dim) (𝓡 n) (φ.toSliceManifold ht hn) (χ y) (mfderiv (𝓡 n) (𝓡 φ.dim) χ y e)) =
        (φ.metric t).inner (χ y) (mfderiv (𝓡 n) (𝓡 φ.dim) χ y e)
          (mfderiv (𝓡 n) (𝓡 φ.dim) χ y e) := by
      rintro z rfl
      exact RegularChart.inner_sliceMetric_toSliceManifold φ ht hn (χ y) _ _
    rw [(((hs.mdifferentiableAt (by simp)).hasMFDerivAt.comp y
      (hχ.mdifferentiableAt (by simp)).hasMFDerivAt).congr_of_eventuallyEq_abuse hf).mfderiv]
    exact (hlow e).trans_eq (congrArg (c ^ 2 * ·) (h2 _ hf.eq_of_nhds).symm)
  have hinv : ∀ y ∈ U, (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible := fun y hy =>
    isInvertible_of_injective_of_finrank_eq rfl
      ((injective_iff_map_eq_zero (mfderiv (𝓡 n) (𝓡 n) f y)).2 fun e he => by
        by_contra h0
        have h1 := (key y hy).2 e
        rw [he] at h1
        simp only [map_zero, mul_zero] at h1
        exact absurd h1 (not_le.2 (g.pos y e h0)))
  have : Nonempty Q := ⟨y₀⟩
  let Φ := partialDiffeomorphOfInjOnOpen f hU
    (ContMDiffOn.isLocalDiffeomorphOn_of_isInvertible_mfderiv
      (fun y hy => (key y hy).1.contMDiffWithinAt) hU (by simp) hinv) hinj
  have : LocallyCompactSpace Q := Manifold.locallyCompact_of_finiteDimensional (𝓡 n)
  have h0 : y₀ ∈ riemannianBallOf g y₀ ((R - c * a) / 2) := by
    change riemannianEDistOf g y₀ y₀ < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 (by linarith)
  exact PartialDiffeomorph.riemannianBallOf_subset_image_of_metric_lower g _ Φ hc.le hK hsub
    (fun z hz e => (key z (hsub hz)).2 e) h0 (by linarith)

/-! ## R9 and the derived properties -/

section Stage

variable {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xs : ∀ n, (P (some n)).flow.SpaceTime}
  {D Tm Tp a b r : ℝ}

/-- **R9: a stage chart line converging within determines its point.** If the stage chart lines
of `(σ, y)` and `(σ, y')`, `σ ∈ (a, b)`, converge within `𝔉` along `μ` to one point `w ∈ R*` below
a time of `I^∞`, then `y = y'`. Let `K` be a member at `w` (R1). For large `k` both stage points lie
in `K`'s stage chart with coordinates near those of `w`, so their distance in the slice manifold
of `X^{sub (μ k)}` is small (`riemannianEDistOf_sliceMetric_le` and the upper metric bound of
`K`); the stage map into that slice manifold has a lower metric bound on a compact ball about `y`,
so its image contains a slice ball of fixed radius. Injectivity of the stage map gives
`d(y, y') ≤ R` for every small `R`. -/
private theorem ParabolicStage.eq_of_pointConvergesWithin_of_eq {H : ℝ≥0} (hS : Setting P C J H)
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {μ : ℕ → ℕ} (hμ : StrictMono μ)
    {σ : ℝ} (hσ : σ ∈ Ioo a b) {y y' : St.domain} {w : (P none).flow.SpaceTime}
    (hw : w ∈ smoothSet C J hI hIn hcompat) (htop : ∃ s ∈ I none, (w.time : ℝ) < s)
    (h : ∀ ys : ∀ k, (P (some (St.sub (μ k)))).flow.SpaceTime,
      (∀ k (h : ((xs (St.sub (μ k))).time : ℝ) + σ ∈ (St.chart (μ k)).times),
        ys k = (St.chart (μ k)).toSpaceTime (St.toCarrier (μ k) y, ⟨_, h⟩)) →
      (C.reindex (Option.map (St.sub ∘ μ))).PointConvergesWithin
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ μ))) w ys o).time)
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ μ))) w ys o).point) J)
    (h' : ∀ ys : ∀ k, (P (some (St.sub (μ k)))).flow.SpaceTime,
      (∀ k (h : ((xs (St.sub (μ k))).time : ℝ) + σ ∈ (St.chart (μ k)).times),
        ys k = (St.chart (μ k)).toSpaceTime (St.toCarrier (μ k) y', ⟨_, h⟩)) →
      (C.reindex (Option.map (St.sub ∘ μ))).PointConvergesWithin
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ μ))) w ys o).time)
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ μ))) w ys o).point) J) :
    y = y' := by
  have hσI := Ioo_subset_Icc_self hσ
  obtain ⟨ns₂, hns₂, hat⟩ := St.exists_atlas_point hS hμ
  obtain ⟨K, p, t, rfl, ht⟩ := hat w hw htop
  have hm : StrictMono (μ ∘ ns₂) := hμ.comp hns₂
  obtain ⟨q, hqev, hq⟩ := (K.convergesIff_self p t _).1 (St.pointConvergesWithin_comp hns₂ hσI h
    (fun k => (St.chart (μ (ns₂ k))).toSpaceTime
      (St.toCarrier (μ (ns₂ k)) y, ⟨_, St.times_mem _ σ hσI⟩)) fun _ _ => rfl)
  obtain ⟨q', hq'ev, hq'⟩ := (K.convergesIff_self p t _).1 (St.pointConvergesWithin_comp hns₂ hσI
    h' (fun k => (St.chart (μ (ns₂ k))).toSpaceTime
      (St.toCarrier (μ (ns₂ k)) y', ⟨_, St.times_mem _ σ hσI⟩)) fun _ _ => rfl)
  obtain ⟨R₀, hR₀, hK₀, -⟩ :=
    Geometry.Metric.exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds
      (St.limit σ) y univ_mem
  obtain ⟨RK, hRK, hKK, -⟩ :=
    Geometry.Metric.exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds
      (K.lim.metric t) p univ_mem
  obtain ⟨δ, hδ, hδb⟩ := Metric.isOpen_iff.mp isOpen_interior _ ht
  have hlohi : Icc ((t : ℝ) - δ / 2) (t + δ / 2) ⊆ K.lim.times := fun s hs => interior_subset
    (hδb (by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [hs.1, hs.2]))
  have : Nonempty K.lim.Carrier := ⟨p⟩
  -- the bound at one radius
  have key : ∀ R, 0 < R → R ≤ R₀ →
      riemannianEDistOf (St.limit σ) y y' ≤ ENNReal.ofReal (R / 2) := by
    intro R hR hRR₀
    have hK : IsCompact (riemannianClosedBallOf (St.limit σ) y R) :=
      hK₀.of_isClosed_subset (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)
        (riemannianClosedBallOf_mono _ _ hRR₀)
    set ε := min (R / 64) RK with hε
    have hε0 : 0 < ε := lt_min (by linarith) hRK
    have h3 := hq.fst_nhds.eventually (eventually_riemannianEDistOf_lt (K.lim.metric t) p
      (ENNReal.ofReal_pos.2 hε0))
    have h4 := hq'.fst_nhds.eventually (eventually_riemannianEDistOf_lt (K.lim.metric t) p
      (ENNReal.ofReal_pos.2 hε0))
    have h6 := hq.snd_nhds.eventually (isOpen_interior.mem_nhds ht)
    have h7 := K.metric_tendsto _ hKK _ _ hlohi 0 (1 - 2⁻¹) (by norm_num)
    have h8 := hq.snd_nhds.eventually (Icc_mem_nhds (by linarith : (t : ℝ) - δ / 2 < t)
      (by linarith : (t : ℝ) < t + δ / 2))
    have h9 := hq.snd_nhds.eventually (K.lim.isRicciFlowOn.eventually_inner_comparison ht hKK
      (by norm_num : (1 : ℝ) < 2))
    have h10 := St.metric_tendsto_comp (ns := fun k => μ (ns₂ k)) hm _ hK 0 (1 - 4⁻¹) (by norm_num)
    obtain ⟨k, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := (hqev.and (hq'ev.and (h3.and (h4.and
      (K.eventually_embedding.and (h6.and (h7.and (h8.and (h9.and h10))))))))).exists
    obtain ⟨h1, -, e1⟩ := e1
    obtain ⟨h2, -, e2⟩ := e2
    obtain ⟨hn, e7⟩ := e7
    have hs1 : (q k).2 = ((xs (St.sub (μ (ns₂ k)))).time : ℝ) + σ := by
      simpa only [RegularChart.toSpaceTime_time] using congrArg (fun z => (z.time : ℝ)) e1
    have hs2 : (q' k).2 = ((xs (St.sub (μ (ns₂ k)))).time : ℝ) + σ := by
      simpa only [RegularChart.toSpaceTime_time] using congrArg (fun z => (z.time : ℝ)) e2
    have hOT : ∀ {o : Option ℕ} (φ : (P o).flow.RegularChart) {s' : ℝ}, s' ∈ interior φ.times →
        s' ∈ φ.openTimes := fun _ _ h =>
      ⟨interior_subset h, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp h)⟩
    have htS : ((xs (St.sub (μ (ns₂ k)))).time : ℝ) + σ ∈ (St.chart (μ (ns₂ k))).openTimes :=
      hOT _ (interior_maximal (t := Ioo (((xs (St.sub (μ (ns₂ k)))).time : ℝ) + a)
        ((xs (St.sub (μ (ns₂ k)))).time + b)) (fun s' hs' => by
          simpa using St.times_mem (μ (ns₂ k)) (s' - (xs (St.sub (μ (ns₂ k)))).time)
            ⟨by linarith [hs'.1], by linarith [hs'.2]⟩) isOpen_Ioo
        ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)
    have htK : ((xs (St.sub (μ (ns₂ k)))).time : ℝ) + σ ∈ (K.chart k).openTimes :=
      hs1 ▸ hOT _ (interior_mono e5.1 e6)
    have hnS : (St.chart (μ (ns₂ k))).dim = St.dim :=
      (dim_eq_of_isLocalDiffeomorphAt (St.isLocalDiffeomorph _ y)).symm
    have hnK : (K.chart k).dim = St.dim :=
      (RegularChart.dim_eq_of_toSpaceTime_eq_of_mem _ _ _ _ e1).trans hnS
    have hinj : Function.Injective ((St.chart (μ (ns₂ k))).toSliceManifold htS hnS ∘
        St.toCarrier (μ (ns₂ k))) :=
      (RegularChart.injective_toSliceManifold _ htS hnS).comp (St.injective _)
    have hsub := subset_image_riemannianClosedBallOf (St.limit σ) (y₀ := y) (R := R / 2)
      ((St.chart (μ (ns₂ k))).toSliceManifold htS hnS ∘ St.toCarrier (μ (ns₂ k)))
      (LocalFlowLimitAdapter.isOpen_riemannianBallOf _ y R) hinj.injOn two_pos
      (fun z hz => ⟨_, htS, hnS, _, (St.isLocalDiffeomorph _).contMDiff.contMDiffAt,
        Eventually.of_forall fun _ => rfl, fun v => by
          have h := (inner_comparison_of_metricDerivNormSupOn_lt hK (by norm_num : (1 : ℝ) < 4)
            (e10 σ hσI) (show riemannianEDistOf (St.limit σ) y z ≤ ENNReal.ofReal R from
              le_of_lt hz) v).1
          rw [localPullMetric_inner] at h
          linarith⟩)
      (hK.of_isClosed_subset (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)
        (riemannianClosedBallOf_mono _ _ (by linarith)))
      (fun z hz => lt_of_le_of_lt hz ((ENNReal.ofReal_lt_ofReal_iff hR).2 (by linarith)))
      (a := R / 8) (by linarith)
    let FK := partialDiffeomorphOfInjOnOpen (K.toCarrier k) isOpen_univ
      (e5.2.2.isLocalDiffeomorphOn _) e5.2.1.injOn
    have hup : ∀ z ∈ riemannianClosedBallOf (K.lim.metric t) p RK,
        ∀ v : TangentSpace (𝓡 K.lim.dim) z,
        ((K.chart k).metric (((xs (St.sub (μ (ns₂ k)))).time : ℝ) + σ)).inner (K.toCarrier k z)
          (mfderiv (𝓡 K.lim.dim) (𝓡 (K.chart k).dim) (K.toCarrier k) z v)
          (mfderiv (𝓡 K.lim.dim) (𝓡 (K.chart k).dim) (K.toCarrier k) z v) ≤
          2 ^ 2 * (K.lim.metric t).inner z v v := by
      intro z hz v
      have h := (inner_comparison_of_metricDerivNormSupOn_lt hKK (by norm_num : (1 : ℝ) < 2)
        (e7 _ e8) hz v).2
      rw [localPullMetric_inner] at h
      rw [← hs1]
      linarith [(e9 z hz v).2]
    have hd1 := PDE.RicciFlow.Perelman.KappaSolutions.edistOf_map_le_of_metric_upper_on_ball
      (K.lim.metric t) _ FK p (q k).1 hRK two_pos (fun _ _ => mem_univ _) hup
      (e3.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
    have hd2 := PDE.RicciFlow.Perelman.KappaSolutions.edistOf_map_le_of_metric_upper_on_ball
      (K.lim.metric t) _ FK p (q' k).1 hRK two_pos (fun _ _ => mem_univ _) hup
      (e4.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
    have hfy : ((St.chart (μ (ns₂ k))).toSliceManifold htS hnS ∘ St.toCarrier (μ (ns₂ k))) y =
        (K.chart k).toSliceManifold htK hnK (K.toCarrier k (q k).1) :=
      SliceManifold.ext (Subtype.ext ((congrArg (fun u => (K.chart k).toSpaceTime
        (K.toCarrier k (q k).1, u)) (Subtype.ext hs1.symm :
          (⟨_, htK.1⟩ : (K.chart k).times) = ⟨(q k).2, h1⟩)).trans e1).symm)
    have hfy' : ((St.chart (μ (ns₂ k))).toSliceManifold htS hnS ∘ St.toCarrier (μ (ns₂ k))) y' =
        (K.chart k).toSliceManifold htK hnK (K.toCarrier k (q' k).1) :=
      SliceManifold.ext (Subtype.ext ((congrArg (fun u => (K.chart k).toSpaceTime
        (K.toCarrier k (q' k).1, u)) (Subtype.ext hs2.symm :
          (⟨_, htK.1⟩ : (K.chart k).times) = ⟨(q' k).2, h2⟩)).trans e2).symm)
    obtain ⟨y'', hy'', he⟩ : ((St.chart (μ (ns₂ k))).toSliceManifold htS hnS ∘
        St.toCarrier (μ (ns₂ k))) y' ∈ _ '' riemannianClosedBallOf (St.limit σ) y (R / 2) :=
      hsub (by
      change riemannianEDistOf _ _ _ < _
      rw [hfy, hfy']
      calc _ ≤ riemannianEDistOf ((K.chart k).metric (((xs (St.sub (μ (ns₂ k)))).time : ℝ) + σ))
            (K.toCarrier k (q k).1) (K.toCarrier k (q' k).1) :=
            RegularChart.riemannianEDistOf_sliceMetric_le _ htK hnK _ _
        _ ≤ riemannianEDistOf ((K.chart k).metric (((xs (St.sub (μ (ns₂ k)))).time : ℝ) + σ))
              (K.toCarrier k p) (K.toCarrier k (q k).1) +
            riemannianEDistOf ((K.chart k).metric (((xs (St.sub (μ (ns₂ k)))).time : ℝ) + σ))
              (K.toCarrier k p) (K.toCarrier k (q' k).1) := by
            rw [riemannianEDistOf_comm _ (K.toCarrier k p) (K.toCarrier k (q k).1)]
            exact riemannianEDistOf_triangle _ _ _ _
        _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal ε + ENNReal.ofReal 2 * ENNReal.ofReal ε :=
            add_le_add (hd1.trans (mul_le_mul' le_rfl e3.le)) (hd2.trans (mul_le_mul' le_rfl e4.le))
        _ < ENNReal.ofReal (R / 8) := by
            rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
              (by positivity)]
            exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2
              (by linarith [min_le_left (R / 64) RK]))
    obtain rfl := hinj he
    exact hy''.trans (ENNReal.ofReal_le_ofReal (by linarith))
  refine eq_of_riemannianEDistOf_eq_zero' (St.limit σ)
    (le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le)
  rw [zero_add]
  exact (key (min R₀ ε) (lt_min hR₀ hε) (min_le_left _ _)).trans
    ((ENNReal.ofReal_le_ofReal (by linarith [min_le_right R₀ (ε : ℝ), lt_min hR₀ hε])).trans
      ENNReal.ofReal_coe_nnreal.le)

/-- **The derived properties of the identification** (lead's items 1–5 of the related development review notes;
label P). Stated for **any** `X` satisfying the core's image clause and chartwise isometry clause
(verbatim from `ParabolicStage.exists_limitIdentification`), together with `hR`, so that B8 can
take them from the headline by projection: (1) `X` is continuous on `S`; (2) the time formula
`t(X(σ, y)) = τ∞ + σ`; (3) worldlines: for `(σ, y), (σ', y) ∈ S`, `X(σ', y)` is the survival of
`X(σ, y)` until `τ∞ + σ'` in `R^∞`; (4) for `σ` in the window, `X(σ, ·)` maps `B(y₀, ρ)` onto the
slice of `P°(z; ρ, -T⁻′, T⁺′)` at time `τ∞ + σ`; (5) `X p ∈ R` and `X p ∈ R*` on `S`. Near each
point `X` is the chart-line family `(σ, y) ↦ φ(χ y, τ∞ + σ)` of one regular chart. -/
theorem ParabolicStage.limitIdentification_properties
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {y₀ : St.domain} {σ₀ τInf ρ Tm' Tp' : ℝ}
    {z : (P none).flow.regularPart} {X : ℝ × St.domain → (P none).flow.SpaceTime}
    (himage : X '' (Ioo (σ₀ - Tm') (σ₀ + Tp') ×ˢ riemannianBallOf (St.limit σ₀) y₀ ρ) =
      Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd z ρ Tm' Tp')
    (hiso : ∀ p ∈ Ioo (σ₀ - Tm') (σ₀ + Tp') ×ˢ riemannianBallOf (St.limit σ₀) y₀ ρ,
      ∃ φ : (P none).flow.RegularChart, ∃ W : Set St.domain, IsOpen W ∧ p.2 ∈ W ∧
        W ⊆ riemannianBallOf (St.limit σ₀) y₀ ρ ∧ ∃ δ : ℝ, 0 < δ ∧
        Ioo (p.1 - δ) (p.1 + δ) ⊆ Ioo (σ₀ - Tm') (σ₀ + Tp') ∧
        ∃ χ : St.domain → φ.Carrier, ContMDiffOn (𝓡 St.dim) (𝓡 φ.dim) ∞ χ W ∧
          ∀ σ ∈ Ioo (p.1 - δ) (p.1 + δ), ∃ hσ : τInf + σ ∈ φ.times, ∀ y ∈ W,
            X (σ, y) = φ.toSpaceTime (χ y, ⟨_, hσ⟩) ∧
            ∀ e₁ e₂ : TangentSpace (𝓡 St.dim) y,
              (φ.metric (τInf + σ)).inner (χ y) (mfderiv (𝓡 St.dim) (𝓡 φ.dim) χ y e₁)
                (mfderiv (𝓡 St.dim) (𝓡 φ.dim) χ y e₂) = (St.limit σ).inner y e₁ e₂)
    (hR : Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd z ρ Tm' Tp' ⊆
      smoothSet C J hI hIn hcompat) :
    ContinuousOn X (Ioo (σ₀ - Tm') (σ₀ + Tp') ×ˢ riemannianBallOf (St.limit σ₀) y₀ ρ) ∧
    (∀ p ∈ Ioo (σ₀ - Tm') (σ₀ + Tp') ×ˢ riemannianBallOf (St.limit σ₀) y₀ ρ,
      ((X p).time : ℝ) = τInf + p.1) ∧
    (∀ p ∈ Ioo (σ₀ - Tm') (σ₀ + Tp') ×ˢ riemannianBallOf (St.limit σ₀) y₀ ρ, ∀ σ',
      (σ', p.2) ∈ Ioo (σ₀ - Tm') (σ₀ + Tp') ×ˢ riemannianBallOf (St.limit σ₀) y₀ ρ →
      ∃ (h : X p ∈ (P none).flow.regularPart) (h' : X (σ', p.2) ∈ (P none).flow.regularPart),
        (regularSpacetime hI hIn hcompat none).SurvivesTo ⟨X p, h⟩ (τInf + σ') ⟨_, h'⟩) ∧
    (∀ σ ∈ Ioo (σ₀ - Tm') (σ₀ + Tp'), (fun y => X (σ, y)) '' riemannianBallOf (St.limit σ₀) y₀ ρ =
      Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd z ρ Tm' Tp' ∩
        {q | (q.time : ℝ) = τInf + σ}) ∧
    ∀ p ∈ Ioo (σ₀ - Tm') (σ₀ + Tp') ×ˢ riemannianBallOf (St.limit σ₀) y₀ ρ,
      X p ∈ (P none).flow.regularPart ∧ X p ∈ smoothSet C J hI hIn hcompat := by
  have hmem : ∀ p ∈ Ioo (σ₀ - Tm') (σ₀ + Tp') ×ˢ riemannianBallOf (St.limit σ₀) y₀ ρ,
      X p ∈ (P none).flow.regularPart ∧ X p ∈ smoothSet C J hI hIn hcompat := fun p hp => by
    obtain ⟨w, hw, hwX⟩ := himage ▸ mem_image_of_mem X hp
    exact ⟨hwX ▸ w.2, hR ⟨w, hw, hwX⟩⟩
  -- near each point, `X` is a chart line family of one regular chart
  have hloc : ∀ p ∈ Ioo (σ₀ - Tm') (σ₀ + Tp') ×ˢ riemannianBallOf (St.limit σ₀) y₀ ρ,
      ∃ φ : (P none).flow.RegularChart, ∃ χ : St.domain → φ.Carrier, ∃ N, IsOpen N ∧ p ∈ N ∧
        ContinuousOn (fun q : ℝ × St.domain => χ q.2) N ∧
        ∀ q ∈ N, ∃ hq : τInf + q.1 ∈ interior φ.times,
          X q = φ.toSpaceTime (χ q.2, ⟨_, interior_subset hq⟩) := by
    intro p hp
    obtain ⟨φ, W, hWo, hpW, -, δ, hδ, -, χ, hχ, hX⟩ := hiso p hp
    refine ⟨φ, χ, Ioo (p.1 - δ) (p.1 + δ) ×ˢ W, isOpen_Ioo.prod hWo,
      ⟨⟨by linarith, by linarith⟩, hpW⟩, hχ.continuousOn.comp continuousOn_snd fun q hq => hq.2,
      fun q hq => ⟨interior_maximal (t := Ioo (τInf + (p.1 - δ)) (τInf + (p.1 + δ)))
        (fun s hs => by simpa using (hX (s - τInf) ⟨by linarith [hs.1], by linarith [hs.2]⟩).1)
        isOpen_Ioo ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, ((hX q.1 hq.1).2 q.2 hq.2).1⟩⟩
  have htime : ∀ p ∈ Ioo (σ₀ - Tm') (σ₀ + Tp') ×ˢ riemannianBallOf (St.limit σ₀) y₀ ρ,
      ((X p).time : ℝ) = τInf + p.1 := fun p hp => by
    obtain ⟨φ, χ, N, -, hpN, -, hX⟩ := hloc p hp
    obtain ⟨hq, h⟩ := hX p hpN
    rw [h]
    rfl
  refine ⟨fun p hp => ?_, htime, fun p hp σ' hp' => ⟨(hmem p hp).1, (hmem _ hp').1, ?_⟩,
    fun σ hσ => ?_, hmem⟩
  · obtain ⟨φ, χ, N, hNo, hpN, hχ, hX⟩ := hloc p hp
    refine (ContinuousOn.continuousAt ?_ (hNo.mem_nhds hpN)).continuousWithinAt
    rw [continuousOn_iff_continuous_domRestrict]
    have : N.domRestrict X = fun q : N =>
        φ.toSpaceTime (χ q.1.2, ⟨_, interior_subset (hX q.1 q.2).1⟩) :=
      funext fun q => (hX q.1 q.2).2
    rw [this]
    exact φ.isOpenEmbedding_toSpaceTime.continuous.comp (hχ.domRestrict.prodMk
      ((continuous_const.add (continuous_fst.comp continuous_subtype_val)).subtype_mk _))
  · classical
    have hT : ∀ s ∈ uIcc (τInf + p.1) (τInf + σ'), (s - τInf, p.2) ∈
        Ioo (σ₀ - Tm') (σ₀ + Tp') ×ˢ riemannianBallOf (St.limit σ₀) y₀ ρ := fun s hs =>
      ⟨by rcases mem_uIcc.1 hs with h | h <;> constructor <;>
        linarith [h.1, h.2, hp.1.1, hp.1.2, hp'.1.1, hp'.1.2], hp.2⟩
    set γ : ℝ → (P none).flow.regularPart := fun s =>
      if hs : X (s - τInf, p.2) ∈ (P none).flow.regularPart then ⟨_, hs⟩ else ⟨X p, (hmem p hp).1⟩
    have hγ : ∀ s, (s - τInf, p.2) ∈ Ioo (σ₀ - Tm') (σ₀ + Tp') ×ˢ
        riemannianBallOf (St.limit σ₀) y₀ ρ → (γ s : (P none).flow.SpaceTime) = X (s - τInf, p.2) :=
      fun s hs => by simp only [γ, dite_eq_left (hmem _ hs).1]
    have ht : (regularSpacetime hI hIn hcompat none).time ⟨X p, (hmem p hp).1⟩ = τInf + p.1 :=
      htime p hp
    refine ⟨γ, ht ▸ fun s hs => ?_, Subtype.ext ?_, Subtype.ext ?_⟩
    · obtain ⟨φ, χ, N, hNo, hsN, -, hX⟩ := hloc _ (hT s hs)
      refine ⟨φ.toRegularPartChart, ⟨φ, rfl⟩, χ p.2, ?_⟩
      filter_upwards [nhdsWithin_le_nhds (((continuous_id.sub continuous_const).prodMk
        continuous_const).continuousAt.preimage_mem_nhds (hNo.mem_nhds hsN)),
        self_mem_nhdsWithin] with r hr hrT
      obtain ⟨hq, h⟩ := hX _ hr
      have hq' : r ∈ interior φ.times := by simpa using hq
      refine ⟨⟨interior_subset hq', mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hq')⟩,
        Subtype.ext ((hγ r (hT r hrT)).trans (h.trans ?_))⟩
      exact congrArg (fun u => φ.toSpaceTime (χ p.2, u)) (Subtype.ext (by simp))
    · rw [ht, hγ _ (by simpa using hp)]
      simp
    · rw [hγ _ (by simpa using hp')]
      simp
  · ext q
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨himage ▸ mem_image_of_mem X (show (σ, y) ∈ _ from ⟨hσ, hy⟩), htime _ ⟨hσ, hy⟩⟩
    · rintro ⟨hq, hqt⟩
      obtain ⟨⟨σ', y⟩, hp, rfl⟩ := himage.symm ▸ hq
      obtain rfl : σ' = σ := by have := htime _ hp; simp only [mem_ofPred_eq] at hqt; linarith
      exact ⟨y, hp.2, rfl⟩

end Stage

/-! ## The two headlines (R11, R12) -/

/-- **Claim 9.24.1 (a), (b), recentred, on a parabolic stage** (Bamler 2023, Theorem 9.24, TeX
l.6244–6256; frozen statement, the related development review notes). A parabolic stage `St`, a subsequence `ns`, a
base point `(σ₀, y₀)` of the stage whose images `ψ′_{ns k}(y₀, σ₀)` converge within `𝔉` to a
regular `z` at time `τ∞ + σ₀`, and an unscathed `P°(z; ρ, -T⁻′, T⁺′) ⊆ R*` whose window lies in the
stage window and in `I^∞`, with the stage balls `B_{g′_{σ₀}}(y₀, ρ′)`, `ρ′ < ρ`, relatively
compact. Along a further subsequence `κ` there is `X` on the stage part
`S = (σ₀ - T⁻′, σ₀ + T⁺′) × B_{g′_{σ₀}}(y₀, ρ)` over `P°(x′; ρ, …)`, `x′ = (σ₀, y₀)`, with
`X x′ = z`, injective with image `P°(z; ρ, -T⁻′, T⁺′)`, chartwise a time-preserving,
`∂_t`-preserving isometry, (b) `ψ′_{ns (κ k)}(p) → X p` within `𝔉`, and (a) every locally uniform
limit `v′` of the stage densities along `ns` is `v^∞ ∘ X` on `S`. Label **C** (see the module
docstring). Route: R8, R5, R9, R10, R11. -/
theorem ParabolicStage.exists_limitIdentification {H : ℝ≥0} (hS : Setting P C J H)
    {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
    {hcompat : RegularPartsCompatible P} {xs : ∀ n, (P (some n)).flow.SpaceTime}
    {D Tm Tp a b r : ℝ} (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r)
    {ns : ℕ → ℕ} (hns : StrictMono ns) (y₀ : St.domain) {σ₀ τInf : ℝ}
    (z : (P none).flow.regularPart)
    (hz : (((z : (P none).flow.SpaceTime).time : ℝ)) = τInf + σ₀)
    (hbase : ∀ ys : ∀ k, (P (some (St.sub (ns k)))).flow.SpaceTime,
      (∀ k (h : ((xs (St.sub (ns k))).time : ℝ) + σ₀ ∈ (St.chart (ns k)).times),
        ys k = (St.chart (ns k)).toSpaceTime (St.toCarrier (ns k) y₀, ⟨_, h⟩)) →
      (C.reindex (Option.map (St.sub ∘ ns))).PointConvergesWithin
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns)))
          (z : (P none).flow.SpaceTime) ys o).time)
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns)))
          (z : (P none).flow.SpaceTime) ys o).point) J)
    {ρ Tm' Tp' : ℝ} (hρ : 0 < ρ) (hm' : 0 < Tm') (hp' : 0 < Tp')
    (hwin : Ioo (σ₀ - Tm') (σ₀ + Tp') ⊆ Ioo a b)
    (hbot : ∃ s ∈ I none, s ≤ τInf + σ₀ - Tm') (htop : ∃ s ∈ I none, τInf + σ₀ + Tp' ≤ s)
    (hball : ∀ ρ' < ρ, IsCompact (closure (riemannianBallOf (St.limit σ₀) y₀ ρ')))
    (hU : (regularSpacetime hI hIn hcompat none).IsOpenUnscathed z ρ Tm' Tp')
    (hR : Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd z ρ Tm' Tp' ⊆
      smoothSet C J hI hIn hcompat) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ X : ℝ × St.domain → (P none).flow.SpaceTime,
      X (σ₀, y₀) = z ∧
      InjOn X (Ioo (σ₀ - Tm') (σ₀ + Tp') ×ˢ riemannianBallOf (St.limit σ₀) y₀ ρ) ∧
      X '' (Ioo (σ₀ - Tm') (σ₀ + Tp') ×ˢ riemannianBallOf (St.limit σ₀) y₀ ρ) =
        Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd z ρ Tm' Tp' ∧
      -- `X` is chartwise a time-preserving, `∂_t`-preserving isometry
      (∀ p ∈ Ioo (σ₀ - Tm') (σ₀ + Tp') ×ˢ riemannianBallOf (St.limit σ₀) y₀ ρ,
        ∃ φ : (P none).flow.RegularChart, ∃ W : Set St.domain, IsOpen W ∧ p.2 ∈ W ∧
          W ⊆ riemannianBallOf (St.limit σ₀) y₀ ρ ∧ ∃ δ : ℝ, 0 < δ ∧
          Ioo (p.1 - δ) (p.1 + δ) ⊆ Ioo (σ₀ - Tm') (σ₀ + Tp') ∧
          ∃ χ : St.domain → φ.Carrier, ContMDiffOn (𝓡 St.dim) (𝓡 φ.dim) ∞ χ W ∧
            ∀ σ ∈ Ioo (p.1 - δ) (p.1 + δ), ∃ hσ : τInf + σ ∈ φ.times, ∀ y ∈ W,
              X (σ, y) = φ.toSpaceTime (χ y, ⟨_, hσ⟩) ∧
              ∀ e₁ e₂ : TangentSpace (𝓡 St.dim) y,
                (φ.metric (τInf + σ)).inner (χ y) (mfderiv (𝓡 St.dim) (𝓡 φ.dim) χ y e₁)
                  (mfderiv (𝓡 St.dim) (𝓡 φ.dim) χ y e₂) = (St.limit σ).inner y e₁ e₂) ∧
      -- Claim 9.24.1(b), along `ns ∘ κ`
      (∀ p ∈ Ioo (σ₀ - Tm') (σ₀ + Tp') ×ˢ riemannianBallOf (St.limit σ₀) y₀ ρ,
        ∀ ys : ∀ k, (P (some (St.sub (ns (κ k))))).flow.SpaceTime,
        (∀ k (h : ((xs (St.sub (ns (κ k)))).time : ℝ) + p.1 ∈ (St.chart (ns (κ k))).times),
          ys k = (St.chart (ns (κ k))).toSpaceTime (St.toCarrier (ns (κ k)) p.2, ⟨_, h⟩)) →
        (C.reindex (Option.map (St.sub ∘ ns ∘ κ))).PointConvergesWithin
          (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns ∘ κ))) (X p) ys o).time)
          (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns ∘ κ))) (X p) ys o).point) J) ∧
      -- Claim 9.24.1(a): `v′ = v^∞ ∘ X` for every locally uniform limit `v′` along `ns` (R-B3 A3)
      (∀ v' : ℝ × St.domain → ℝ,
        TendstoLocallyUniformlyOn (fun k z => pullFun (St.chart (ns k)) (St.toCarrier (ns k))
            (nonterminalDensity (hI (some (St.sub (ns k)))) (P (some (St.sub (ns k)))).conjugate)
            (((xs (St.sub (ns k))).time : ℝ) + z.1, z.2)) v' atTop (Ioo a b ×ˢ univ) →
        ∀ p ∈ Ioo (σ₀ - Tm') (σ₀ + Tp') ×ˢ riemannianBallOf (St.limit σ₀) y₀ ρ,
          v' p = nonterminalDensity (hI none) (P none).conjugate (X p)) := by
  have hσ₀ : σ₀ ∈ Ioo a b := hwin ⟨by linarith, by linarith⟩
  have hσ₀I := Ioo_subset_Icc_self hσ₀
  obtain ⟨sb, hsb, hsbl⟩ := hbot
  obtain ⟨st, hst, hstl⟩ := htop
  set 𝓢 := regularSpacetime hI hIn hcompat none with h𝓢
  have hz' : 𝓢.time z = τInf + σ₀ := hz
  have hT : ∀ s ∈ Ioo (τInf + σ₀ - Tm') (τInf + σ₀ + Tp'), s ∈ (P none).times := fun s hs =>
    hS.fullyDefined none
      ((hS.ordConnected none).out hsb hst ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  -- survival points of `B(z, ρ)` in the window lie in `P°`
  have hP : ∀ w ∈ 𝓢.sliceBall z ρ, ∀ s ∈ Ioo (τInf + σ₀ - Tm') (τInf + σ₀ + Tp'), ∀ v,
      𝓢.SurvivesTo w s v → v ∈ 𝓢.openParabolicNbhd z ρ Tm' Tp' := fun w hw s hs v hv => by
    refine ⟨𝓢.mem_parabolicNbhd.2 ⟨w, hw, s, ?_, hv⟩, ?_⟩
    · rw [hz']; exact Ioo_subset_Icc_self hs
    · change 𝓢.time v ∈ Ioo (𝓢.time z - Tm') (𝓢.time z + Tp'); rw [hv.time_eq, hz']; exact hs
  have hzP : ∀ x ∈ 𝓢.sliceBall z ρ, (x : (P none).flow.SpaceTime) ∈ smoothSet C J hI hIn hcompat ∧
      𝓢.time x = τInf + σ₀ := fun x hx => ⟨hR ⟨x, hP x hx (τInf + σ₀) ⟨by linarith, by linarith⟩
        x (by have h := 𝓢.survivesTo_self x; rwa [hx.1.trans hz'] at h), rfl⟩, hx.1.trans hz'⟩
  -- R8 on the stage: all of `B(y₀, ρ)` converges at `σ₀` along one subsequence
  obtain ⟨ns₂, hns₂, hat⟩ := St.exists_atlas_point hS hns
  have : SecondCountableTopology St.Q :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin St.dim)) St.Q
  obtain ⟨κ, hκ, hall⟩ := exists_strictMono_pointConvergesWithin_riemannianBallOf
    (P := fun o => P (o.map (St.sub ∘ ns ∘ ns₂))) (C := C.reindex (Option.map (St.sub ∘ ns ∘ ns₂)))
    St.limit (fun k => ((xs (St.sub (ns (ns₂ k)))).time : ℝ)) τInf
    ((St.tendsto_time_of_pointConvergesWithin hσ₀I hz hbase).comp hns₂.tendsto_atTop)
    (fun k => St.chart (ns (ns₂ k))) (fun k => St.toCarrier (ns (ns₂ k)))
    (fun k => St.times_mem _) (fun k => St.injective _) (fun k => St.isLocalDiffeomorph _)
    (St.metric_tendsto_comp (hns.comp hns₂)) (St.setting_comp hS (hns.comp hns₂))
    (fun o => hI _) (fun o => hIn _) (fun o => hcompat _) hσ₀ y₀ z
    (St.pointConvergesWithin_comp hns₂ hσ₀I hbase _ fun _ _ => rfl) hρ hball hU.1 (fun x hx => by
      obtain ⟨hxR, hxt⟩ := hzP x hx
      obtain ⟨K, p, t, hpt, ht⟩ := hat _ hxR ⟨st, hst, by
        change 𝓢.time x < st
        rw [hxt]; linarith⟩
      have htt : (t : ℝ) = τInf + σ₀ :=
        (congrArg (fun w : (P none).flow.SpaceTime => (w.time : ℝ)) hpt).trans hxt
      exact ⟨K, p, htt ▸ ht,
        (congrArg (fun u => K.lim.toSpaceTime (p, u)) (Subtype.ext htt.symm)).trans hpt⟩)
  have hψ : StrictMono (ns ∘ ns₂ ∘ κ) := hns.comp (hns₂.comp hκ)
  -- R5: from `σ₀` along the worldlines, to every point of `S`
  have hC : ∀ p ∈ Ioo (σ₀ - Tm') (σ₀ + Tp') ×ˢ riemannianBallOf (St.limit σ₀) y₀ ρ,
      ∃ w : (P none).flow.regularPart, w ∈ 𝓢.openParabolicNbhd z ρ Tm' Tp' ∧
        𝓢.time w = τInf + p.1 ∧ ∀ ys : ∀ k, (P (some (St.sub (ns (ns₂ (κ k)))))).flow.SpaceTime,
        (∀ k (h : ((xs (St.sub (ns (ns₂ (κ k))))).time : ℝ) + p.1 ∈
          (St.chart (ns (ns₂ (κ k)))).times),
          ys k = (St.chart (ns (ns₂ (κ k)))).toSpaceTime
            (St.toCarrier (ns (ns₂ (κ k))) p.2, ⟨_, h⟩)) →
        (C.reindex (Option.map (St.sub ∘ ns ∘ ns₂ ∘ κ))).PointConvergesWithin
          (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns ∘ ns₂ ∘ κ)))
            (w : (P none).flow.SpaceTime) ys o).time)
          (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns ∘ ns₂ ∘ κ)))
            (w : (P none).flow.SpaceTime) ys o).point) J := by
    rintro ⟨σ, y⟩ ⟨hσ, hy⟩
    obtain ⟨K, p, ht, hc, w₀, hw₀, hwe⟩ := hall y hy
    have hs : τInf + σ ∈ Ioo (τInf + σ₀ - Tm') (τInf + σ₀ + Tp') :=
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    obtain ⟨w, hv⟩ := hU.2 w₀ hw₀ ⟨by rw [hz']; exact hs, hT _ hs⟩
    refine ⟨w, hP w₀ hw₀ _ hs w hv, hv.time_eq, St.pointConvergesWithin_of_survivesTo hS hψ y hσ₀
      (hwin hσ) (hw₀.1.trans hz') hv (fun s hs' v hv' => hR ⟨v, hP w₀ hw₀ s ?_ v hv', rfl⟩)
      ⟨st, hst, by linarith, by linarith [hσ.2]⟩ fun ys hys => ?_⟩
    · rcases mem_uIcc.1 hs' with h | h <;> constructor <;> linarith [h.1, h.2, hσ.1, hσ.2]
    obtain rfl : ys = fun k => (St.chart (ns (ns₂ (κ k)))).toSpaceTime
        (St.toCarrier _ y, ⟨_, St.times_mem _ σ₀ hσ₀I⟩) := funext fun k => hys k _
    rw [hwe]
    exact pointConvergesWithin_reindex_map_map _ _ hc
  have : Nonempty (P none).flow.regularPart := ⟨z⟩
  choose! W hWP hWt hWc using hC
  have hsm : ∀ p ∈ Ioo (σ₀ - Tm') (σ₀ + Tp') ×ˢ riemannianBallOf (St.limit σ₀) y₀ ρ,
      (W p : (P none).flow.SpaceTime) ∈ smoothSet C J hI hIn hcompat := fun p hp =>
    hR ⟨_, hWP p hp, rfl⟩
  have htopW : ∀ p ∈ Ioo (σ₀ - Tm') (σ₀ + Tp') ×ˢ riemannianBallOf (St.limit σ₀) y₀ ρ,
      ∃ s ∈ I none, (((W p : (P none).flow.SpaceTime)).time : ℝ) < s := fun p hp =>
    ⟨st, hst, by change 𝓢.time (W p) < st; rw [hWt p hp]; linarith [hp.1.2]⟩
  -- R9: injectivity
  have hinj : InjOn (fun p => (W p : (P none).flow.SpaceTime))
      (Ioo (σ₀ - Tm') (σ₀ + Tp') ×ˢ riemannianBallOf (St.limit σ₀) y₀ ρ) := by
    rintro ⟨σ, y⟩ hp ⟨σ', y'⟩ hp' he
    have he' : (W (σ, y) : (P none).flow.SpaceTime) = W (σ', y') := he
    obtain rfl : σ = σ' := by
      have h1 : (((W (σ, y) : (P none).flow.SpaceTime)).time : ℝ) = τInf + σ := hWt _ hp
      have h2 : (((W (σ', y') : (P none).flow.SpaceTime)).time : ℝ) = τInf + σ' := hWt _ hp'
      rw [he'] at h1
      linarith
    exact Prod.ext rfl (St.eq_of_pointConvergesWithin_of_eq hS hψ (hwin hp.1) (hsm _ hp)
      (htopW _ hp) (hWc _ hp) (he' ▸ hWc _ hp'))
  -- B3 at every point of `S` (R2, pinned by R4): the chartwise isometry, its dimension, and (a)
  obtain ⟨ns₃, hns₃, hat₃⟩ := St.exists_atlas_point hS hψ
  have hloc : ∀ p ∈ Ioo (σ₀ - Tm') (σ₀ + Tp') ×ˢ riemannianBallOf (St.limit σ₀) y₀ ρ,
      (∃ φ : (P none).flow.RegularChart, φ.dim = St.dim ∧ ∃ U : Set St.domain, IsOpen U ∧
        p.2 ∈ U ∧ U ⊆ riemannianBallOf (St.limit σ₀) y₀ ρ ∧ ∃ δ : ℝ, 0 < δ ∧
        Ioo (p.1 - δ) (p.1 + δ) ⊆ Ioo (σ₀ - Tm') (σ₀ + Tp') ∧
        ∃ χ : St.domain → φ.Carrier, ContMDiffOn (𝓡 St.dim) (𝓡 φ.dim) ∞ χ U ∧
          ∀ σ ∈ Ioo (p.1 - δ) (p.1 + δ), ∃ hσ : τInf + σ ∈ φ.times, ∀ y ∈ U,
            (W (σ, y) : (P none).flow.SpaceTime) = φ.toSpaceTime (χ y, ⟨_, hσ⟩) ∧
            ∀ e₁ e₂ : TangentSpace (𝓡 St.dim) y,
              (φ.metric (τInf + σ)).inner (χ y) (mfderiv (𝓡 St.dim) (𝓡 φ.dim) χ y e₁)
                (mfderiv (𝓡 St.dim) (𝓡 φ.dim) χ y e₂) = (St.limit σ).inner y e₁ e₂) ∧
      ∀ v' : ℝ × St.domain → ℝ,
        TendstoLocallyUniformlyOn (fun k z => pullFun (St.chart (ns k)) (St.toCarrier (ns k))
            (nonterminalDensity (hI (some (St.sub (ns k)))) (P (some (St.sub (ns k)))).conjugate)
            (((xs (St.sub (ns k))).time : ℝ) + z.1, z.2)) v' atTop (Ioo a b ×ˢ univ) →
          v' p = nonterminalDensity (hI none) (P none).conjugate (W p) := by
    intro p hp
    have hσI := Ioo_subset_Icc_self (hwin hp.1)
    obtain ⟨K, q, t, hqt, ht⟩ := hat₃ _ (hsm p hp) (htopW p hp)
    have hc := St.pointConvergesWithin_comp hns₃ hσI (hWc p hp) (fun k =>
      (St.chart (ns (ns₂ (κ (ns₃ k))))).toSpaceTime (St.toCarrier _ p.2, ⟨_, St.times_mem _ _ hσI⟩))
      fun _ _ => rfl
    obtain ⟨κ₁, hκ₁, U, hUo, hpU, δ, hδ, hδab, hδint, χ, -, hχs, -, hiso, hb, ha⟩ :=
      St.local_identification hS (hψ.comp hns₃) K p.2 q t ht (hwin hp.1) hqt (hWt p hp)
        (St.pointConvergesWithin_comp hns₃ hσI (hWc p hp))
    rw [← hqt] at hc
    obtain ⟨c, hcev, -⟩ := (K.convergesIff_self q t _).1 hc
    obtain ⟨k, ⟨hk1, -, hck⟩, -, -, hldk⟩ := (hcev.and K.eventually_embedding).exists
    have hpin : ∀ σ ∈ Ioo (p.1 - δ) (p.1 + δ), σ ∈ Ioo (σ₀ - Tm') (σ₀ + Tp') → ∀ y ∈ U,
        y ∈ riemannianBallOf (St.limit σ₀) y₀ ρ → ∀ hσ : τInf + σ ∈ K.lim.times,
        (W (σ, y) : (P none).flow.SpaceTime) = K.lim.toSpaceTime (χ y, ⟨_, hσ⟩) :=
      fun σ hσ hσ' y hy hy' hσt => St.eq_of_pointConvergesWithin hS (hψ.comp hns₃) K hκ₁
        (Ioo_subset_Icc_self (hδab hσ)) (hδint σ hσ) (hsm (σ, y) ⟨hσ', hy'⟩)
        (St.pointConvergesWithin_comp hns₃ (Ioo_subset_Icc_self (hwin hσ'))
          (hWc (σ, y) ⟨hσ', hy'⟩))
        (hb y hy σ hσ hσt)
    have hδ' : 0 < min δ (min (p.1 - (σ₀ - Tm')) (σ₀ + Tp' - p.1)) :=
      lt_min hδ (lt_min (by linarith [hp.1.1]) (by linarith [hp.1.2]))
    have hδw : ∀ σ ∈ Ioo (p.1 - min δ (min (p.1 - (σ₀ - Tm')) (σ₀ + Tp' - p.1)))
        (p.1 + min δ (min (p.1 - (σ₀ - Tm')) (σ₀ + Tp' - p.1))),
        σ ∈ Ioo (p.1 - δ) (p.1 + δ) ∧ σ ∈ Ioo (σ₀ - Tm') (σ₀ + Tp') := fun σ hσ => by
      have h1 := min_le_left δ (min (p.1 - (σ₀ - Tm')) (σ₀ + Tp' - p.1))
      have h2 := min_le_right δ (min (p.1 - (σ₀ - Tm')) (σ₀ + Tp' - p.1))
      have h3 := min_le_left (p.1 - (σ₀ - Tm')) (σ₀ + Tp' - p.1)
      have h4 := min_le_right (p.1 - (σ₀ - Tm')) (σ₀ + Tp' - p.1)
      exact ⟨⟨by linarith [hσ.1], by linarith [hσ.2]⟩, ⟨by linarith [hσ.1], by linarith [hσ.2]⟩⟩
    refine ⟨⟨K.lim, (dim_eq_of_isLocalDiffeomorphAt (hldk (c k).1)).trans
      ((RegularChart.dim_eq_of_toSpaceTime_eq_of_mem _ _ _ _ hck).trans
        (dim_eq_of_isLocalDiffeomorphAt (St.isLocalDiffeomorph _ p.2)).symm),
      U ∩ riemannianBallOf (St.limit σ₀) y₀ ρ,
      hUo.inter (LocalFlowLimitAdapter.isOpen_riemannianBallOf _ _ _), ⟨hpU, hp.2⟩,
      inter_subset_right, _, hδ', fun σ hσ => (hδw σ hσ).2, χ, hχs.mono inter_subset_left,
      fun σ hσ => ⟨interior_subset (hδint σ (hδw σ hσ).1), fun y hy =>
        ⟨hpin σ (hδw σ hσ).1 (hδw σ hσ).2 y hy.1 hy.2 _, hiso σ (hδw σ hσ).1 y hy.1⟩⟩⟩,
      fun v' hv => ?_⟩
    have hp1 : p.1 ∈ Ioo (p.1 - δ) (p.1 + δ) := ⟨by linarith, by linarith⟩
    exact (ha v' (fun u hu x hx => (hv u hu x hx).imp fun s ⟨hs, h⟩ =>
      ⟨hs, ((hns₂.comp hκ).comp hns₃).tendsto_atTop.eventually h⟩) p.2 hpU p.1 hp1
        (interior_subset (hδint _ hp1))).trans
      (congrArg _ (hpin p.1 hp1 hp.1 p.2 hpU hp.2 _).symm)
  have hBo : IsOpen (riemannianBallOf (St.limit σ₀) y₀ ρ) :=
    LocalFlowLimitAdapter.isOpen_riemannianBallOf _ _ _
  have hσ₀S : ∀ y ∈ riemannianBallOf (St.limit σ₀) y₀ ρ,
      (σ₀, y) ∈ Ioo (σ₀ - Tm') (σ₀ + Tp') ×ˢ riemannianBallOf (St.limit σ₀) y₀ ρ :=
    fun y hy => ⟨⟨by linarith, by linarith⟩, hy⟩
  have hy₀ : y₀ ∈ riemannianBallOf (St.limit σ₀) y₀ ρ := by
    change riemannianEDistOf _ y₀ y₀ < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 hρ
  have hE1 : W (σ₀, y₀) = z := Subtype.ext (pointConvergesWithin_unique_of_mem_smoothSet hS hI hIn
    hcompat (St.strictMono_sub.comp hψ) (hsm _ (hσ₀S y₀ hy₀)) (hzP z (𝓢.mem_sliceBall_self hρ)).1
    (htopW _ (hσ₀S y₀ hy₀)) (hWc _ (hσ₀S y₀ hy₀) _ fun _ _ => rfl)
    (St.pointConvergesWithin_comp (hns₂.comp hκ) hσ₀I hbase (fun k =>
      (St.chart (ns (ns₂ (κ k)))).toSpaceTime (St.toCarrier _ y₀, ⟨_, St.times_mem _ σ₀ hσ₀I⟩))
      fun _ _ => rfl))
  -- R10 at `σ₀`: `X (σ₀, ·)` read in the slice manifold of `R^∞` at `τ∞ + σ₀`
  have hsl : ∀ y ∈ riemannianBallOf (St.limit σ₀) y₀ ρ, ∃ φ : (P none).flow.RegularChart,
      ∃ ht : τInf + σ₀ ∈ φ.openTimes, ∃ hn : φ.dim = St.dim, ∃ χ : St.domain → φ.Carrier,
        ContMDiffAt (𝓡 St.dim) (𝓡 φ.dim) ∞ χ y ∧
        (∀ᶠ y' in 𝓝 y, (φ.toSliceManifold ht hn (χ y') : (P none).flow.regularPart) =
          W (σ₀, y')) ∧ ∀ e : TangentSpace (𝓡 St.dim) y, (St.limit σ₀).inner y e e ≤
          1 ^ 2 * (φ.metric (τInf + σ₀)).inner (χ y) (mfderiv (𝓡 St.dim) (𝓡 φ.dim) χ y e)
            (mfderiv (𝓡 St.dim) (𝓡 φ.dim) χ y e) := by
    intro y hy
    obtain ⟨⟨φ, hn, U, hUo, hyU, -, δ, hδ, -, χ, hχs, hX⟩, -⟩ := hloc _ (hσ₀S y hy)
    have hi : τInf + σ₀ ∈ interior φ.times := interior_maximal
      (t := Ioo (τInf + σ₀ - δ) (τInf + σ₀ + δ)) (fun s hs => by
        simpa using (hX (s - τInf) ⟨by linarith [hs.1], by linarith [hs.2]⟩).1)
      isOpen_Ioo ⟨by linarith, by linarith⟩
    obtain ⟨hσt, hX0⟩ := hX σ₀ ⟨by linarith, by linarith⟩
    refine ⟨φ, ⟨interior_subset hi, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hi)⟩,
      hn, χ, hχs.contMDiffAt (hUo.mem_nhds hyU), ?_, fun e => ?_⟩
    · filter_upwards [hUo.mem_nhds hyU] with y' hy'
      exact Subtype.ext (hX0 y' hy').1.symm
    · rw [one_pow, one_mul, (hX0 y hyU).2 e e]
  have : Nonempty (SliceManifold (P none).flow (τInf + σ₀) St.dim) :=
    let ⟨_, _, _, χ, _, _, _⟩ := hsl y₀ hy₀
    ⟨_root_.Bamler.MetricFlow.RegularChart.toSliceManifold _ ‹_› ‹_› (χ y₀)⟩
  let f₀ : St.domain → SliceManifold (P none).flow (τInf + σ₀) St.dim := fun y =>
    Classical.epsilon fun w => (w : (P none).flow.regularPart) = W (σ₀, y)
  have hf₀ : ∀ y ∈ riemannianBallOf (St.limit σ₀) y₀ ρ,
      (f₀ y : (P none).flow.regularPart) = W (σ₀, y) := fun y hy => by
    obtain ⟨φ, ht, hn, χ, -, hev, -⟩ := hsl y hy
    exact Classical.epsilon_spec (p := fun w : SliceManifold (P none).flow (τInf + σ₀) St.dim =>
      (w : (P none).flow.regularPart) = W (σ₀, y)) ⟨_, hev.self_of_nhds⟩
  have honto : ∀ x ∈ 𝓢.sliceBall z ρ, ∃ y ∈ riemannianBallOf (St.limit σ₀) y₀ ρ,
      W (σ₀, y) = x := by
    intro x hx
    obtain ⟨A, hA0, hxA, hAρ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hx.2
    have hAρ' := (ENNReal.ofReal_lt_ofReal_iff hρ).1 hAρ
    have hfz : (f₀ y₀ : (P none).flow.regularPart) = z := (hf₀ y₀ hy₀).trans hE1
    have hlt : ∀ {R' : ℝ}, (A + ρ) / 2 < R' → riemannianClosedBallOf (St.limit σ₀) y₀
        ((A + ρ) / 2) ⊆ riemannianBallOf (St.limit σ₀) y₀ R' := fun hR w hw =>
      lt_of_le_of_lt hw ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hR)
    obtain ⟨x', hx'⟩ := SliceManifold.exists_val_eq_of_sliceEDist_lt_top (hI none) (hIn none)
      (hcompat none) (f₀ y₀) (y := x) (by rw [hfz, ← hz']; exact hx.2.trans ENNReal.ofReal_lt_top)
    obtain ⟨y, hy, hyx⟩ := subset_image_riemannianClosedBallOf (St.limit σ₀) f₀ hBo
      (fun y hy y' hy' he => congrArg Prod.snd (hinj (hσ₀S y hy) (hσ₀S y' hy')
        (congrArg Subtype.val ((hf₀ y hy).symm.trans ((congrArg _ he).trans (hf₀ y' hy'))))))
      one_pos (fun y hy => let ⟨φ, ht, hn, χ, hχ, hev, hlow⟩ := hsl y hy
        ⟨φ, ht, hn, χ, hχ, (hev.and (hBo.mem_nhds hy)).mono fun y' h =>
          SliceManifold.ext ((hf₀ y' h.2).trans h.1.symm), hlow⟩)
      (R := (A + ρ) / 2) (a := A)
      ((hball ((A + ρ) / 2 + (ρ - A) / 4) (by linarith)).of_isClosed_subset
        (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)
        ((hlt (by linarith)).trans subset_closure)) (hlt (by linarith)) (by linarith)
      (show riemannianEDistOf _ (f₀ y₀) x' < _ by
        rw [← SliceManifold.sliceEDist_eq_riemannianEDistOf (hI none) (hIn none) (hcompat none),
          hfz, hx', ← hz']
        exact hxA)
    exact ⟨y, hlt (by linarith) hy,
      (hf₀ y (hlt (by linarith) hy)).symm.trans ((congrArg SliceManifold.val hyx).trans hx')⟩
  -- the image is `P°`: onto at `σ₀`, then along the worldlines (R5, B2)
  have himage : (fun p => (W p : (P none).flow.SpaceTime)) ''
      (Ioo (σ₀ - Tm') (σ₀ + Tp') ×ˢ riemannianBallOf (St.limit σ₀) y₀ ρ) =
      Subtype.val '' 𝓢.openParabolicNbhd z ρ Tm' Tp' := by
    refine Subset.antisymm (fun _ ⟨p, hp, he⟩ => ⟨_, hWP p hp, he⟩) ?_
    rintro _ ⟨v, hvP, rfl⟩
    have hv := hvP.1
    have hvt := hvP.2
    obtain ⟨w, hw, s, -, hsv⟩ := 𝓢.mem_parabolicNbhd.1 hv
    obtain ⟨y, hy, rfl⟩ := honto w hw
    have hvt' : s ∈ Ioo (τInf + σ₀ - Tm') (τInf + σ₀ + Tp') := by
      rw [← hsv.time_eq, ← hz']; exact hvt
    have hs : s - τInf ∈ Ioo (σ₀ - Tm') (σ₀ + Tp') :=
      ⟨by linarith [hvt'.1], by linarith [hvt'.2]⟩
    refine ⟨(s - τInf, y), ⟨hs, hy⟩, pointConvergesWithin_unique_of_mem_smoothSet hS hI hIn hcompat
      (St.strictMono_sub.comp hψ) (hsm _ ⟨hs, hy⟩) (hR ⟨v, hvP, rfl⟩) (htopW _ ⟨hs, hy⟩)
      (hWc _ ⟨hs, hy⟩ (fun k => (St.chart (ns (ns₂ (κ k)))).toSpaceTime
        (St.toCarrier _ y, ⟨_, St.times_mem _ _ (Ioo_subset_Icc_self (hwin hs))⟩)) fun _ _ => rfl)
      (St.pointConvergesWithin_of_survivesTo hS hψ y hσ₀ (hwin hs) (hWt _ (hσ₀S y hy))
        (by rwa [add_sub_cancel]) (fun s' hs' v' hv' => hR ⟨v', hP _ hw s' ?_ v' hv', rfl⟩)
        ⟨st, hst, by linarith, by linarith [hs.2]⟩ (hWc _ (hσ₀S y hy)) _ fun _ _ => rfl)⟩
    rcases mem_uIcc.1 hs' with h | h <;> constructor <;> linarith [h.1, h.2, hvt'.1, hvt'.2]
  refine ⟨ns₂ ∘ κ, hns₂.comp hκ, fun p => W p, congrArg Subtype.val hE1, hinj, himage,
    fun p hp => ?_, hWc, fun v' hv p hp => (hloc p hp).2 v' hv⟩
  obtain ⟨φ, -, h⟩ := (hloc p hp).1
  exact ⟨φ, h⟩

/-- **Claim 9.24.1 (a), (b)** (Bamler 2023, Theorem 9.24, TeX l.6244–6256; frozen paper-form
statement, the related development review notes). Let `St` be a parabolic stage of `x_i → x_∞` whose window contains
`[-T⁻₁, T⁺₁]` and whose capture radius is at least `D₁`, so that the stage contains
`P°(x′; D₁, -T⁻₁, T⁺₁)` as `(-T⁻₁, T⁺₁) × B_{g′_0}(x′, D₁)`. If `P°(x_∞; D₁, -T⁻₁, T⁺₁) ⊆ R*` is
unscathed and its window lies in `I^∞`, then along a further subsequence `κ` of `ns` there is `χ`
from the stage part over `P°(x′; D₁, …)` onto `P°(x_∞; D₁, …)`, injective, with `χ(x′) = x_∞`,
chartwise a time-preserving, `∂_t`-preserving isometry, (b) `ψ′_{ns (κ k)}(y′) → χ(y′)` within
`𝔉`, and (a) `v′ = v^∞ ∘ χ` for every locally uniform limit `v′` of the stage densities along
`ns`. Label **C** (see the module docstring). From the core at `(σ₀, y₀) = (0, center)`. -/
theorem ParabolicStage.claim9241_ab {H : ℝ≥0} (hS : Setting P C J H)
    {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
    {hcompat : RegularPartsCompatible P} {xInf : (P none).flow.SpaceTime}
    {xs : ∀ n, (P (some n)).flow.SpaceTime}
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    {D Tm Tp a b r : ℝ} (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r)
    {ns : ℕ → ℕ} (hns : StrictMono ns) (hx : xInf ∈ (P none).flow.regularPart)
    {D₁ T₁m T₁p : ℝ} (hD₁ : 0 < D₁) (hT₁m : 0 < T₁m) (hT₁p : 0 < T₁p)
    (hD₁r : D₁ ≤ r) (haT : a ≤ -T₁m) (hbT : T₁p ≤ b)
    (hbot : ∃ s ∈ I none, s ≤ (xInf.time : ℝ) - T₁m)
    (htop : ∃ s ∈ I none, (xInf.time : ℝ) + T₁p ≤ s)
    (hU : (regularSpacetime hI hIn hcompat none).IsOpenUnscathed ⟨xInf, hx⟩ D₁ T₁m T₁p)
    (hR : Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨xInf, hx⟩
      D₁ T₁m T₁p ⊆ smoothSet C J hI hIn hcompat) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ X : ℝ × St.domain → (P none).flow.SpaceTime,
      X (0, ⟨St.center, St.center_mem⟩) = xInf ∧
      InjOn X (Ioo (-T₁m) T₁p ×ˢ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ D₁) ∧
      X '' (Ioo (-T₁m) T₁p ×ˢ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ D₁) =
        Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨xInf, hx⟩
          D₁ T₁m T₁p ∧
      (∀ p ∈ Ioo (-T₁m) T₁p ×ˢ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ D₁,
        ∃ φ : (P none).flow.RegularChart, ∃ W : Set St.domain, IsOpen W ∧ p.2 ∈ W ∧
          W ⊆ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ D₁ ∧ ∃ δ : ℝ, 0 < δ ∧
          Ioo (p.1 - δ) (p.1 + δ) ⊆ Ioo (-T₁m) T₁p ∧
          ∃ χ : St.domain → φ.Carrier, ContMDiffOn (𝓡 St.dim) (𝓡 φ.dim) ∞ χ W ∧
            ∀ σ ∈ Ioo (p.1 - δ) (p.1 + δ), ∃ hσ : (xInf.time : ℝ) + σ ∈ φ.times, ∀ y ∈ W,
              X (σ, y) = φ.toSpaceTime (χ y, ⟨_, hσ⟩) ∧
              ∀ e₁ e₂ : TangentSpace (𝓡 St.dim) y,
                (φ.metric ((xInf.time : ℝ) + σ)).inner (χ y)
                  (mfderiv (𝓡 St.dim) (𝓡 φ.dim) χ y e₁)
                  (mfderiv (𝓡 St.dim) (𝓡 φ.dim) χ y e₂) = (St.limit σ).inner y e₁ e₂) ∧
      (∀ p ∈ Ioo (-T₁m) T₁p ×ˢ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ D₁,
        ∀ ys : ∀ k, (P (some (St.sub (ns (κ k))))).flow.SpaceTime,
        (∀ k (h : ((xs (St.sub (ns (κ k)))).time : ℝ) + p.1 ∈ (St.chart (ns (κ k))).times),
          ys k = (St.chart (ns (κ k))).toSpaceTime (St.toCarrier (ns (κ k)) p.2, ⟨_, h⟩)) →
        (C.reindex (Option.map (St.sub ∘ ns ∘ κ))).PointConvergesWithin
          (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns ∘ κ))) (X p) ys o).time)
          (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns ∘ κ))) (X p) ys o).point) J) ∧
      (∀ v' : ℝ × St.domain → ℝ,
        TendstoLocallyUniformlyOn (fun k z => pullFun (St.chart (ns k)) (St.toCarrier (ns k))
            (nonterminalDensity (hI (some (St.sub (ns k)))) (P (some (St.sub (ns k)))).conjugate)
            (((xs (St.sub (ns k))).time : ℝ) + z.1, z.2)) v' atTop (Ioo a b ×ˢ univ) →
        ∀ p ∈ Ioo (-T₁m) T₁p ×ˢ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ D₁,
          v' p = nonterminalDensity (hI none) (P none).conjugate (X p)) := by
  have hψ : StrictMono (St.sub ∘ ns) := St.strictMono_sub.comp hns
  have h0 : (0 : ℝ) ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hbase : ∀ ys : ∀ k, (P (some (St.sub (ns k)))).flow.SpaceTime,
      (∀ k (h : ((xs (St.sub (ns k))).time : ℝ) + 0 ∈ (St.chart (ns k)).times),
        ys k = (St.chart (ns k)).toSpaceTime
          (St.toCarrier (ns k) ⟨St.center, St.center_mem⟩, ⟨_, h⟩)) →
      (C.reindex (Option.map (St.sub ∘ ns))).PointConvergesWithin
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns)))
          ((⟨xInf, hx⟩ : (P none).flow.regularPart) : (P none).flow.SpaceTime) ys o).time)
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns)))
          ((⟨xInf, hx⟩ : (P none).flow.regularPart) : (P none).flow.SpaceTime) ys o).point) J := by
    intro ys hys
    obtain rfl : ys = fun k => xs (St.sub (ns k)) := funext fun k => by
      have h := St.times_mem (ns k) 0 h0
      have h' : ((xs (St.sub (ns k))).time : ℝ) ∈ (St.chart (ns k)).times := by
        simpa only [add_zero] using h
      have e : (⟨_, h⟩ : (St.chart (ns k)).times) = ⟨_, h'⟩ := Subtype.ext (add_zero _)
      rw [hys k h]
      exact (congrArg (fun u => (St.chart (ns k)).toSpaceTime
        (St.toCarrier (ns k) ⟨St.center, St.center_mem⟩, u)) e).trans (St.center_eq (ns k) h')
    exact (pointConvergesWithin_congr (extend_comp (St.sub ∘ ns) xInf xs) J).mp
      (hconv.comp_strictMono hψ)
  have hwin : Ioo (0 - T₁m) (0 + T₁p) ⊆ Ioo a b := by
    rw [zero_sub, zero_add]
    exact Ioo_subset_Ioo haT hbT
  obtain ⟨κ, hκ, X, hX0, hXi, hXim, hiso, hb, ha⟩ :=
    ParabolicStage.exists_limitIdentification hS St hns ⟨St.center, St.center_mem⟩
      (σ₀ := 0) (τInf := (xInf.time : ℝ)) ⟨xInf, hx⟩ (add_zero _).symm hbase hD₁ hT₁m hT₁p hwin
      (by simpa only [add_zero] using hbot) (by simpa only [add_zero] using htop)
      (fun ρ' hρ' => (St.ball ρ' (lt_of_lt_of_le hρ' hD₁r)).1) hU hR
  rw [zero_sub, zero_add] at hXi hXim hiso hb ha
  exact ⟨κ, hκ, X, hX0, hXi, hXim, hiso, hb, ha⟩

end Bamler.MetricFlow.SmoothConvergence
