/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSplitGradBoundProof
import RicciFlow.Bamler.Structure.CentredLimitSpaceTimeChartFamilyChildren
import RicciFlow.Bamler.Structure.CentredLimitCentreCaptureProof
import RicciFlow.Bamler.Structure.CentredLimitCentreChartProof
import RicciFlow.Bamler.Structure.LimitRowFloorPointsCloseProof

/-! # The pointwise gradient bound on row balls, over the space-time chart family

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7125–7140 (`Lem_splitting_map_HE_control_beyond`, `Lem_conv_P_star`); Bamler II,
arXiv:2008.09298v2, Theorem 9.31.

`centredLimitSplitGradPointwise_of_chartFamily` proves the frozen
`CentredLimitSplitGradPointwiseStatement` (`CentredLimitSplitGradBoundProof.lean`) from the
frozen `CentredLimitSpaceTimeChartFamilyStatement` (`CentredLimitTieSpaceTimeSliceChildren.lean`),
and `centredLimitSplitGradPointwise_of_jetBound` from the weaker
`CentredChartFamilyJetBoundStatement`, through `centredLimitSpaceTimeChartFamily_of_jetBound`.

The route. The chart family gives one family `F` of space-time maps around the regular chart `c`
with uniform jet bounds of the pulled-back coordinates, whose time-`(-1/2)` slice is a slice
convergence `Lc` (charts `F.map i (·, -1/2)`), with the reach at every chart point along
`κ ∘ σ`. In the chart `c' = chartAt q'` of `c.Carrier`, on the coordinate ball
`K₀ = B̄(c' q', r/2)`:

* the pulled-back row metrics at time `zᵢ` are eventually `≥ λ/2` (the limit metric is
  coercive on `K₀` and the slice metrics converge in `C⁰`);
* the first jets of the pulled-back coordinates are eventually `≤ C_b` (`coord_bounded` at
  `K₀ × {-1/2}`, restricted to the time slice by `norm_iteratedFDeriv_timeSlice_le`).

`abs_mvfderiv_le_of_pullbackLower` (generic) turns these into `|dfₓ v| ≤ C_b (λ/2)^{-1/2} |v|`
at every chart image point (the differential of the chart is onto, by the lower bound and
`dim = 4`). The neighbourhood is `U = c(c'⁻¹ B(c' q', r/4) × times)`. A row sequence converging
within `C` to `c(q₁, -1/2) ∈ U` is eventually close to the chart image of `q₁` (the floor
`limitRowConvergentPointFloor` and `limitRowFloorPointsClose'` against the reach), so its
`2ρ`-balls, `ρ = √(λ/2) r / 16`, are captured by the chart from `B̄(c' q₁, r/4) ⊆ K₀`
(`chartBallCapture'`).

No statement here takes `hCharts`, Prop 17.3, a Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, a
Nash transfer, `NoncollapsedRFLimit*`, `ℛ = ℛ*`, `Box210NullEvery`, fixed-time nullity,
`prop161_frontier`, `cor162_canonical_frontier`, an all-`φ`/all-`Δ` hypothesis,
`CentredPastRadiusFloor`, `WindowCurvatureBound`, `Enlarged*` or `CurvatureDecay`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## A gradient bound through a chart with a metric lower bound (generic) -/

section Generic

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup

/-- **Gradient bound through a chart.** If `Φ : ℝᵈ → M`, `d = dim M`, has pulled-back metric
`≥ λ |w|²` at `y` and `‖D(f ∘ Φ)_y‖ ≤ C_b`, then `|df_{Φ y}(v)| ≤ C_b λ^{-1/2} |v|_g` for every
tangent vector `v` at `Φ y`: `dΦ_y` is injective, hence onto, and `v = dΦ_y w` with
`√λ |w| ≤ |v|_g`. -/
theorem abs_mvfderiv_le_of_pullbackLower {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hd : d = Module.finrank ℝ E)
    {Φ : EuclideanSpace ℝ (Fin d) → M} {f : M → ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hΦ : MDifferentiableAt (𝓡 d) 𝓘(ℝ, E) Φ y)
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (Φ y)) {lam Cb : ℝ} (hlam : 0 < lam)
    (hlow : ∀ w : EuclideanSpace ℝ (Fin d),
      lam * ‖w‖ ^ 2 ≤ pullbackMetricCoefficients g Φ y w w)
    (hCb : ‖fderiv ℝ (f ∘ Φ) y‖ ≤ Cb) (v : TangentSpace 𝓘(ℝ, E) (Φ y)) :
    |mvfderiv 𝓘(ℝ, E) f (Φ y) v| ≤ Cb / Real.sqrt lam * Real.sqrt (g.inner (Φ y) v v) := by
  set D := mfderiv (𝓡 d) 𝓘(ℝ, E) Φ y with hD
  have hinj : Function.Injective D := by
    refine (injective_iff_map_eq_zero D).mpr fun (w : EuclideanSpace ℝ (Fin d)) hw => ?_
    have h1 : lam * ‖w‖ ^ 2 ≤ g.inner (Φ y) (D w) (D w) := hlow w
    rw [hw] at h1
    simp only [map_zero] at h1
    have h2 : ‖w‖ ^ 2 = 0 :=
      le_antisymm (by nlinarith [sq_nonneg ‖w‖]) (sq_nonneg _)
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin]
    exact hd
  have hsurj : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap) hdim).1 hinj
  obtain ⟨w, hwv⟩ : ∃ w : EuclideanSpace ℝ (Fin d), D w = v := hsurj v
  subst hwv
  have hcomp := mvfderiv_comp_apply y hf hΦ w
  rw [mvfderiv_eq_fderiv] at hcomp
  have hfd : fderiv ℝ (f ∘ Φ) y w = mvfderiv 𝓘(ℝ, E) f (Φ y) (D w) := hcomp
  have hG : lam * ‖w‖ ^ 2 ≤ g.inner (Φ y) (D w) (D w) := hlow w
  have hsl : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  have hsq : Real.sqrt lam * ‖w‖ ≤ Real.sqrt (g.inner (Φ y) (D w) (D w)) := by
    rw [← Real.sqrt_sq (norm_nonneg w), ← Real.sqrt_mul hlam.le]
    exact Real.sqrt_le_sqrt hG
  have hw : ‖w‖ ≤ Real.sqrt (g.inner (Φ y) (D w) (D w)) / Real.sqrt lam := by
    rw [le_div_iff₀ hsl]
    linarith
  have hC0 : 0 ≤ Cb := (norm_nonneg _).trans hCb
  rw [← hfd]
  calc |fderiv ℝ (f ∘ Φ) y w| ≤ ‖fderiv ℝ (f ∘ Φ) y‖ * ‖w‖ := by
        rw [← Real.norm_eq_abs]
        exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ Cb * (Real.sqrt (g.inner (Φ y) (D w) (D w)) / Real.sqrt lam) :=
        mul_le_mul hCb hw (norm_nonneg _) hC0
    _ = Cb / Real.sqrt lam * Real.sqrt (g.inner (Φ y) (D w) (D w)) := by ring

end Generic

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-! ## The pointwise gradient bound over the chart family -/

/-- **`CentredLimitSplitGradPointwiseStatement` over the space-time chart family** (see the
module docstring). The family is taken along `κ' = σ`; its slice at `-1/2` gives the metric
floor and the capture, its jet bounds the differential bound. -/
theorem centredLimitSplitGradPointwise_of_chartFamily
    (hfam : CentredLimitSpaceTimeChartFamilyStatement.{u} E) :
    CentredLimitSplitGradPointwiseStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
    σ hσ c hc hint hcd q'
  obtain ⟨ε, hε, -, F, hreach⟩ := hfam hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ
    c₀ q₀ hq₀ hc₀d hc₀t hconv σ hσ c hc hint hcd
  have htol := h.limitRow_tolerance_tendsto Y hent
  have hκσ : StrictMono (κ ∘ σ) := hκ.comp hσ
  have hκσt : Tendsto (fun n => κ (σ n)) atTop atTop := hκσ.tendsto_atTop
  have hd : c.dim = Module.finrank ℝ E := hcd.trans hdim.symm
  have hs : (-1 / 2 : ℝ) ∈ Ioo (-1 / 2 - ε) (-1 / 2 + ε) := ⟨by linarith, by linarith⟩
  have hchart : ∀ i q, (F.slice (-1 / 2) hs).chart i q = F.map i (q, -1 / 2) :=
    F.slice_chart _ hs
  have ht : ∀ i, (h.limitRow Y hent (φ i)).T + -1 / 2 = (z (φ i)).time := fun i => by
    change (z (φ i)).time + 1 / 2 + -1 / 2 = (z (φ i)).time
    ring
  set Lc := F.slice (-1 / 2) hs with hLc
  -- the chart `c'` of `c.Carrier` at `q'` and the coordinate balls
  set c' := chartAt (EuclideanSpace ℝ (Fin c.dim)) q' with hc'def
  have hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier := chart_mem_atlas _ q'
  have hsrc : q' ∈ c'.source := mem_chart_source _ q'
  set z₀ := c' q' with hz₀def
  obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.mp c'.open_target z₀ (c'.map_source hsrc)
  have hK3t : closedBall z₀ (3 * r / 4) ⊆ c'.target :=
    (closedBall_subset_ball (by linarith)).trans hrt
  have hKt : closedBall z₀ (r / 2) ⊆ c'.target :=
    (closedBall_subset_closedBall (by linarith)).trans hK3t
  have hKc : IsCompact (closedBall z₀ (r / 2)) := isCompact_closedBall _ _
  have hK3c : IsCompact (c'.symm '' closedBall z₀ (3 * r / 4)) :=
    (isCompact_closedBall _ _).image_of_continuousOn (c'.continuousOn_symm.mono hK3t)
  -- the limit coordinate metric is uniformly positive on `K₀`
  have hcont : ContinuousOn (pullbackMetricCoefficients (c.metric (-1 / 2)) c'.symm)
      (closedBall z₀ (r / 2)) :=
    ((c.metric (-1 / 2)).contDiffOn_pullback_inner (r := ∞) (s := ∞) le_rfl (by simp)
      c'.open_target contMDiffOn_chart_symm).continuousOn.mono hKt
  obtain ⟨lam, hlam, hlamK⟩ := exists_pos_mul_norm_sq_le_bilinear_of_isCompact hKc _ hcont
    fun u hu v hv => pullbackMetricCoefficients_chartAt_symm_pos _ q' (hKt hu) hv
  -- the `C⁰` convergence of the coordinate metrics gives the floor `λ/2` on `K₀`
  obtain ⟨k1, hk1⟩ := Lc.metric_converges c' hc' _ hKt hKc 0 (lam / 2) (half_pos hlam)
  have hlow : ∀ j, k1 ≤ j → ∀ u ∈ closedBall z₀ (r / 2), ∀ v : EuclideanSpace ℝ (Fin c.dim),
      lam / 2 * ‖v‖ ^ 2 ≤ pullbackMetricCoefficients
        ((h.limitRow Y hent (φ j)).S.base.metric ((h.limitRow Y hent (φ j)).T + -1 / 2))
        (Lc.chart j ∘ c'.symm) u v v := by
    intro j hj u hu v
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hs0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set v₁ := ‖v‖⁻¹ • v with hv₁def
    have hv₁ : ‖v₁‖ = 1 := by
      rw [hv₁def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hs0.ne']
    have hvv : v = ‖v‖ • v₁ := by
      rw [hv₁def, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
    have hmem : (u, v₁, v₁) ∈ closedBall z₀ (r / 2) ×ˢ
        (closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1 ×ˢ
          closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1) :=
      ⟨hu, mem_closedBall_zero_iff.mpr hv₁.le, mem_closedBall_zero_iff.mpr hv₁.le⟩
    have h1 := hk1 j hj 0 le_rfl _ hmem
    simp only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
    have h1' : |pullbackMetricCoefficients
          ((h.limitRow Y hent (φ j)).S.base.metric ((h.limitRow Y hent (φ j)).T + -1 / 2))
          (Lc.chart j ∘ c'.symm) u v₁ v₁ -
          pullbackMetricCoefficients (c.metric (-1 / 2)) c'.symm u v₁ v₁| ≤ lam / 2 := h1
    have h2 := hlamK u hu v₁
    rw [hv₁, one_pow, mul_one] at h2
    have h3 := (abs_le.mp h1').1
    have hB : lam / 2 ≤ pullbackMetricCoefficients
        ((h.limitRow Y hent (φ j)).S.base.metric ((h.limitRow Y hent (φ j)).T + -1 / 2))
        (Lc.chart j ∘ c'.symm) u v₁ v₁ := by
      linarith
    conv_rhs => rw [hvv]
    simp only [map_smul, smul_apply, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hB (mul_self_nonneg ‖v‖)]
  -- the jet bounds on `K₀ × {-1/2}`
  have hKs : IsCompact (closedBall z₀ (r / 2) ×ˢ ({-1 / 2} : Set ℝ)) :=
    hKc.prod isCompact_singleton
  have hKsub : closedBall z₀ (r / 2) ×ˢ ({-1 / 2} : Set ℝ) ⊆
      c'.target ×ˢ Ioo (-1 / 2 - ε) (-1 / 2 + ε) :=
    prod_mono hKt (singleton_subset_iff.2 hs)
  choose Cb hCb using fun j => F.coord_bounded j c' hc' _ hKs hKsub 1
  set Cbm := max (Cb 0) (Cb 1) with hCbm
  have hCbm' : ∀ a, Cb a ≤ Cbm := by
    intro a
    fin_cases a
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hCall := eventually_all.2 fun a => (hCb a).mono fun i hi x hx =>
    (hi x hx).trans (hCbm' a)
  -- the space-time domains eventually contain `K₀ × {-1/2}`
  have hψc : ContinuousOn (fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ => (c'.symm x.1, x.2))
      (c'.target ×ˢ univ) :=
    (c'.continuousOn_symm.comp continuous_fst.continuousOn fun x hx => hx.1).prodMk
      continuous_snd.continuousOn
  have hKimg : IsCompact ((fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ => (c'.symm x.1, x.2)) ''
      (closedBall z₀ (r / 2) ×ˢ ({-1 / 2} : Set ℝ))) :=
    hKs.image_of_continuousOn (hψc.mono fun x hx => ⟨hKt hx.1, trivial⟩)
  have hexF := F.exhausts _ hKimg (by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨trivial, ?_⟩
    have hx2 : x.2 = -1 / 2 := hx.2
    change x.2 ∈ Ioo (-1 / 2 - ε) (-1 / 2 + ε)
    rw [hx2]
    exact hs)
  have hexL := Lc.exhausts _ hK3c
  -- the differential bound of the slice coordinates on `K₀`
  have hjet : ∀ i, (∀ a : Fin 2, ∀ x ∈ closedBall z₀ (r / 2) ×ˢ ({-1 / 2} : Set ℝ),
        ‖iteratedFDeriv ℝ 1 (fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
          centredPoleCoords B y (fun i => (z i).time) p (φ i) a
            ((h.limitRow Y hent (φ i)).T + x.2) (F.map i (c'.symm x.1, x.2))) x‖ ≤ Cbm) →
      ((fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ => (c'.symm x.1, x.2)) ''
        (closedBall z₀ (r / 2) ×ˢ ({-1 / 2} : Set ℝ)) ⊆ F.domain i) →
      ∀ a : Fin 2, ∀ u ∈ closedBall z₀ (r / 2),
        ‖fderiv ℝ (centredSplitCoord (B (φ i)) (y (φ i)) (z (φ i)).time (p (φ i)) a ∘
          (Lc.chart i ∘ c'.symm)) u‖ ≤ Cbm := by
    intro i hJ hD a u hu
    set G : EuclideanSpace ℝ (Fin c.dim) × ℝ → ℝ := fun x =>
      centredPoleCoords B y (fun i => (z i).time) p (φ i) a
        ((h.limitRow Y hent (φ i)).T + x.2) (F.map i (c'.symm x.1, x.2)) with hGdef
    set W := (c'.target ×ˢ univ) ∩
      (fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ => (c'.symm x.1, x.2)) ⁻¹' F.domain i
    have hW : IsOpen W :=
      hψc.isOpen_inter_preimage (c'.open_target.prod isOpen_univ) (F.domain_open i)
    have hGs : ContDiffOn ℝ ∞ G W := fun x hx =>
      (contDiffAt_chart_prod_of_contMDiffAt hc' hx.1.1
        ((F.coord_smooth i a).contMDiffAt ((F.domain_open i).mem_nhds hx.2))).contDiffWithinAt
    have huK : (u, (-1 / 2 : ℝ)) ∈ closedBall z₀ (r / 2) ×ˢ ({-1 / 2} : Set ℝ) :=
      ⟨hu, rfl⟩
    have huW : (u, (-1 / 2 : ℝ)) ∈ W := ⟨⟨hKt hu, trivial⟩, hD ⟨_, huK, rfl⟩⟩
    have h1 := norm_iteratedFDeriv_timeSlice_le hW hGs huW 1
    have hfun : (fun u' => G (u', -1 / 2)) =
        centredSplitCoord (B (φ i)) (y (φ i)) (z (φ i)).time (p (φ i)) a ∘
          (Lc.chart i ∘ c'.symm) := by
      funext u'
      change centredPoleCoords B y (fun i => (z i).time) p (φ i) a
        ((h.limitRow Y hent (φ i)).T + -1 / 2) (F.map i (c'.symm u', -1 / 2)) =
        centredSplitCoord (B (φ i)) (y (φ i)) (z (φ i)).time (p (φ i)) a
          (Lc.chart i (c'.symm u'))
      rw [hchart, ht]
      rfl
    rw [hfun, norm_iteratedFDeriv_one] at h1
    exact h1.trans (hJ a _ huK)
  -- the constants
  have hsl : 0 < Real.sqrt (lam / 2) := Real.sqrt_pos.2 (half_pos hlam)
  set ρ : ℝ := Real.sqrt (lam / 2) * (r / 4) / 4 with hρdef
  have hρ : 0 < ρ := by positivity
  refine ⟨c.toSpaceTime '' ((c'.source ∩ c' ⁻¹' ball z₀ (r / 4)) ×ˢ univ), ?_,
    (Cbm / Real.sqrt (lam / 2)).toNNReal, ρ, hρ, ?_⟩
  · refine (c.isOpenEmbedding_toSpaceTime.isOpenMap _
      ((c'.continuousOn.isOpen_inter_preimage c'.open_source isOpen_ball).prod
        isOpen_univ)).mem_nhds ⟨(q', ⟨-1 / 2, hc⟩), ⟨⟨hsrc, ?_⟩, trivial⟩, rfl⟩
    exact mem_ball_self (by linarith)
  rintro _ ⟨⟨q₁, τ⟩, ⟨⟨hq₁s, hq₁b⟩, -⟩, rfl⟩ xs hxs
  obtain rfl : τ = ⟨-1 / 2, hc⟩ := Subtype.ext (centredLimitPointsConverge_time hxs)
  -- the row points are eventually close to the chart image of `q₁` (Theorem 9.31(c))
  have hreg : c.toSpaceTime (q₁, ⟨-1 / 2, hc⟩) ∈ R.flow.regularPart :=
    ⟨c, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hint),
      ⟨(q₁, ⟨-1 / 2, hc⟩), rfl⟩⟩
  have hxs' : LimitRowAlongPointsConverge C (κ ∘ σ) (fun _ => -(1 / 2)) xs
      (c.toSpaceTime (q₁, ⟨-1 / 2, hc⟩)) := by
    obtain ⟨ws, hws, hcw⟩ := hxs
    exact ⟨ws, fun k => ⟨(hws k).1.trans (by norm_num), (hws k).2⟩, hcw⟩
  obtain ⟨ρ', hρ', hfl⟩ := limitRowConvergentPointFloor (E := E) Y (h.limitRow Y hent) htol φ R
    C hlim (1 / 2) (by norm_num) (κ ∘ σ) hκσ xs _ hreg
    (show (-1 / 2 : ℝ) = -(1 / 2) by norm_num) hxs'
  obtain ⟨N, hN⟩ := eventually_atTop.1 hfl
  have hσN : StrictMono fun k : ℕ => k + N := fun a b hab => Nat.add_lt_add_right hab N
  have hclose := limitRowFloorPointsClose' (E := E) Y (h.limitRow Y hent) htol φ R C hlim
    (1 / 2) (by norm_num) ρ' hρ' (κ ∘ σ) hκσ (fun k => k + N) hσN (fun _ => -1 / 2)
    (fun n => F.map ((κ ∘ σ) n) (q₁, -1 / 2)) (fun k => xs (k + N))
    (c.toSpaceTime (q₁, ⟨-1 / 2, hc⟩)) (Eventually.of_forall fun _ => by norm_num)
    (fun k => hN _ (Nat.le_add_left N k)) (hreach q₁) (hxs'.comp' hσN)
  have hnear : ∀ᶠ n in atTop, riemannianEDistOf
      ((h.limitRow Y hent (φ (κ (σ n)))).S.base.metric
        ((h.limitRow Y hent (φ (κ (σ n)))).T + -1 / 2))
      (F.map (κ (σ n)) (q₁, -1 / 2)) (xs n) < ENNReal.ofReal (2 * ρ) := by
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hclose (2 * ρ) (by positivity))
    refine eventually_atTop.2 ⟨K + N, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + N := ⟨n - N, by omega⟩
    have e : (h.limitRow Y hent (φ (κ (σ (k + N))))).T + -1 / 2 =
        (h.limitRow Y hent (φ (κ (σ (k + N))))).T - 1 / 2 := by ring
    rw [e]
    exact hK k (by omega)
  -- the assembly
  set z₁ := c' q₁ with hz₁def
  have hz₁ : dist z₁ z₀ < r / 4 := hq₁b
  have hB1 : closedBall z₁ (r / 4) ⊆ closedBall z₀ (r / 2) := by
    intro u hu
    rw [mem_closedBall] at hu ⊢
    linarith [dist_triangle u z₁ z₀]
  have hB3 : closedBall z₁ (r / 4) ⊆ ball z₀ (3 * r / 4) := by
    intro u hu
    rw [mem_closedBall] at hu
    rw [mem_ball]
    linarith [dist_triangle u z₁ z₀]
  filter_upwards [hnear, hκσt.eventually (eventually_ge_atTop k1), hκσt.eventually hexL,
    hκσt.eventually hexF, hκσt.eventually hCall] with n hn hk hL hF hC
  set i := κ (σ n) with hidef
  intro x' a hx' v
  have hsm : ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞ (Lc.chart i ∘ c'.symm) (ball z₀ (3 * r / 4)) :=
    (Lc.chart_smooth i).comp (contMDiffOn_chart_symm.mono
      (ball_subset_closedBall.trans hK3t)) fun u hu => hL ⟨u, ball_subset_closedBall hu, rfl⟩
  have hcen : (Lc.chart i ∘ c'.symm) z₁ = F.map i (q₁, -1 / 2) := by
    rw [Function.comp_apply, hz₁def, c'.left_inv hq₁s, hchart]
  have hx'' : riemannianEDistOf ((h.limitRow Y hent (φ i)).S.base.metric
      ((h.limitRow Y hent (φ i)).T + -1 / 2)) (xs n) x' < ENNReal.ofReal (2 * ρ) := by
    rw [ht]
    exact hx'
  have hdist : riemannianEDistOf ((h.limitRow Y hent (φ i)).S.base.metric
      ((h.limitRow Y hent (φ i)).T + -1 / 2)) ((Lc.chart i ∘ c'.symm) z₁) x' <
      ENNReal.ofReal (Real.sqrt (lam / 2) * (r / 4)) := by
    rw [hcen]
    refine (riemannianEDistOf_triangle _ _ (xs n) _).trans_lt ?_
    have h4 : Real.sqrt (lam / 2) * (r / 4) = 2 * ρ + 2 * ρ := by
      rw [hρdef]
      ring
    rw [h4, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.add_lt_add hn hx''
  obtain ⟨y₀, hy₀, rfl⟩ := RicciFlow.Geometry.chartBallCapture'.{u} E c.dim
    (h.limitRow Y hent (φ i)).M
    ((h.limitRow Y hent (φ i)).S.base.metric ((h.limitRow Y hent (φ i)).T + -1 / 2))
    (Lc.chart i ∘ c'.symm) (ball z₀ (3 * r / 4)) z₁ (r / 4) (lam / 2) hd isOpen_ball hsm
    (half_pos hlam) hB3 (fun u hu v => hlow i hk u (hB1 hu) v) x' hdist
  have hlowz : ∀ v' : EuclideanSpace ℝ (Fin c.dim), lam / 2 * ‖v'‖ ^ 2 ≤
      pullbackMetricCoefficients ((h.limitRow Y hent (φ i)).S.base.metric (z (φ i)).time)
        (Lc.chart i ∘ c'.symm) y₀ v' v' := by
    intro v'
    have := hlow i hk y₀ (hB1 hy₀) v'
    rwa [ht] at this
  have hΦ : MDifferentiableAt (𝓡 c.dim) 𝓘(ℝ, E) (Lc.chart i ∘ c'.symm) y₀ :=
    (hsm.contMDiffAt (isOpen_ball.mem_nhds (hB3 hy₀))).mdifferentiableAt (by simp)
  have hf := ((centredSplitCoord_slice_contMDiff h (φ i) a)
    ((Lc.chart i ∘ c'.symm) y₀)).mdifferentiableAt one_ne_zero
  have hgrad := abs_mvfderiv_le_of_pullbackLower
    ((h.limitRow Y hent (φ i)).S.base.metric (z (φ i)).time) hd hΦ hf (half_pos hlam) hlowz
    (hjet i hC hF a y₀ (hB1 hy₀)) v
  refine hgrad.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (Real.sqrt_nonneg _))

/-- **`CentredLimitSplitGradPointwiseStatement` over the chart jet bound** (child (a2) of the chart
family; child (a1) is proved, `centredLimitSpaceTimeChartFamily_of_jetBound`). -/
theorem centredLimitSplitGradPointwise_of_jetBound
    (hjet : CentredChartFamilyJetBoundStatement.{u} E) :
    CentredLimitSplitGradPointwiseStatement.{u} E :=
  centredLimitSplitGradPointwise_of_chartFamily (centredLimitSpaceTimeChartFamily_of_jetBound hjet)

/-- **`CentredLimitSplitGradBoundStatement` (child (i-a)) over the space-time chart family.** -/
theorem centredLimitSplitGradBound_of_chartFamily
    (hfam : CentredLimitSpaceTimeChartFamilyStatement.{u} E) :
    CentredLimitSplitGradBoundStatement.{u} E :=
  centredLimitSplitGradBound_of_children (centredLimitSplitGradPointwise_of_chartFamily hfam)

/-- **`CentredLimitSplitGradBoundStatement` (child (i-a)) over the chart jet bound.** -/
theorem centredLimitSplitGradBound_of_jetBound
    (hjet : CentredChartFamilyJetBoundStatement.{u} E) :
    CentredLimitSplitGradBoundStatement.{u} E :=
  centredLimitSplitGradBound_of_children (centredLimitSplitGradPointwise_of_jetBound hjet)

end RicciFlow.Bamler.Structure
