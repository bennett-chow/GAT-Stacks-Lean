/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSplitPointwiseGenSplit
import RicciFlow.Bamler.Structure.CentredLimitSplitGradPointwiseProof
import RicciFlow.Bamler.Structure.CentredWindowRowPoleKernelBoundGenProof

/-! # Child (a1-P-G), GradBoundGen, proved over the Gen chart family

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7125–7140 (`Lem_splitting_map_HE_control_beyond`, `Lem_conv_P_star`); Bamler II,
arXiv:2008.09298v2, Theorem 9.31. Target: `CentredLimitSplitGradBoundStatementGen E n`
(`CentredLimitSplitPointwiseGenSplit.lean:185`).

## Classification of the `n = 4` proof

At `n = 4` the target is `centredLimitSplitGradBound_of_chartFamily`
(`CentredLimitSplitGradPointwiseProof.lean:374`) =
`centredLimitSplitGradBound_of_children` (`CentredLimitSplitGradBoundProof.lean:236`) over
`centredLimitSplitGradPointwise_of_chartFamily` (`CentredLimitSplitGradPointwiseProof.lean:129`).

* Reused unchanged (generic): `abs_mvfderiv_le_of_pullbackLower`,
  `abs_sub_le_mul_of_gradBound_edistBall`, `SpaceTimeCoordFamily`, `SliceConvergence`,
  `limitRowConvergentPointFloor`, `limitRowFloorPointsClose'`, `chartBallCapture'`,
  `norm_iteratedFDeriv_timeSlice_le`, `contDiffAt_chart_prod_of_contMDiffAt`.
* Ported here (dictionary `h.limitRow ↦ h.pastLimitRow`, `limitRow_tolerance_tendsto ↦
  pastLimitRow_tolerance_tendsto`, `start_add ↦ pastStartAdd`, `Fin 2 ↦ Fin (n - 2)`,
  `c.dim = 4 ↦ c.dim = n`, `(zᵢ).time ↦ sᵢ`, row time `sᵢ + 1/2 - 1/2 = sᵢ`,
  `centredPoleCoords ↦ centredPoleCoordsGen`, `centredSplitCoord ↦ centredSplitCoordGen`; the
  maximum over `Fin 2` of the jet constants becomes the sum over `Fin (n - 2)`):
  `centredSplitCoordGen_slice_contMDiff`, the pointwise bound
  `centredLimitSplitGradPointwiseGen` and the assembly `centredLimitSplitGradBoundGen`.
* Input: the proved Gen chart family `centredLimitSpaceTimeChartFamilyGen` (J205).

No open child. Corollaries: (a1-P) and FiberSurvivalGen over ReachBoundGen (and (a3)).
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
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The normalized coordinates at row time `sᵢ` are smooth, in dimension `n`** (port of
`centredSplitCoord_slice_contMDiff`): `CentredSplitRowsGen.smooth` at the interior time `sᵢ` of
`[sᵢ - δᵢ⁻¹, sᵢ + 1]`; the normalization is affine. -/
theorem centredSplitCoordGen_slice_contMDiff {n : ℕ} {Φ : FiberFloorPack.{u} E (n - 2)}
    {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {s : ℕ → ℝ} {p : ∀ i, (X i).data.M}
    {B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ} {δ D : ℕ → ℝ}
    (h : CentredSplitRowsGen n Φ A X y s p B δ D) (i : ℕ) (a : Fin (n - 2)) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 (centredSplitCoordGen (B i) (y i) (s i) (p i) a) := by
  have hmem : s i ∈ Icc (splittingStart (s i) (δ i) 1) (s i + 1) :=
    ⟨by linarith [h.pastStartAdd i], by linarith⟩
  have hs : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y i j (s i)) := fun j =>
    (h.smooth i j).comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun x => ⟨hmem, mem_univ x⟩)
  have hsum : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x => ∑ j, B i a j *
      (y i j (s i) x - y i j (s i) (p i))) :=
    contMDiff_finsetSum fun j _ => contMDiff_const.mul ((hs j).sub contMDiff_const)
  exact hsum.of_le (by simp)

/-- **The pointwise gradient bound on row balls, in dimension `n`** (port of
`CentredLimitSplitGradPointwiseStatement`, `CentredLimitSplitGradBoundProof.lean:196`; proved
below). With the binders of GradBoundGen, there are a neighbourhood `U` of the regular chart point
`x = c(q', -1/2)`, `Λ ≥ 0` and `ρ > 0` such that, for every row sequence `xs` converging within
`C` along `κ ∘ σ` to a point of `U`, eventually every row point `x'` with
`d_{sᵢ}(xs j, x') < 2ρ` has `|d(Bᵢ(yᵢ - yᵢ(pᵢ, sᵢ))_a)_{x'}(v)| ≤ Λ |v|_{g(sᵢ)}`. -/
def CentredLimitSplitGradPointwiseStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times), c₀.dim = n → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun j => p (φ (κ j)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ σ : ℕ → ℕ, StrictMono σ →
    ∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
      (-1 / 2 : ℝ) ∈ interior c.times → c.dim = n → ∀ q' : c.Carrier,
    ∃ U ∈ 𝓝 (c.toSpaceTime (q', ⟨-1 / 2, hc⟩)), ∃ (Λ : ℝ≥0) (ρ : ℝ), 0 < ρ ∧
      ∀ x₁ ∈ U, ∀ xs : ∀ j, (X (φ (κ (σ j)))).data.M,
        CentredLimitPointsConverge C (κ ∘ σ) (fun _ => -1 / 2) xs x₁ →
        ∀ᶠ j in atTop, ∀ (x' : (X (φ (κ (σ j)))).data.M) (a : Fin (n - 2)),
          riemannianEDistOf ((X (φ (κ (σ j)))).data.S.base.metric (s (φ (κ (σ j)))))
            (xs j) x' < ENNReal.ofReal (2 * ρ) →
          ∀ v : TangentSpace 𝓘(ℝ, E) x',
            |mvfderiv 𝓘(ℝ, E) (centredSplitCoordGen (B (φ (κ (σ j)))) (y (φ (κ (σ j))))
                (s (φ (κ (σ j)))) (p (φ (κ (σ j)))) a) x' v| ≤
              Λ * Real.sqrt (((X (φ (κ (σ j)))).data.S.base.metric
                (s (φ (κ (σ j))))).inner x' v v)

/-- **The pointwise gradient bound in dimension `n`, proved** (line-for-line port of
`centredLimitSplitGradPointwise_of_chartFamily`, `CentredLimitSplitGradPointwiseProof.lean:129`,
over the proved Gen chart family `centredLimitSpaceTimeChartFamilyGen`). In the chart
`c' = chartAt q'` on `K₀ = B̄(c' q', r/2)`: the slice metrics at `-1/2` (row time `sᵢ`) are
eventually `≥ λ/2`, the first jets of the pulled-back coordinates are eventually `≤ C_b`
(`C_b` the sum of the `n - 2` jet constants), so `|df| ≤ C_b (λ/2)^{-1/2}` at chart image points;
row points converging into `U = c(c'⁻¹ B(c' q', r/4) × times)` have their `2ρ`-balls captured by
the chart (`chartBallCapture'`). -/
theorem centredLimitSplitGradPointwiseGen {n : ℕ} :
    CentredLimitSplitGradPointwiseStatementGen.{u} E n := by
  intro _ hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
    σ hσ c hc hint hcd q'
  obtain ⟨ε, hε, -, F, hreach⟩ := centredLimitSpaceTimeChartFamilyGen.{u} (E := E) (n := n)
    hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv σ hσ c hc hint hcd
  have htol := h.pastLimitRow_tolerance_tendsto Y hent
  have hκσ : StrictMono (κ ∘ σ) := hκ.comp hσ
  have hκσt : Tendsto (fun j => κ (σ j)) atTop atTop := hκσ.tendsto_atTop
  have hd : c.dim = Module.finrank ℝ E := hcd.trans hdim.symm
  have hs : (-1 / 2 : ℝ) ∈ Ioo (-1 / 2 - ε) (-1 / 2 + ε) := ⟨by linarith, by linarith⟩
  have hchart : ∀ i q, (F.slice (-1 / 2) hs).chart i q = F.map i (q, -1 / 2) :=
    F.slice_chart _ hs
  have ht : ∀ i, (h.pastLimitRow Y hent (φ i)).T + -1 / 2 = s (φ i) := fun i => by
    change s (φ i) + 1 / 2 + -1 / 2 = s (φ i)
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
        ((h.pastLimitRow Y hent (φ j)).S.base.metric
          ((h.pastLimitRow Y hent (φ j)).T + -1 / 2))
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
          ((h.pastLimitRow Y hent (φ j)).S.base.metric
            ((h.pastLimitRow Y hent (φ j)).T + -1 / 2))
          (Lc.chart j ∘ c'.symm) u v₁ v₁ -
          pullbackMetricCoefficients (c.metric (-1 / 2)) c'.symm u v₁ v₁| ≤ lam / 2 := h1
    have h2 := hlamK u hu v₁
    rw [hv₁, one_pow, mul_one] at h2
    have h3 := (abs_le.mp h1').1
    have hB : lam / 2 ≤ pullbackMetricCoefficients
        ((h.pastLimitRow Y hent (φ j)).S.base.metric
          ((h.pastLimitRow Y hent (φ j)).T + -1 / 2))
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
  choose Cb hCb using fun a => F.coord_bounded a c' hc' _ hKs hKsub 1
  set Cbm := ∑ a : Fin (n - 2), |Cb a| with hCbm
  have hCbm' : ∀ a, Cb a ≤ Cbm := fun a =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun b => |Cb b|)
      (fun b _ => abs_nonneg _) (Finset.mem_univ a))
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
  have hjet : ∀ i, (∀ a : Fin (n - 2), ∀ x ∈ closedBall z₀ (r / 2) ×ˢ ({-1 / 2} : Set ℝ),
        ‖iteratedFDeriv ℝ 1 (fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
          centredPoleCoordsGen B y s p (φ i) a
            ((h.pastLimitRow Y hent (φ i)).T + x.2) (F.map i (c'.symm x.1, x.2))) x‖ ≤
          Cbm) →
      ((fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ => (c'.symm x.1, x.2)) ''
        (closedBall z₀ (r / 2) ×ˢ ({-1 / 2} : Set ℝ)) ⊆ F.domain i) →
      ∀ a : Fin (n - 2), ∀ u ∈ closedBall z₀ (r / 2),
        ‖fderiv ℝ (centredSplitCoordGen (B (φ i)) (y (φ i)) (s (φ i)) (p (φ i)) a ∘
          (Lc.chart i ∘ c'.symm)) u‖ ≤ Cbm := by
    intro i hJ hD a u hu
    set G : EuclideanSpace ℝ (Fin c.dim) × ℝ → ℝ := fun x =>
      centredPoleCoordsGen B y s p (φ i) a
        ((h.pastLimitRow Y hent (φ i)).T + x.2) (F.map i (c'.symm x.1, x.2)) with hGdef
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
        centredSplitCoordGen (B (φ i)) (y (φ i)) (s (φ i)) (p (φ i)) a ∘
          (Lc.chart i ∘ c'.symm) := by
      funext u'
      change centredPoleCoordsGen B y s p (φ i) a
        ((h.pastLimitRow Y hent (φ i)).T + -1 / 2) (F.map i (c'.symm u', -1 / 2)) =
        centredSplitCoordGen (B (φ i)) (y (φ i)) (s (φ i)) (p (φ i)) a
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
  obtain ⟨ρ', hρ', hfl⟩ := limitRowConvergentPointFloor (E := E) Y (h.pastLimitRow Y hent)
    htol φ R C hlim (1 / 2) (by norm_num) (κ ∘ σ) hκσ xs _ hreg
    (show (-1 / 2 : ℝ) = -(1 / 2) by norm_num) hxs'
  obtain ⟨N, hN⟩ := eventually_atTop.1 hfl
  have hσN : StrictMono fun k : ℕ => k + N := fun a b hab => Nat.add_lt_add_right hab N
  have hclose := limitRowFloorPointsClose' (E := E) Y (h.pastLimitRow Y hent) htol φ R C hlim
    (1 / 2) (by norm_num) ρ' hρ' (κ ∘ σ) hκσ (fun k => k + N) hσN (fun _ => -1 / 2)
    (fun j => F.map ((κ ∘ σ) j) (q₁, -1 / 2)) (fun k => xs (k + N))
    (c.toSpaceTime (q₁, ⟨-1 / 2, hc⟩)) (Eventually.of_forall fun _ => by norm_num)
    (fun k => hN _ (Nat.le_add_left N k)) (hreach q₁) (hxs'.comp' hσN)
  have hnear : ∀ᶠ j in atTop, riemannianEDistOf
      ((h.pastLimitRow Y hent (φ (κ (σ j)))).S.base.metric
        ((h.pastLimitRow Y hent (φ (κ (σ j)))).T + -1 / 2))
      (F.map (κ (σ j)) (q₁, -1 / 2)) (xs j) < ENNReal.ofReal (2 * ρ) := by
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hclose (2 * ρ) (by positivity))
    refine eventually_atTop.2 ⟨K + N, fun j hj => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, j = k + N := ⟨j - N, by omega⟩
    have e : (h.pastLimitRow Y hent (φ (κ (σ (k + N))))).T + -1 / 2 =
        (h.pastLimitRow Y hent (φ (κ (σ (k + N))))).T - 1 / 2 := by ring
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
    hκσt.eventually hexF, hκσt.eventually hCall] with j hj hk hL hF hC
  set i := κ (σ j) with hidef
  intro x' a hx' v
  have hsm : ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞ (Lc.chart i ∘ c'.symm) (ball z₀ (3 * r / 4)) :=
    (Lc.chart_smooth i).comp (contMDiffOn_chart_symm.mono
      (ball_subset_closedBall.trans hK3t)) fun u hu => hL ⟨u, ball_subset_closedBall hu, rfl⟩
  have hcen : (Lc.chart i ∘ c'.symm) z₁ = F.map i (q₁, -1 / 2) := by
    rw [Function.comp_apply, hz₁def, c'.left_inv hq₁s, hchart]
  have hx'' : riemannianEDistOf ((h.pastLimitRow Y hent (φ i)).S.base.metric
      ((h.pastLimitRow Y hent (φ i)).T + -1 / 2)) (xs j) x' < ENNReal.ofReal (2 * ρ) := by
    rw [ht]
    exact hx'
  have hdist : riemannianEDistOf ((h.pastLimitRow Y hent (φ i)).S.base.metric
      ((h.pastLimitRow Y hent (φ i)).T + -1 / 2)) ((Lc.chart i ∘ c'.symm) z₁) x' <
      ENNReal.ofReal (Real.sqrt (lam / 2) * (r / 4)) := by
    rw [hcen]
    refine (riemannianEDistOf_triangle _ _ (xs j) _).trans_lt ?_
    have h4 : Real.sqrt (lam / 2) * (r / 4) = 2 * ρ + 2 * ρ := by
      rw [hρdef]
      ring
    rw [h4, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.add_lt_add hj hx''
  obtain ⟨y₀, hy₀, rfl⟩ := RicciFlow.Geometry.chartBallCapture'.{u} E c.dim
    (h.pastLimitRow Y hent (φ i)).M
    ((h.pastLimitRow Y hent (φ i)).S.base.metric ((h.pastLimitRow Y hent (φ i)).T + -1 / 2))
    (Lc.chart i ∘ c'.symm) (ball z₀ (3 * r / 4)) z₁ (r / 4) (lam / 2) hd isOpen_ball hsm
    (half_pos hlam) hB3 (fun u hu v => hlow i hk u (hB1 hu) v) x' hdist
  have hlowz : ∀ v' : EuclideanSpace ℝ (Fin c.dim), lam / 2 * ‖v'‖ ^ 2 ≤
      pullbackMetricCoefficients ((h.pastLimitRow Y hent (φ i)).S.base.metric (s (φ i)))
        (Lc.chart i ∘ c'.symm) y₀ v' v' := by
    intro v'
    have := hlow i hk y₀ (hB1 hy₀) v'
    rwa [ht] at this
  have hΦ : MDifferentiableAt (𝓡 c.dim) 𝓘(ℝ, E) (Lc.chart i ∘ c'.symm) y₀ :=
    (hsm.contMDiffAt (isOpen_ball.mem_nhds (hB3 hy₀))).mdifferentiableAt (by simp)
  have hf := ((centredSplitCoordGen_slice_contMDiff h (φ i) a)
    ((Lc.chart i ∘ c'.symm) y₀)).mdifferentiableAt one_ne_zero
  have hgrad := abs_mvfderiv_le_of_pullbackLower
    ((h.pastLimitRow Y hent (φ i)).S.base.metric (s (φ i))) hd hΦ hf (half_pos hlam) hlowz
    (hjet i hC hF a y₀ (hB1 hy₀)) v
  refine hgrad.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (Real.sqrt_nonneg _))

/-- **(a1-P-G) GradBoundGen, proved** (port of `centredLimitSplitGradBound_of_children`,
`CentredLimitSplitGradBoundProof.lean:236`): a point `y'` with `d_{sᵢ}(xs j, y') ≤ ρ < 2ρ` lies
in the `2ρ`-ball, where the differential is bounded by `Λ`; the coordinates are smooth
(`centredSplitCoordGen_slice_contMDiff`), so `abs_sub_le_mul_of_gradBound_edistBall` gives the
Lipschitz bound. -/
theorem centredLimitSplitGradBoundGen {n : ℕ} :
    CentredLimitSplitGradBoundStatementGen.{u} E n := by
  intro _ hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
    σ hσ c hc hint hcd q'
  obtain ⟨U, hU, Λ, ρ, hρ, hgrad⟩ := centredLimitSplitGradPointwiseGen.{u} (E := E) (n := n)
    hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv σ hσ c hc hint
    hcd q'
  refine ⟨U, hU, (Λ : ℝ), ρ, hρ, fun x₁ hx₁ xs hxs => ?_⟩
  filter_upwards [hgrad x₁ hx₁ xs hxs] with j hj y' a hy'
  have hlt : riemannianEDistOf ((X (φ (κ (σ j)))).data.S.base.metric (s (φ (κ (σ j)))))
      (xs j) y' < ENNReal.ofReal (2 * ρ) :=
    hy'.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
  exact abs_sub_le_mul_of_gradBound_edistBall _
    (centredSplitCoordGen_slice_contMDiff h (φ (κ (σ j))) a) Λ (fun x hx v => hj x a hx v) hlt

/-! ## Corollaries -/

/-- **(a1-P) in dimension `n` over ReachBoundGen alone** (GradBoundGen and RowDistanceGen are
proved). -/
theorem centredLimitSplitPointwiseGen_of_reachBound {n : ℕ}
    (hbd : CentredLimitSplitReachBoundStatementGen.{u} E n) :
    CentredLimitSplitPointwiseStatementGen.{u} E n :=
  centredLimitSplitPointwiseGen_of_reachBound_gradBound hbd centredLimitSplitGradBoundGen

/-- **The fiber survival (a) in dimension `n` over ReachBoundGen and (a3) FiberTubeGen.** -/
theorem centredLimitFiberSurvivalGen_of_reachBound_tube {n : ℕ}
    (hbd : CentredLimitSplitReachBoundStatementGen.{u} E n)
    (htube : CentredLimitFiberTubeSurvivalStatementGen.{u} E n) :
    CentredLimitFiberSurvivalStatementGen.{u} E n :=
  centredLimitFiberSurvivalGen_of_reachBound_gradBound_tube hbd centredLimitSplitGradBoundGen
    htube

end RicciFlow.Bamler.Structure
