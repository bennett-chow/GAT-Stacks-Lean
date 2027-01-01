/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowAlongWholeTestsChildren
import RicciFlow.Bamler.Structure.LimitRowAlongWholeTestsCover
import RicciFlow.Bamler.Structure.LimitRowAlongWholeTestsStaticTransition
import RicciFlow.Bamler.Structure.LimitRowAlongWholeTestsSliceProof
import RicciFlow.Bamler.Structure.LimitRowGlueTransitionPiece
import RicciFlow.Bamler.Structure.LimitRowGlueMapsDensity
import RicciFlow.Bamler.MetricFlow.RegularPartSecondCountable

/-! # Countable determination of the joint metric field

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
lines 5430–5455) and Definition 9.30.

`limitRowAlongWholeTestsJointMetric` proves the frozen
`LimitRowAlongWholeTestsJointMetricStatement E` (`LimitRowAlongWholeTestsChildren.lean`).

*Tests.* As for the time-vector field (`LimitRowAlongWholeTestsTimeVectorProof.lean`),
countably many charts `e_i` cover the chart images of all charts (`lrwtc_countable_cover`); the
test `(i, m, p, n)` asks that the iterated derivatives of order `≤ p` of the difference of the
coordinate metric `lrstRowMetricCoord` in `e_i` and the chart metric `lrstChartMetricCoord` be
`≤ 1/(n+1)` on the `m`-th compact of an exhaustion of the chart region of `e_i` (`lrwtcTest`).

(i) Along `κ`, the joint metric field gives `C^∞` convergence on these compacta.

(ii) Along the whole sequence, near a point of the region of any chart `(c, c')`, `c` is
related to some `e_i` by a static transition `χ` (`regularChart_static_transition`), so with
`θ = e_i ∘ χ ∘ c'⁻¹` and `Θ(σ, z, v, w) = (σ, θ z, Dθ v, Dθ w)` the coordinate metric in
`(c, c')` is that in `e_i` composed with `Θ` for the stage maps wherever their reads are smooth
(`rowSliceMetricCoord_eq_comp_chart`), and the chart metric in `(c, c')` is that in `e_i`
composed with `Θ` because `χ` is isometric at every nearby time
(`sliceMetricCoord_eq_of_isometric`). The stage coefficients are eventually smooth near the
point (`lrwtSlice_contDiffAt_rowMetricCoord`), so `lrwtc_transfer` transfers the convergence
through `Θ`, and `MapCInfConvergenceOnCompacts.of_locally_eventually_eqOn_compact` globalizes.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The local transfer.** Near a point `q₀` of the region of `(c, c')`, whose chart point lies
in the chart image of `e`, convergence of the coordinate metrics on the region of `e` gives
convergence of the coordinate metrics in `(c, c')`. -/
private theorem lrwtjm_local {Y a : ℝ} (Xs : ℕ → LimitRow.{u} E Y)
    (hXs : ∀ᶠ k in atTop, (Xs k).shiftStart < a)
    (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (hTI : R.flow.TransitionsTimeIndependent) {S : Set R.flow.SpaceTime} (hSo : IsOpen S)
    (hSt : ∀ x ∈ S, (x.time : ℝ) ∈ Ioo a 0) (ψ : ∀ k, R.flow.SpaceTime → (Xs k).M)
    (hsm : ∀ K : Set R.flow.SpaceTime, IsCompact K → K ⊆ S → ∀ᶠ k in atTop,
      ∀ (c : R.flow.RegularChart), ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
        ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) ∞
          (lrstRead (ψ k) (Xs k).p c c') (lrstChartRegion₀ c c' K))
    (c : R.flow.RegularChart)
    {c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
    {q₀ : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim)}
    (hq₀ : q₀ ∈ lrstChartRegion c c' S)
    (e : LrwtcCh R.flow) (he : e.2 ∈ atlas (EuclideanSpace ℝ (Fin e.1.dim)) e.1.Carrier)
    (hconv : MapCInfConvergenceOnCompacts (lrstChartRegion e.1 e.2 S)
      (fun k => lrstRowMetricCoord (Xs k).S.base.metric (Xs k).T (ψ k) e.1 e.2)
      (lrstChartMetricCoord e.1 e.2))
    (hx₀ : c.toSpaceTime (c'.symm q₀.2.1, ⟨q₀.1, interior_subset hq₀.1⟩) ∈ lrwtcImg S e) :
    ∃ (W : Set (ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim)))
      (g : ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim) → ℝ),
      IsOpen W ∧ q₀ ∈ W ∧ MapCInfConvergenceOnCompacts W g (lrstChartMetricCoord c c') ∧
      ∀ K, IsCompact K → K ⊆ lrstChartRegion c c' S ∩ W →
        ∀ᶠ k in atTop, EqOn (lrstRowMetricCoord (Xs k).S.base.metric (Xs k).T (ψ k) c c')
          (g k) K := by
  have htime : ∀ (c₁ : R.flow.RegularChart)
      (c₁' : OpenPartialHomeomorph c₁.Carrier (EuclideanSpace ℝ (Fin c₁.dim))) (q),
      q ∈ lrstChartRegion₀ c₁ c₁' S → q.1 ∈ Ioo a 0 :=
    fun c₁ c₁' q hq => hSt _ (hq.2.2 (interior_subset hq.1))
  obtain ⟨σ₀, z₀, v₀, w₀⟩ := q₀
  obtain ⟨hσint, hz₀, hxS⟩ := hq₀
  obtain ⟨-, ⟨y, ⟨σ₁, hσ₁⟩⟩, ⟨hysrc, hσ₁int⟩, hyx⟩ := hx₀
  have hσ : σ₁ = σ₀ := congrArg (fun x : R.flow.SpaceTime => (x.time : ℝ)) hyx
  subst σ₁
  obtain ⟨-, χ, U, O, hUo, hyU, hχy, hOo, hσO, hOc, hOe, hχd, hχ, hiso⟩ :=
    regularChart_static_transition hTI c e.1 hσint hσ₁int hyx.symm
  -- the smooth coordinate transition `θ` on the open set `Z2`
  set θ : EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin e.1.dim) :=
    fun z => e.2 (χ (c'.symm z)) with hθdef
  set Z1 : Set (EuclideanSpace ℝ (Fin c.dim)) := c'.target ∩ c'.symm ⁻¹' U with hZ1
  have hZ1o : IsOpen Z1 := c'.continuousOn_symm.isOpen_inter_preimage c'.open_target hUo
  have hχc : ContinuousOn (fun z => χ (c'.symm z)) Z1 :=
    hχd.contMDiffOn.continuousOn.comp (c'.continuousOn_symm.mono inter_subset_left)
      (fun z hz => hz.2)
  set Z2 : Set (EuclideanSpace ℝ (Fin c.dim)) :=
    Z1 ∩ (fun z => χ (c'.symm z)) ⁻¹' e.2.source with hZ2
  have hZ2o : IsOpen Z2 := hχc.isOpen_inter_preimage hZ1o e.2.open_source
  have hUS : IsOpen (U ∩ χ ⁻¹' e.2.source) :=
    hχd.contMDiffOn.continuousOn.isOpen_inter_preimage hUo e.2.open_source
  have hθs : ContDiffOn ℝ ∞ θ Z2 := by
    rintro z ⟨⟨hzt, hzU⟩, hzs⟩
    have h1 : ContMDiffAt (𝓡 c.dim) (𝓡 e.1.dim) ∞ θ z :=
      (contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) hzs).comp z
        ((hχd.contMDiffOn.contMDiffAt (hUo.mem_nhds hzU)).comp z
          (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc') hzt))
    exact (contMDiffAt_iff_contDiffAt.1 h1).contDiffWithinAt
  set W₀ : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)) :=
    lrstChartRegion₀ c c' S ∩ O ×ˢ Z2 with hW₀
  have hW₀o : IsOpen W₀ := (lrwtc_isOpen_region₀ c c' hSo).inter (hOo.prod hZ2o)
  -- a ball `B₀` around `(σ₀, θ z₀)` with compact closure in the region of `e`
  have hθq₀ : ((σ₀, θ z₀) : ℝ × EuclideanSpace ℝ (Fin e.1.dim)) ∈
      lrstChartRegion₀ e.1 e.2 S := by
    refine ⟨hσ₁int, ?_, fun h => ?_⟩
    · change e.2 (χ (c'.symm z₀)) ∈ e.2.target
      rw [hχy]
      exact e.2.map_source hysrc
    · change e.1.toSpaceTime (e.2.symm (e.2 (χ (c'.symm z₀))), ⟨σ₀, h⟩) ∈ S
      rw [hχy, e.2.left_inv hysrc, hyx]
      exact hxS _
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (lrwtc_isOpen_region₀ e.1 e.2 hSo) _ hθq₀
  set B₀ := Metric.ball ((σ₀, θ z₀) : ℝ × EuclideanSpace ℝ (Fin e.1.dim)) (r / 2) with hB₀
  have hBcR : Metric.closedBall ((σ₀, θ z₀) : ℝ × EuclideanSpace ℝ (Fin e.1.dim)) (r / 2) ⊆
      lrstChartRegion₀ e.1 e.2 S :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  have hBR : B₀ ⊆ lrstChartRegion₀ e.1 e.2 S := Metric.ball_subset_closedBall.trans hBcR
  -- eventual smoothness of the stage reads on `B₀`
  let x₀ := c.toSpaceTime (c'.symm z₀, ⟨σ₀, interior_subset hσint⟩)
  let Ksp := lrstRead (fun x : R.flow.SpaceTime => x) x₀ e.1 e.2 ''
    Metric.closedBall ((σ₀, θ z₀) : ℝ × EuclideanSpace ℝ (Fin e.1.dim)) (r / 2)
  have hKc : IsCompact Ksp :=
    (isCompact_closedBall _ _).image_of_continuousOn ((continuousOn_lrstRead_id e.1 e.2 x₀).mono
      fun q hq => ⟨interior_subset (hBcR hq).1, (hBcR hq).2.1⟩)
  have hKS : Ksp ⊆ S := by
    rintro _ ⟨q, hq, rfl⟩
    exact ((mem_lrstChartRegion₀_iff e.1 e.2 x₀ S q).1 (hBcR hq)).2.2
  have hBK : B₀ ⊆ lrstChartRegion₀ e.1 e.2 Ksp := fun q hq =>
    (mem_lrstChartRegion₀_iff e.1 e.2 x₀ Ksp q).2 ⟨(hBR hq).1, (hBR hq).2.1,
      ⟨q, Metric.ball_subset_closedBall hq, rfl⟩⟩
  have hsmB : ∀ᶠ k in atTop, ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin e.1.dim)) 𝓘(ℝ, E) ∞
      (lrstRead (ψ k) (Xs k).p e.1 e.2) B₀ ∧ (Xs k).shiftStart < a := by
    filter_upwards [hsm Ksp hKc hKS, hXs] with k hk hka
    exact ⟨(hk e.1 e.2 he).mono hBK, hka⟩
  -- the open set `B` over `B₀`, and smoothness of the coefficients there
  set B : Set (ℝ × EuclideanSpace ℝ (Fin e.1.dim) × EuclideanSpace ℝ (Fin e.1.dim) ×
      EuclideanSpace ℝ (Fin e.1.dim)) := (fun y => (y.1, y.2.1)) ⁻¹' B₀ with hBdef
  have hBo : IsOpen B :=
    Metric.isOpen_ball.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hBRe : B ⊆ lrstChartRegion e.1 e.2 S := fun y hy => hBR hy
  have hAc : ∀ᶠ k in atTop, ContDiffOn ℝ ∞
      (lrstRowMetricCoord (Xs k).S.base.metric (Xs k).T (ψ k) e.1 e.2) B := by
    filter_upwards [hsmB] with k hk
    intro y hy
    have hF : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin e.1.dim)) 𝓘(ℝ, E) ∞
        (lrstRead (ψ k) (Xs k).p e.1 e.2) (y.1, y.2.1) :=
      hk.1.contMDiffAt (Metric.isOpen_ball.mem_nhds hy)
    exact (lrwtSlice_contDiffAt_rowMetricCoord (Xs k) hk.2 (ψ k) e.1 e.2 y (hBR hy).1
      (htime e.1 e.2 (y.1, y.2.1) (hBR hy)) hF).contDiffWithinAt
  have hAinf : ContDiffOn ℝ ∞ (lrstChartMetricCoord e.1 e.2) B := fun y hy =>
    (lrgt_contDiffAt_chartMetricCoord e.1 he (hBR hy).1 (hBR hy).2.1).contDiffWithinAt
  -- the map `Θ`
  set W₃ : Set (ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim)) := (fun x => (x.1, x.2.1)) ⁻¹' W₀ with hW₃
  have hW₃o : IsOpen W₃ :=
    hW₀o.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  set Θ : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim) → ℝ × EuclideanSpace ℝ (Fin e.1.dim) ×
        EuclideanSpace ℝ (Fin e.1.dim) × EuclideanSpace ℝ (Fin e.1.dim) :=
    fun x => (x.1, θ x.2.1, fderiv ℝ θ x.2.1 x.2.2.1, fderiv ℝ θ x.2.1 x.2.2.2) with hΘdef
  have hΘs : ContDiffOn ℝ ∞ Θ W₃ := by
    have hπ : ContDiffOn ℝ ∞ (fun x : ℝ × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) => x.2.1) W₃ :=
      (contDiff_fst.comp contDiff_snd).contDiffOn
    have hπmap : MapsTo (fun x : ℝ × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) => x.2.1) W₃ Z2 :=
      fun x hx => hx.2.2
    have hdθ : ContDiffOn ℝ ∞ (fderiv ℝ θ) Z2 := hθs.fderiv_of_isOpen hZ2o (by simp)
    exact contDiffOn_fst.prodMk ((hθs.comp hπ hπmap).prodMk
      (((hdθ.comp hπ hπmap).clm_apply
        (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn).prodMk
      ((hdθ.comp hπ hπmap).clm_apply
        (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn)))
  -- the stage coefficients in `(c, c')` are those in `e` composed with `Θ`
  have hcoef : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin e.1.dim)) 𝓘(ℝ, E) ∞
      (lrstRead (ψ k) (Xs k).p e.1 e.2) B₀ → ∀ x ∈ W₃, Θ x ∈ B →
      lrstRowMetricCoord (Xs k).S.base.metric (Xs k).T (ψ k) c c' x =
        lrstRowMetricCoord (Xs k).S.base.metric (Xs k).T (ψ k) e.1 e.2 (Θ x) := by
    rintro k hk ⟨σ, z, v, w⟩ hx hΘ
    have hW : (σ, z) ∈ W₀ := hx
    obtain ⟨-, hσO', hz2⟩ := hW
    have h1 : σ ∈ c.times := hOc hσO'
    have h2 : σ ∈ e.1.times := hOe hσO'
    have hB : ((σ, θ z) : ℝ × EuclideanSpace ℝ (Fin e.1.dim)) ∈ B₀ := hΘ
    have hfun : (lrstRead (ψ k) (Xs k).p e.1 e.2 ∘ fun z' => (σ, z')) =
        (fun y => ψ k (e.1.toSpaceTime (y, ⟨σ, h2⟩))) ∘ e.2.symm := by
      funext z'
      simp only [Function.comp_apply, lrstRead, h2, ↓reduceDIte]
      rfl
    have hψ' : MDifferentiableAt (𝓡 e.1.dim) 𝓘(ℝ, E)
        ((fun y => ψ k (e.1.toSpaceTime (y, ⟨σ, h2⟩))) ∘ e.2.symm) (θ z) := by
      rw [← hfun]
      exact ((hk.contMDiffAt (Metric.isOpen_ball.mem_nhds hB)).comp (θ z)
        (f := fun z' => (σ, z'))
        (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt).mdifferentiableAt
        (by simp)
    have hθd : DifferentiableAt ℝ θ z :=
      (hθs.contDiffAt (hZ2o.mem_nhds hz2)).differentiableAt (by simp)
    have hid : ∀ᶠ z' in 𝓝 z, (fun y => ψ k (c.toSpaceTime (y, ⟨σ, h1⟩))) (c'.symm z') =
        (fun y => ψ k (e.1.toSpaceTime (y, ⟨σ, h2⟩))) (e.2.symm (θ z')) := by
      filter_upwards [hZ2o.mem_nhds hz2] with z' hz'
      change ψ k (c.toSpaceTime (c'.symm z', ⟨σ, h1⟩)) =
        ψ k (e.1.toSpaceTime (e.2.symm (e.2 (χ (c'.symm z'))), ⟨σ, h2⟩))
      rw [e.2.left_inv hz'.2, hχ _ hz'.1.2 σ hσO' h1 h2]
    have e1 : lrstRowMetricCoord (Xs k).S.base.metric (Xs k).T (ψ k) c c' (σ, z, v, w) =
        rowSliceMetricCoord ((Xs k).S.base.metric ((Xs k).T + σ))
          (fun y => ψ k (c.toSpaceTime (y, ⟨σ, h1⟩))) c' (z, v, w) := by
      simp only [lrstRowMetricCoord, h1, ↓reduceDIte]
      rfl
    have e2 : lrstRowMetricCoord (Xs k).S.base.metric (Xs k).T (ψ k) e.1 e.2
        (σ, θ z, fderiv ℝ θ z v, fderiv ℝ θ z w) =
        rowSliceMetricCoord ((Xs k).S.base.metric ((Xs k).T + σ))
          (fun y => ψ k (e.1.toSpaceTime (y, ⟨σ, h2⟩))) e.2
          (θ z, fderiv ℝ θ z v, fderiv ℝ θ z w) := by
      simp only [lrstRowMetricCoord, h2, ↓reduceDIte]
      rfl
    rw [e1, rowSliceMetricCoord_eq_comp_chart _ _ _ c' e.2 θ v w hid hψ' hθd]
    exact e2.symm
  -- the chart metrics in `(c, c')` are those in `e` composed with `Θ` (isometry of `χ`)
  have hlim : ∀ x ∈ W₃, lrstChartMetricCoord c c' x = lrstChartMetricCoord e.1 e.2 (Θ x) := by
    rintro ⟨σ, z, v, w⟩ hx
    have hW : (σ, z) ∈ W₀ := hx
    obtain ⟨-, hσO', ⟨hzt, hzU⟩, hzs⟩ := hW
    have ha : c'.symm z ∈ U ∩ χ ⁻¹' e.2.source := ⟨hzU, hzs⟩
    have heq : (fun x => e.2.symm (e.2 (χ x))) =ᶠ[𝓝 (c'.symm z)] χ := by
      filter_upwards [hUS.mem_nhds ha] with x hx
      exact e.2.left_inv hx.2
    have hiso' : ∀ v v' : TangentSpace (𝓡 c.dim) (c'.symm z),
        (c.metric σ).inner (c'.symm z) v v' = (e.1.metric σ).inner
          (e.2.symm (e.2 (χ (c'.symm z))))
          (mfderiv (𝓡 c.dim) (𝓡 e.1.dim) (fun x => e.2.symm (e.2 (χ x))) (c'.symm z) v)
          (mfderiv (𝓡 c.dim) (𝓡 e.1.dim) (fun x => e.2.symm (e.2 (χ x))) (c'.symm z) v') := by
      intro v v'
      rw [heq.mfderiv_eq, e.2.left_inv ha.2]
      exact (hiso _ ha.1 σ hσO' v v').symm
    have hθ'md : MDifferentiableAt (𝓡 c.dim) 𝓘(ℝ, EuclideanSpace ℝ (Fin e.1.dim))
        (fun x => e.2 (χ x)) (c'.symm z) :=
      ((contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) hzs).comp _
        (hχd.contMDiffOn.contMDiffAt (hUo.mem_nhds hzU))).mdifferentiableAt (by simp)
    exact sliceMetricCoord_eq_of_isometric (c.metric σ) (e.1.metric σ) hc' he
      (fun x => e.2 (χ x)) hzt hθ'md (e.2.map_source hzs) hiso' v w
  -- the transfer
  set D := W₃ ∩ Θ ⁻¹' B with hD
  have hDo : IsOpen D := hΘs.continuousOn.isOpen_inter_preimage hW₃o hBo
  have hT := lrwtc_transfer hDo hBo (hΘs.mono inter_subset_left)
    (fun x hx => hx.2) (fun K hK hKB => hconv K hK (hKB.trans hBRe)) hAc hAinf
  have hT' : MapCInfConvergenceOnCompacts D
      (fun k x => lrstRowMetricCoord (Xs k).S.base.metric (Xs k).T (ψ k) e.1 e.2 (Θ x))
      (lrstChartMetricCoord c c') :=
    hT.congr_eventually hDo (Eventually.of_forall fun _ => eqOn_refl _ _)
      fun x hx => hlim x hx.1
  have hq₀D : ((σ₀, z₀, v₀, w₀) : ℝ × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim)) ∈ D := by
    refine ⟨⟨⟨hσint, hz₀, hxS⟩, hσO, ⟨hz₀, hyU⟩, ?_⟩, Metric.mem_ball_self (half_pos hr)⟩
    change χ (c'.symm z₀) ∈ e.2.source
    rw [hχy]
    exact hysrc
  refine ⟨D, fun k x => lrstRowMetricCoord (Xs k).S.base.metric (Xs k).T (ψ k) e.1 e.2
    (Θ x), hDo, hq₀D, hT', ?_⟩
  intro K _ hK
  filter_upwards [hsmB] with k hk x hx
  exact hcoef k hk.1 x (hK hx).2.1 (hK hx).2.2

/-- The tests: `j = ⟨i, m, p, n⟩` is the test `(m, p, n)` on the region of the `i`-th chart of
the countable cover, for the coordinate metric with limit the chart metric. -/
private def lrwtjmTst {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ)
    (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (S : Set R.flow.SpaceTime)
    (g : ℕ → Option (LrwtcCh R.flow)) (j k : ℕ) (f : R.flow.SpaceTime → (Z (φ k)).M) : Prop :=
  (g j.unpair.1).elim True fun e =>
    lrwtcTest (lrstChartRegion e.1 e.2 S :
        Set (ℝ × EuclideanSpace ℝ (Fin e.1.dim) × EuclideanSpace ℝ (Fin e.1.dim) ×
          EuclideanSpace ℝ (Fin e.1.dim)))
      j.unpair.2.unpair.1 j.unpair.2.unpair.2.unpair.1 j.unpair.2.unpair.2.unpair.2
      (lrstRowMetricCoord (Z (φ k)).S.base.metric (Z (φ k)).T f e.1 e.2)
      (lrstChartMetricCoord e.1 e.2)

/-- **Countable determination of the joint metric field.** See the module docstring. -/
theorem limitRowAlongWholeTestsJointMetric :
    LimitRowAlongWholeTestsJointMetricStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
  have hR : R.times = Iic 0 := hZ.2.1
  set S := limitRowStar Z φ R C M a hI hIn hcompat with hSdef
  have hSo : IsOpen S := isOpen_limitRowStar hR hS hI hIn hcompat
  have hreg : S ⊆ R.flow.regularPart := limitRowStar_subset_regularPart hR hS hI hIn hcompat
  have hTI : R.flow.TransitionsTimeIndependent :=
    (hZ.2.2.2.1 (Iic 0) Subset.rfl).concentrated.transitionsTimeIndependent
  have : SecondCountableTopology R.flow.regularPart :=
    secondCountableTopology_regularPart_of_ordConnected (F := R.flow)
      (by rw [hR]; exact ordConnected_Iic)
      (by rw [hR]; exact ⟨-1, by norm_num, 0, by norm_num, by norm_num⟩)
  obtain ⟨g, hgat, hgcov⟩ := lrwtc_countable_cover hSo hreg
  refine ⟨lrwtjmTst Z φ R S g, ?_, ?_⟩
  · -- (i) along `κ`, the joint metric field passes every test
    intro κ _ ψ _ hjm j
    rcases hj : g j.unpair.1 with _ | e
    · exact Eventually.of_forall fun k => by
        unfold lrwtjmTst
        rw [hj]
        trivial
    · filter_upwards [eventually_lrwtcTest
        (Φ := fun k => lrstRowMetricCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (ψ k)
          e.1 e.2)
        (hjm e.1 e.2 (hgat _ _ hj)) j.unpair.2.unpair.1 j.unpair.2.unpair.2.unpair.1
        j.unpair.2.unpair.2.unpair.2] with k hk
      unfold lrwtjmTst
      rw [hj]
      exact hk
  · -- (ii) along the whole sequence, passing every test gives the joint metric field
    intro ψ hsm hpass c c' hc'
    have href : ∀ j e, g j = some e → MapCInfConvergenceOnCompacts (lrstChartRegion e.1 e.2 S)
        (fun k => lrstRowMetricCoord (Z (φ k)).S.base.metric (Z (φ k)).T (ψ k) e.1 e.2)
        (lrstChartMetricCoord e.1 e.2) := by
      intro j e hj
      refine mapCInf_of_lrwtcTest (lrwtc_isOpen_region e.1 e.2 hSo) fun m p n => ?_
      filter_upwards [hpass (Nat.pair j (Nat.pair m (Nat.pair p n)))] with k hk
      unfold lrwtjmTst at hk
      simp only [Nat.unpair_pair] at hk
      rw [hj] at hk
      exact hk
    have hXs : ∀ᶠ k in atTop, (Z (φ k)).shiftStart < a :=
      (eventually_ge_atTop M).mono fun k hk => by
        have h := hlt (k - M)
        rwa [Nat.sub_add_cancel hk] at h
    change MapCInfConvergenceOnCompacts (lrstChartRegion c c' S)
      (fun k => lrstRowMetricCoord (Z (φ k)).S.base.metric (Z (φ k)).T (ψ k) c c')
      (lrstChartMetricCoord c c')
    refine MapCInfConvergenceOnCompacts.of_locally_eventually_eqOn_compact
      (lrwtc_isOpen_region c c' hSo) fun q₀ hq₀ => ?_
    have hq₀' : ((q₀.1, q₀.2.1) : ℝ × EuclideanSpace ℝ (Fin c.dim)) ∈
        lrstChartRegion₀ c c' S := hq₀
    obtain ⟨j, e, hj, hxe⟩ := hgcov ⟨c, c'⟩ hc' _ (lrwtc_mem_img c c' hq₀')
    exact lrwtjm_local (fun k => Z (φ k)) hXs R hTI hSo (fun x hx => hx.1) ψ
      (fun K hK hKS => (hsm K hK hKS).mono fun _ hk => hk.2) c hc' hq₀ e (hgat _ _ hj)
      (href j e hj) hxe

end RicciFlow.Bamler.Structure
