/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowAlongWholeTestsChildren
import RicciFlow.Bamler.Structure.LimitRowAlongWholeTestsCover
import RicciFlow.Bamler.Structure.LimitRowAlongWholeTestsStaticTransition
import RicciFlow.Bamler.Structure.LimitRowGlueTransitionJointCInfCalculus
import RicciFlow.Bamler.Structure.LimitRowGlueMapsDensity
import RicciFlow.Bamler.MetricFlow.RegularPartSecondCountable

/-! # Countable determination of the time-vector field

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
lines 5430–5455) and Definition 9.30.

`limitRowAlongWholeTestsTimeVector` proves the frozen
`LimitRowAlongWholeTestsTimeVectorStatement E` (`LimitRowAlongWholeTestsChildren.lean`).

*Tests.* As for the joint density field (`LimitRowAlongWholeTestsDensityJointProof.lean`),
countably many charts `e_i` cover the chart images of all charts (`lrwtc_countable_cover`); the
test `(i, m, p, n)` asks that the iterated derivatives of order `≤ p` of the mixed coefficient
`lrstTimeCoord` in `e_i` be `≤ 1/(n+1)` on the `m`-th compact of an exhaustion of the chart
region of `e_i` (`lrwtcTest`).

(i) Along `κ`, the time-vector field gives `C^∞` convergence to `0` on these compacta.

(ii) Along the whole sequence, near a point of the region of any chart `(c, c')`, `c` is
related to some `e_i` by a static transition `χ` (`regularChart_static_transition`), so the
space-time reads satisfy `Ψ_c(σ, z) = Ψ_e(σ, θ z)` with `θ = e_i ∘ χ ∘ c'⁻¹`. The time derivative
of the read is unchanged and the spatial one is composed with `Dθ`, so the mixed coefficient in
`(c, c')` at `(σ, z, v)` is that in `e_i` at `Θ(σ, z, v) = (σ, θ z, Dθ v)`, for the stage maps
wherever their reads are smooth. These are eventually smooth near the point (eventual smoothness
of the maps, `contDiffAt_timeCoefficient_partial`), so `lrwtc_transfer` transfers the
convergence through `Θ`, and `MapCInfConvergenceOnCompacts.of_locally_eventually_eqOn_compact`
globalizes it. The limit is `0` in both charts.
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

/-- **Space-time reads under a static transition.** If the chart points agree, so do the
reads. -/
theorem lrstRead_eq_of_chart_point {I : Set ℝ} {F : MetricFlow.{u} I} {N : Type*}
    (f : F.SpaceTime → N) (d : N) (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) (e : LrwtcCh F)
    {σ : ℝ} {z : EuclideanSpace ℝ (Fin c.dim)} {w : EuclideanSpace ℝ (Fin e.1.dim)}
    (h1 : σ ∈ c.times) (h2 : σ ∈ e.1.times)
    (hpt : e.1.toSpaceTime (e.2.symm w, ⟨σ, h2⟩) = c.toSpaceTime (c'.symm z, ⟨σ, h1⟩)) :
    lrstRead f d c c' (σ, z) = lrstRead f d e.1 e.2 (σ, w) := by
  simp only [lrstRead, lrstSliceRead, dite_eq_left h1, dite_eq_left h2]
  rw [hpt]

/-- **The local transfer.** Near a point `q₀` of the region of `(c, c')`, whose chart point lies
in the chart image of `e`, convergence of the mixed coefficients on the region of `e` gives
convergence of the mixed coefficients in `(c, c')`. -/
theorem lrwttv_local {Y a : ℝ} (Xs : ℕ → LimitRow.{u} E Y)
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
    {q₀ : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim)}
    (hq₀ : q₀ ∈ lrstChartRegion c c' S)
    (e : LrwtcCh R.flow) (he : e.2 ∈ atlas (EuclideanSpace ℝ (Fin e.1.dim)) e.1.Carrier)
    (hconv : MapCInfConvergenceOnCompacts (lrstChartRegion e.1 e.2 S)
      (fun k => lrstTimeCoord (Xs k).S.base.metric (Xs k).T (ψ k) (Xs k).p e.1 e.2)
      (fun _ => 0))
    (hx₀ : c.toSpaceTime (c'.symm q₀.2.1, ⟨q₀.1, interior_subset hq₀.1⟩) ∈ lrwtcImg S e) :
    ∃ (W : Set (ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim)))
      (g : ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) → ℝ),
      IsOpen W ∧ q₀ ∈ W ∧ MapCInfConvergenceOnCompacts W g (fun _ => 0) ∧
      ∀ K, IsCompact K → K ⊆ lrstChartRegion c c' S ∩ W →
        ∀ᶠ k in atTop, EqOn (lrstTimeCoord (Xs k).S.base.metric (Xs k).T (ψ k) (Xs k).p c c')
          (g k) K := by
  have htime : ∀ (c₁ : R.flow.RegularChart)
      (c₁' : OpenPartialHomeomorph c₁.Carrier (EuclideanSpace ℝ (Fin c₁.dim))) (q),
      q ∈ lrstChartRegion₀ c₁ c₁' S → q.1 ∈ Ioo a 0 :=
    fun c₁ c₁' q hq => hSt _ (hq.2.2 (interior_subset hq.1))
  obtain ⟨σ₀, z₀, v₀⟩ := q₀
  obtain ⟨hσint, hz₀, hxS⟩ := hq₀
  obtain ⟨-, ⟨y, ⟨σ₁, hσ₁⟩⟩, ⟨hysrc, hσ₁int⟩, hyx⟩ := hx₀
  have hσ : σ₁ = σ₀ := congrArg (fun x : R.flow.SpaceTime => (x.time : ℝ)) hyx
  subst σ₁
  obtain ⟨-, χ, U, O, hUo, hyU, hχy, hOo, hσO, hOc, hOe, hχd, hχ, -⟩ :=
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
  -- the reads in `(c, c')` are those in `e` composed with `(σ, z) ↦ (σ, θ z)`
  have hread : ∀ k, ∀ q ∈ W₀, lrstRead (ψ k) (Xs k).p c c' q =
      lrstRead (ψ k) (Xs k).p e.1 e.2 (q.1, θ q.2) := by
    rintro k ⟨σ, z⟩ ⟨-, hσO', ⟨-, hzU⟩, hzs⟩
    have h1 : σ ∈ c.times := hOc hσO'
    have h2 : σ ∈ e.1.times := hOe hσO'
    refine lrstRead_eq_of_chart_point (ψ k) (Xs k).p c c' e h1 h2 ?_
    change e.1.toSpaceTime (e.2.symm (e.2 (χ (c'.symm z))), ⟨σ, h2⟩) = _
    rw [e.2.left_inv hzs]
    exact hχ _ hzU σ hσO' h1 h2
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
  -- the open set `B` of `(σ, w, u)` with `(σ, w) ∈ B₀`, and smoothness of the coefficients
  set B : Set (ℝ × EuclideanSpace ℝ (Fin e.1.dim) × EuclideanSpace ℝ (Fin e.1.dim)) :=
    (fun y => (y.1, y.2.1)) ⁻¹' B₀ with hBdef
  have hBo : IsOpen B :=
    Metric.isOpen_ball.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hBRe : B ⊆ lrstChartRegion e.1 e.2 S := fun y hy => hBR hy
  have hAc : ∀ᶠ k in atTop, ContDiffOn ℝ ∞
      (lrstTimeCoord (Xs k).S.base.metric (Xs k).T (ψ k) (Xs k).p e.1 e.2) B := by
    filter_upwards [hsmB] with k hk
    intro y hy
    have hF : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin e.1.dim)) 𝓘(ℝ, E) ∞
        (lrstRead (ψ k) (Xs k).p e.1 e.2) (y.1, y.2.1) :=
      hk.1.contMDiffAt (Metric.isOpen_ball.mem_nhds hy)
    have ht := htime e.1 e.2 (y.1, y.2.1) (hBR hy)
    have hka := hk.2
    rw [LimitRow.shiftStart_eq] at hka
    have htime' : (Xs k).T + y.1 ∈ Ioo (splittingStart (Xs k).T (Xs k).tolerance 1) (Xs k).T :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact (contDiffAt_timeCoefficient_partial (Xs k).isSolutionOn.smoothMetric isOpen_Ioo
      (Xs k).regularSlab (Xs k).T hF htime' y.2.2).contDiffWithinAt
  -- the coefficients in `(c, c')` are those in `e` composed with `Θ`
  set W₃ : Set (ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim)) :=
    (fun x => (x.1, x.2.1)) ⁻¹' W₀ with hW₃
  have hW₃o : IsOpen W₃ :=
    hW₀o.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  set Θ : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) →
      ℝ × EuclideanSpace ℝ (Fin e.1.dim) × EuclideanSpace ℝ (Fin e.1.dim) :=
    fun x => (x.1, θ x.2.1, fderiv ℝ θ x.2.1 x.2.2) with hΘdef
  have hΘs : ContDiffOn ℝ ∞ Θ W₃ := by
    have hπ : ContDiffOn ℝ ∞
        (fun x : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) => x.2.1) W₃ :=
      (contDiff_fst.comp contDiff_snd).contDiffOn
    have hπmap : MapsTo
        (fun x : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) => x.2.1) W₃ Z2 :=
      fun x hx => hx.2.2
    have hdθ : ContDiffOn ℝ ∞ (fderiv ℝ θ) Z2 := hθs.fderiv_of_isOpen hZ2o (by simp)
    exact contDiffOn_fst.prodMk ((hθs.comp hπ hπmap).prodMk
      ((hdθ.comp hπ hπmap).clm_apply (contDiff_snd.comp contDiff_snd).contDiffOn))
  have hcoef : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin e.1.dim)) 𝓘(ℝ, E) ∞
      (lrstRead (ψ k) (Xs k).p e.1 e.2) B₀ → ∀ x ∈ W₃, Θ x ∈ B →
      lrstTimeCoord (Xs k).S.base.metric (Xs k).T (ψ k) (Xs k).p c c' x =
        lrstTimeCoord (Xs k).S.base.metric (Xs k).T (ψ k) (Xs k).p e.1 e.2 (Θ x) := by
    rintro k hk ⟨σ, z, v⟩ hx hΘ
    have hW : (σ, z) ∈ W₀ := hx
    have hz2 : z ∈ Z2 := hW.2.2
    have hB : ((σ, θ z) : ℝ × EuclideanSpace ℝ (Fin e.1.dim)) ∈ B₀ := hΘ
    have hΨe : MDifferentiableAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin e.1.dim)) 𝓘(ℝ, E)
        (lrstRead (ψ k) (Xs k).p e.1 e.2) (σ, θ z) :=
      (hk.contMDiffAt (Metric.isOpen_ball.mem_nhds hB)).mdifferentiableAt (by simp)
    have hθd : DifferentiableAt ℝ θ z :=
      (hθs.contDiffAt (hZ2o.mem_nhds hz2)).differentiableAt (by simp)
    have h0 := hread k (σ, z) hW
    have ht : (fun s => lrstRead (ψ k) (Xs k).p c c' (s, z)) =ᶠ[𝓝 σ]
        fun s => lrstRead (ψ k) (Xs k).p e.1 e.2 (s, θ z) := by
      have hev : ∀ᶠ s in 𝓝 σ, (s, z) ∈ W₀ :=
        (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
          (hW₀o.mem_nhds hW)
      exact hev.mono fun s hs => hread k (s, z) hs
    have hs : (fun z' => lrstRead (ψ k) (Xs k).p c c' (σ, z')) =ᶠ[𝓝 z]
        lrstRead (ψ k) (Xs k).p e.1 e.2 ∘ fun z' => (σ, θ z') := by
      have hev : ∀ᶠ z' in 𝓝 z, (σ, z') ∈ W₀ :=
        (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
          (hW₀o.mem_nhds hW)
      exact hev.mono fun z' hz' => hread k (σ, z') hz'
    have h1 := mfderiv_apply_of_eventuallyEq hs hΨe ((differentiableAt_const σ).prodMk hθd) v
    have h2 := mfderiv_apply_of_eventuallyEq
      (Φ := fun w => lrstRead (ψ k) (Xs k).p e.1 e.2 (σ, w)) (γ := fun w => (σ, w))
      (x := θ z) EventuallyEq.rfl hΨe ((differentiableAt_const σ).prodMk differentiableAt_fun_id)
      (fderiv ℝ θ z v)
    rw [fderiv_const_prodMk_apply σ hθd] at h1
    rw [fderiv_const_prodMk_apply (f := fun w => w) σ differentiableAt_fun_id,
      fderiv_fun_id] at h2
    have hsp : mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (fun z' => lrstRead (ψ k) (Xs k).p c c' (σ, z')) z v =
        mfderiv (𝓡 e.1.dim) 𝓘(ℝ, E) (fun w => lrstRead (ψ k) (Xs k).p e.1 e.2 (σ, w)) (θ z)
          (fderiv ℝ θ z v) :=
      h1.trans h2.symm
    change ((Xs k).S.base.metric ((Xs k).T + σ)).inner (lrstRead (ψ k) (Xs k).p c c' (σ, z))
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => lrstRead (ψ k) (Xs k).p c c' (s, z)) σ 1)
        (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (fun z' => lrstRead (ψ k) (Xs k).p c c' (σ, z')) z v) =
      ((Xs k).S.base.metric ((Xs k).T + σ)).inner (lrstRead (ψ k) (Xs k).p e.1 e.2 (σ, θ z))
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => lrstRead (ψ k) (Xs k).p e.1 e.2 (s, θ z)) σ 1)
        (mfderiv (𝓡 e.1.dim) 𝓘(ℝ, E) (fun w => lrstRead (ψ k) (Xs k).p e.1 e.2 (σ, w)) (θ z)
          (fderiv ℝ θ z v))
    have hT1 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => lrstRead (ψ k) (Xs k).p c c' (s, z)) σ 1 : E) =
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => lrstRead (ψ k) (Xs k).p e.1 e.2 (s, θ z)) σ 1 := by
      rw [ht.mfderiv_eq]
      rfl
    have key : ∀ (p p' : (Xs k).M) (a a' b b' : E), p = p' → a = a' → b = b' →
        ((Xs k).S.base.metric ((Xs k).T + σ)).inner p a b =
          ((Xs k).S.base.metric ((Xs k).T + σ)).inner p' a' b' := by
      rintro p _ a _ b _ rfl rfl rfl
      rfl
    exact key _ _ _ _ _ _ h0 hT1 hsp
  -- the transfer
  set D := W₃ ∩ Θ ⁻¹' B with hD
  have hDo : IsOpen D := hΘs.continuousOn.isOpen_inter_preimage hW₃o hBo
  have hT := lrwtc_transfer hDo hBo (hΘs.mono inter_subset_left)
    (fun x hx => hx.2) (fun K hK hKB => hconv K hK (hKB.trans hBRe)) hAc contDiffOn_const
  have hq₀D : ((σ₀, z₀, v₀) : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim))
      ∈ D := by
    refine ⟨⟨⟨hσint, hz₀, hxS⟩, hσO, ⟨hz₀, hyU⟩, ?_⟩, Metric.mem_ball_self (half_pos hr)⟩
    change χ (c'.symm z₀) ∈ e.2.source
    rw [hχy]
    exact hysrc
  refine ⟨D, fun k x => lrstTimeCoord (Xs k).S.base.metric (Xs k).T (ψ k) (Xs k).p e.1 e.2
    (Θ x), hDo, hq₀D, hT, ?_⟩
  intro K _ hK
  filter_upwards [hsmB] with k hk x hx
  exact hcoef k hk.1 x (hK hx).2.1 (hK hx).2.2

/-- The tests: `j = ⟨i, m, p, n⟩` is the test `(m, p, n)` on the region of the `i`-th chart of
the countable cover, for the mixed coefficient with limit `0`. -/
def lrwttvTst {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ)
    (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (S : Set R.flow.SpaceTime)
    (g : ℕ → Option (LrwtcCh R.flow)) (j k : ℕ) (f : R.flow.SpaceTime → (Z (φ k)).M) : Prop :=
  (g j.unpair.1).elim True fun e =>
    lrwtcTest (lrstChartRegion e.1 e.2 S :
        Set (ℝ × EuclideanSpace ℝ (Fin e.1.dim) × EuclideanSpace ℝ (Fin e.1.dim)))
      j.unpair.2.unpair.1 j.unpair.2.unpair.2.unpair.1 j.unpair.2.unpair.2.unpair.2
      (lrstTimeCoord (Z (φ k)).S.base.metric (Z (φ k)).T f (Z (φ k)).p e.1 e.2) (fun _ => 0)

/-- **Countable determination of the time-vector field.** See the module docstring. -/
theorem limitRowAlongWholeTestsTimeVector :
    LimitRowAlongWholeTestsTimeVectorStatement.{u} E := by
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
  refine ⟨lrwttvTst Z φ R S g, ?_, ?_⟩
  · -- (i) along `κ`, the time-vector field passes every test
    intro κ _ ψ _ htv j
    rcases hj : g j.unpair.1 with _ | e
    · exact Eventually.of_forall fun k => by
        unfold lrwttvTst
        rw [hj]
        trivial
    · filter_upwards [eventually_lrwtcTest
        (Φ := fun k => lrstTimeCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (ψ k)
          (Z (φ (κ k))).p e.1 e.2)
        (htv e.1 e.2 (hgat _ _ hj)) j.unpair.2.unpair.1 j.unpair.2.unpair.2.unpair.1
        j.unpair.2.unpair.2.unpair.2] with k hk
      unfold lrwttvTst
      rw [hj]
      exact hk
  · -- (ii) along the whole sequence, passing every test gives the time-vector field
    intro ψ hsm hpass c c' hc'
    have href : ∀ j e, g j = some e → MapCInfConvergenceOnCompacts (lrstChartRegion e.1 e.2 S)
        (fun k => lrstTimeCoord (Z (φ k)).S.base.metric (Z (φ k)).T (ψ k) (Z (φ k)).p e.1 e.2)
        (fun _ => 0) := by
      intro j e hj
      refine mapCInf_of_lrwtcTest (lrwtc_isOpen_region e.1 e.2 hSo) fun m p n => ?_
      filter_upwards [hpass (Nat.pair j (Nat.pair m (Nat.pair p n)))] with k hk
      unfold lrwttvTst at hk
      simp only [Nat.unpair_pair] at hk
      rw [hj] at hk
      exact hk
    have hXs : ∀ᶠ k in atTop, (Z (φ k)).shiftStart < a :=
      (eventually_ge_atTop M).mono fun k hk => by
        have h := hlt (k - M)
        rwa [Nat.sub_add_cancel hk] at h
    change MapCInfConvergenceOnCompacts (lrstChartRegion c c' S)
      (fun k => lrstTimeCoord (Z (φ k)).S.base.metric (Z (φ k)).T (ψ k) (Z (φ k)).p c c')
      (fun _ => 0)
    refine MapCInfConvergenceOnCompacts.of_locally_eventually_eqOn_compact
      (lrwtc_isOpen_region c c' hSo) fun q₀ hq₀ => ?_
    have hq₀' : ((q₀.1, q₀.2.1) : ℝ × EuclideanSpace ℝ (Fin c.dim)) ∈
        lrstChartRegion₀ c c' S := hq₀
    obtain ⟨j, e, hj, hxe⟩ := hgcov ⟨c, c'⟩ hc' _ (lrwtc_mem_img c c' hq₀')
    exact lrwttv_local (fun k => Z (φ k)) hXs R hTI hSo (fun x hx => hx.1) ψ
      (fun K hK hKS => (hsm K hK hKS).mono fun _ hk => hk.2) c hc' hq₀ e (hgat _ _ hj)
      (href j e hj) hxe

end RicciFlow.Bamler.Structure
