/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowAlongWholeTestsChildren
import RicciFlow.Bamler.Structure.LimitRowGlueFloorsCurvature
import RicciFlow.Bamler.Structure.LimitRowGlueMapsDensity
import RicciFlow.Bamler.Structure.CodimTwoSliceWindowChildrenProof
import RicciFlow.Bamler.Structure.ConeLimitChartScalar
import RicciFlow.Bamler.Spacetime.SliceTransition
import RicciFlow.Analysis.Calculus.Compactness.SliceLimitHelpers

/-! # The slice-metric child of the whole-sequence tests, proved

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
lines 5430–5455).

`limitRowAlongWholeTestsSlice` proves `LimitRowAlongWholeTestsSliceStatement E`
(`LimitRowAlongWholeTestsChildren.lean`): stage maps along the whole sequence that are smooth
on compacta and have the joint metric field have the slice metric field.

*Proof.* Fix a regular chart `c`, a chart time `s`, a chart `c'` and a compact `K ⊆ c'.target`
whose chart points at time `s` lie in `ℛ*`. The convergence is local in `z ∈ K`
(`MapCInfConvergenceOnCompacts.of_nhds`). Near `z₀ ∈ K`, the point `x₀ = c(c'⁻¹ z₀, s) ∈ ℛ*`
lies in a regular chart `c₂` with `s` interior to its times (`limitRowStar_subset_regularPart`;
`s < 0`), related to `c` near `c'⁻¹ z₀` at time `s` by an isometric slice transition `χ`
(`RegularChart.exists_sliceTransition_isometry`). With `c₂' = chartAt` and
`θ = c₂' ∘ χ ∘ c'⁻¹` near `z₀`:

* on a ball `B₂` of chart coordinates of `c₂` about `(s, c₂' p₂)` inside the chart region of
  `ℛ*`, the reads of the stage maps are eventually smooth (`LrwtSmooth` on the compact chart
  image of the closed ball), so the joint coefficients `lrstRowMetricCoord` in `c₂` are smooth
  there (`contDiffAt_pullbackMetricCoefficients_partial`), and so are the chart coefficients
  (`ChartScalar.contDiffOn_joint_pullbackMetricCoefficients`);
* the joint metric field in `c₂` composed with the fixed smooth map
  `Θ(σ, z, v, w) = (σ, θ z, Dθ v, Dθ w)` converges in `C^∞` on compacta
  (`MapCInfConvergenceOnCompacts.precomp`), and its restriction to the slice `σ = s` converges
  in `C^p` (`mapCPConvergenceOn_affine_slice`);
* on the slice, these restricted coefficients are the slice coefficients in `c`: for the stage
  maps by the chain rule (`rowSliceMetricCoord_eq_comp_chart`), for the limit because `χ` is
  an isometry (`sliceMetricCoord_eq_of_isometric`).

This handles interior and endpoint chart times alike.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Calculus.Compactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `C^p` convergence on `S` transfers to sequences and limits that agree with the given ones
on an open neighbourhood of `S` (the sequence from some index on). -/
theorem lrwtSlice_mapCPConvergenceOn_congr {F₁ F₂ : Type*} [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {S O : Set F₁}
    (hO : IsOpen O) (hSO : S ⊆ O) {p : ℕ} {Φ Ψ : ℕ → F₁ → F₂} {Φ₀ Ψ₀ : F₁ → F₂}
    (hΦ : ∀ k, EqOn (Φ k) (Ψ k) O) (hΦ₀ : EqOn Φ₀ Ψ₀ O)
    (h : MapCPConvergenceOn S p Ψ Ψ₀) : MapCPConvergenceOn S p Φ Φ₀ := by
  intro ε hε
  obtain ⟨k0, hk0⟩ := h ε hε
  refine ⟨k0, fun k hk r hr x hx => ?_⟩
  have h1 : (fun y => Φ k y - Φ₀ y) =ᶠ[𝓝 x] (fun y => Ψ k y - Ψ₀ y) := by
    filter_upwards [hO.mem_nhds (hSO hx)] with y hy
    rw [hΦ k hy, hΦ₀ hy]
  have h2 := hk0 k hk r hr x hx
  simp only [mapDerivNorm] at h2 ⊢
  rwa [(h1.iteratedFDeriv ℝ r).eq_of_nhds]

/-- **Joint smoothness of the row Gram reads at a point** (the proof of
`thm1560RowGramSmooth`, for any space-time map whose chart read is smooth at the point). -/
theorem lrwtSlice_contDiffAt_rowMetricCoord {Y : ℝ} (Zk : LimitRow.{u} E Y) {a : ℝ}
    (hlt' : Zk.shiftStart < a) {I : Set ℝ} {F : MetricFlow.{u} I} (ψ : F.SpaceTime → Zk.M)
    (c : F.RegularChart) (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (q : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim))
    (hq1 : q.1 ∈ interior c.times) (hσ : q.1 ∈ Ioo a 0)
    (hF : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) ∞
      (lrstRead ψ Zk.p c c') (q.1, q.2.1)) :
    ContDiffAt ℝ ∞ (lrstRowMetricCoord Zk.S.base.metric Zk.T ψ c c') q := by
  have htime : Zk.T + (q.1, q.2.1).1 ∈ Ioo (splittingStart Zk.T Zk.tolerance 1) Zk.T := by
    rw [LimitRow.shiftStart_eq] at hlt'
    exact ⟨by simp only; linarith [hσ.1], by simp only; linarith [hσ.2]⟩
  have hB := contDiffAt_pullbackMetricCoefficients_partial Zk.isSolutionOn.smoothMetric
    isOpen_Ioo Zk.regularSlab Zk.T hF htime
  have hcomp := ((hB.comp q (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffAt
    ).clm_apply (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffAt).clm_apply
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffAt
  refine hcomp.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ x : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim) in 𝓝 q, x.1 ∈ interior c.times :=
    continuous_fst.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hq1)
  filter_upwards [hev] with x hx
  have hx' : x.1 ∈ c.times := interior_subset hx
  simp only [lrstRowMetricCoord, hx', ↓reduceDIte, Function.comp_apply,
    DifferentialGeometry.Geometry.pullbackMetricCoefficients_apply,
    lrstRead_slice_eq _ _ c c' hx']
  rfl

/-- **The slice metric field from the joint metric field**
(`LimitRowAlongWholeTestsSliceStatement`). See the module docstring. -/
theorem limitRowAlongWholeTestsSlice : LimitRowAlongWholeTestsSliceStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat ψ hsm hjm c s hs c' hc' K hKt hK hKS p
  have hR : R.times = Iic 0 := hZ.2.1
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  have hstar := isOpen_limitRowStar hR hS hI hIn hcompat
  -- the local statement
  have hloc : ∀ z₀ ∈ K, ∃ W ∈ 𝓝 z₀, MapCInfConvergenceOnCompacts
      (W ×ˢ ((univ : Set (EuclideanSpace ℝ (Fin c.dim))) ×ˢ
        (univ : Set (EuclideanSpace ℝ (Fin c.dim)))))
      (fun k => rowSliceMetricCoord ((Z (φ (id k))).S.base.metric ((Z (φ (id k))).T + s))
        (fun y => ψ k (c.toSpaceTime (y, ⟨s, hs⟩))) c')
      (sliceMetricCoord (c.metric s) c') := by
    intro z₀ hz₀
    have hx₀ := hKS z₀ hz₀
    have hs0 : s ∈ Ioo a 0 := hx₀.1
    -- a chart `c₂` with `s` interior to its times
    obtain ⟨c₂, hct, ⟨p₂, τs⟩, hpτ⟩ := limitRowStar_subset_regularPart hR hS hI hIn hcompat hx₀
    have hτs : (τs : ℝ) = s := congrArg (fun x : R.flow.SpaceTime => (x.time : ℝ)) hpτ
    have hIic : R.times ∈ 𝓝 s :=
      Filter.mem_of_superset (Iic_mem_nhds hs0.2) fun r hr => hmem r hr
    have hct' : c₂.times ∈ 𝓝[R.times] s := hτs ▸ hct
    rw [nhdsWithin_eq_nhds.2 hIic] at hct'
    have hs2 : s ∈ interior c₂.times := mem_interior_iff_mem_nhds.2 hct'
    have hs2' : s ∈ c₂.times := interior_subset hs2
    have hpτ' : c.toSpaceTime (c'.symm z₀, ⟨s, hs⟩) = c₂.toSpaceTime (p₂, ⟨s, hs2'⟩) := by
      rw [← hpτ]
      exact congrArg c₂.toSpaceTime (Prod.ext rfl (Subtype.ext hτs))
    -- the isometric slice transition `χ`
    obtain ⟨-, χ, U, hU, hy₀U, hχy₀, hχU, hχd, hχiso⟩ :=
      RegularChart.exists_sliceTransition_isometry c c₂ hs hs2' hpτ'
    set c₂' := chartAt (EuclideanSpace ℝ (Fin c₂.dim)) p₂ with hc₂'def
    have hc₂' : c₂' ∈ atlas (EuclideanSpace ℝ (Fin c₂.dim)) c₂.Carrier := chart_mem_atlas _ _
    have hp₂ : p₂ ∈ c₂'.source := mem_chart_source _ _
    have hcs : ContMDiffOn (𝓡 c.dim) (𝓡 c.dim) ∞ c'.symm c'.target :=
      contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')
    have hc₂sm : ContMDiffOn (𝓡 c₂.dim) (𝓡 c₂.dim) ∞ c₂' c₂'.source :=
      contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc₂')
    have hc₂s : ContMDiffOn (𝓡 c₂.dim) (𝓡 c₂.dim) ∞ c₂'.symm c₂'.target :=
      contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc₂')
    have hχsm : ContMDiffOn (𝓡 c.dim) (𝓡 c₂.dim) ∞ χ U := fun y hy =>
      (hχd ⟨y, hy⟩).contMDiffAt.contMDiffWithinAt
    have hUS : IsOpen (U ∩ χ ⁻¹' c₂'.source) :=
      hχsm.continuousOn.isOpen_inter_preimage hU c₂'.open_source
    set W₀ := c'.target ∩ c'.symm ⁻¹' (U ∩ χ ⁻¹' c₂'.source) with hW₀def
    have hW₀ : IsOpen W₀ := c'.continuousOn_symm.isOpen_inter_preimage c'.open_target hUS
    set θ : EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c₂.dim) :=
      fun z => c₂' (χ (c'.symm z)) with hθdef
    have hθsm : ContMDiffOn (𝓡 c.dim) (𝓡 c₂.dim) ∞ θ W₀ :=
      hc₂sm.comp (hχsm.comp (hcs.mono inter_subset_left) fun z hz => hz.2.1)
        fun z hz => hz.2.2
    have hθ : ContDiffOn ℝ ∞ θ W₀ := contMDiffOn_iff_contDiffOn.1 hθsm
    -- the chart region of `ℛ*` in `c₂`
    have hq₂ : (s, c₂' p₂) ∈
        lrstChartRegion₀ c₂ c₂' (limitRowStar Z φ R C M a hI hIn hcompat) := by
      refine ⟨hs2, c₂'.map_source hp₂, fun h => ?_⟩
      have he : c₂.toSpaceTime (c₂'.symm (c₂' p₂), ⟨s, h⟩) =
          c.toSpaceTime (c'.symm z₀, ⟨s, hs⟩) := by
        rw [c₂'.left_inv hp₂]
        exact hpτ'.symm
      rw [he]
      exact hx₀
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_lrstChartRegion₀ c₂ c₂' hstar) _ hq₂
    have hε2 : 0 < ε / 2 := half_pos hε
    set Kc := Metric.closedBall ((s, c₂' p₂) : ℝ × EuclideanSpace ℝ (Fin c₂.dim)) (ε / 2)
      with hKcdef
    have hKcO : Kc ⊆ lrstChartRegion₀ c₂ c₂' (limitRowStar Z φ R C M a hI hIn hcompat) :=
      (Metric.closedBall_subset_ball (by linarith)).trans hball
    set B₂ := Metric.ball ((s, c₂' p₂) : ℝ × EuclideanSpace ℝ (Fin c₂.dim)) (ε / 2)
      with hB₂def
    have hB₂K : B₂ ⊆ Kc := Metric.ball_subset_closedBall
    have hB₂t : ∀ q ∈ B₂, q.1 ∈ Ioo (s - ε / 2) (s + ε / 2) := fun q hq => by
      have h := Metric.mem_ball.1 hq
      rw [Prod.dist_eq] at h
      have h1 := (le_max_left _ _).trans_lt h
      rw [Real.dist_eq] at h1
      exact ⟨by linarith [(abs_lt.1 h1).1], by linarith [(abs_lt.1 h1).2]⟩
    have hB₂w : ∀ q ∈ B₂, q.1 ∈ Ioo a 0 := fun q hq => by
      obtain ⟨h1, -, h3⟩ := hKcO (hB₂K hq)
      exact (h3 (interior_subset h1)).1
    have hmemB : ∀ r : ℝ, ∀ y : EuclideanSpace ℝ (Fin c₂.dim), |r - s| < ε / 2 →
        dist y (c₂' p₂) < ε / 2 → (r, y) ∈ B₂ := fun r y hr hy => by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq]
      exact max_lt hr hy
    -- the compact chart image and eventual smoothness
    set d₀ := c₂.toSpaceTime (p₂, ⟨s, hs2'⟩) with hd₀
    have hrc : ContinuousOn (lrstRead (fun x : R.flow.SpaceTime => x) d₀ c₂ c₂') Kc :=
      (continuousOn_lrstRead_id c₂ c₂' d₀).mono fun q hq =>
        ⟨interior_subset (hKcO hq).1, (hKcO hq).2.1⟩
    set K₂ := lrstRead (fun x : R.flow.SpaceTime => x) d₀ c₂ c₂' '' Kc with hK₂def
    have hK₂c : IsCompact K₂ := (isCompact_closedBall _ _).image_of_continuousOn hrc
    have hK₂S : K₂ ⊆ limitRowStar Z φ R C M a hI hIn hcompat := by
      rintro _ ⟨q, hq, rfl⟩
      exact ((mem_lrstChartRegion₀_iff c₂ c₂' d₀ _ q).1 (hKcO hq)).2.2
    have hB₂reg : B₂ ⊆ lrstChartRegion₀ c₂ c₂' K₂ := fun q hq =>
      (mem_lrstChartRegion₀_iff c₂ c₂' d₀ K₂ q).2
        ⟨(hKcO (hB₂K hq)).1, (hKcO (hB₂K hq)).2.1, ⟨q, hB₂K hq, rfl⟩⟩
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hsm K₂ hK₂c hK₂S)
    set N := max N₀ M with hNdef
    have hJ : ∀ k, ∀ q ∈ B₂, ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c₂.dim)) 𝓘(ℝ, E) ∞
        (lrstRead (ψ (k + N)) (Z (φ (k + N))).p c₂ c₂') q := fun k q hq =>
      ((hN₀ (k + N) ((le_max_left _ _).trans (Nat.le_add_left _ _))).2 c₂ c₂' hc₂' q
        (hB₂reg hq)).contMDiffAt
        (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hq) hB₂reg)
    have hlt' : ∀ k, (Z (φ (k + N))).shiftStart < a := fun k => by
      have h := hlt (k + N - M)
      rwa [Nat.sub_add_cancel ((le_max_right N₀ M).trans (Nat.le_add_left _ _))] at h
    -- the joint coefficients in `c₂` on `D₂`
    set D₂ := {Q : ℝ × EuclideanSpace ℝ (Fin c₂.dim) × EuclideanSpace ℝ (Fin c₂.dim) ×
      EuclideanSpace ℝ (Fin c₂.dim) | (Q.1, Q.2.1) ∈ B₂} with hD₂def
    have hD₂ : IsOpen D₂ := Metric.isOpen_ball.preimage (by fun_prop)
    have hHs : ∀ k, ContDiffOn ℝ ∞ (lrstRowMetricCoord (Z (φ (k + N))).S.base.metric
        (Z (φ (k + N))).T (ψ (k + N)) c₂ c₂') D₂ := fun k Q hQ =>
      (lrwtSlice_contDiffAt_rowMetricCoord (Z (φ (k + N))) (hlt' k) (ψ (k + N)) c₂ c₂' Q
        (hKcO (hB₂K hQ)).1 (hB₂w _ hQ) (hJ k _ hQ)).contDiffWithinAt
    have hc₁ : s - ε / 2 ∈ c₂.times := by
      refine interior_subset (hKcO (?_ : (s - ε / 2, c₂' p₂) ∈ Kc)).1
      rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, dist_self,
        show s - ε / 2 - s = -(ε / 2) by ring, abs_neg, abs_of_pos hε2]
      exact max_le le_rfl hε2.le
    have hd₁ : s + ε / 2 ∈ c₂.times := by
      refine interior_subset (hKcO (?_ : (s + ε / 2, c₂' p₂) ∈ Kc)).1
      rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, dist_self,
        show s + ε / 2 - s = ε / 2 by ring, abs_of_pos hε2]
      exact max_le le_rfl hε2.le
    have hslab : Icc (s - ε / 2) (s + ε / 2) ⊆ c₂.times := c₂.ordConnected_times.out hc₁ hd₁
    have hSol := c₂.isRicciFlowOn.isSolutionOn_closed (by linarith) hslab
    have hP := ChartScalar.contDiffOn_joint_pullbackMetricCoefficients hSol.smoothMetric
      isOpen_Ioo (fun t ht => ht) c₂'.open_target hc₂s
    have hHinf : ContDiffOn ℝ ∞ (lrstChartMetricCoord c₂ c₂') D₂ := by
      have h1 := hP.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
        (s := D₂) fun Q hQ => ⟨hB₂t _ hQ, (hKcO (hB₂K hQ)).2.1⟩
      exact (h1.clm_apply (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
        ).clm_apply (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
    have hD₂reg : D₂ ⊆ lrstChartRegion c₂ c₂' (limitRowStar Z φ R C M a hI hIn hcompat) :=
      fun Q hQ => hKcO (hB₂K hQ)
    have hHconv : MapCInfConvergenceOnCompacts D₂
        (fun k => lrstRowMetricCoord (Z (φ (k + N))).S.base.metric (Z (φ (k + N))).T
          (ψ (k + N)) c₂ c₂') (lrstChartMetricCoord c₂ c₂') := fun S' hS' hS'D q =>
      (hjm c₂ c₂' hc₂' S' hS' (hS'D.trans hD₂reg) q).comp_subseq
        (φ := fun k => k + N) (fun x y h => Nat.add_lt_add_right h N)
    -- the neighbourhood `W₁` and the map `Θ`
    set W₁ := W₀ ∩ θ ⁻¹' Metric.ball (c₂' p₂) (ε / 2) with hW₁def
    have hW₁ : IsOpen W₁ := hθ.continuousOn.isOpen_inter_preimage hW₀ Metric.isOpen_ball
    have hθz₀ : θ z₀ = c₂' p₂ := by
      change c₂' (χ (c'.symm z₀)) = c₂' p₂
      rw [hχy₀]
    have hz₀W₁ : z₀ ∈ W₁ := by
      refine ⟨⟨hKt hz₀, hy₀U, ?_⟩, ?_⟩
      · change χ (c'.symm z₀) ∈ c₂'.source
        rw [hχy₀]
        exact hp₂
      · change θ z₀ ∈ Metric.ball (c₂' p₂) (ε / 2)
        rw [hθz₀]
        exact Metric.mem_ball_self hε2
    have hθ₁ : ContDiffOn ℝ ∞ θ W₁ := hθ.mono inter_subset_left
    have hdθ : ContDiffOn ℝ ∞ (fderiv ℝ θ) W₁ := hθ₁.fderiv_of_isOpen hW₁ (by simp)
    set V := Ioo (s - ε / 2) (s + ε / 2) ×ˢ (W₁ ×ˢ ((univ : Set (EuclideanSpace ℝ (Fin c.dim)))
      ×ˢ (univ : Set (EuclideanSpace ℝ (Fin c.dim))))) with hVdef
    have hV : IsOpen V := isOpen_Ioo.prod (hW₁.prod (isOpen_univ.prod isOpen_univ))
    set Θ : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim) → ℝ × EuclideanSpace ℝ (Fin c₂.dim) ×
          EuclideanSpace ℝ (Fin c₂.dim) × EuclideanSpace ℝ (Fin c₂.dim) :=
      fun Q => (Q.1, θ Q.2.1, fderiv ℝ θ Q.2.1 Q.2.2.1, fderiv ℝ θ Q.2.1 Q.2.2.2) with hΘdef
    have hπ : ContDiffOn ℝ ∞ (fun Q : ℝ × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) => Q.2.1) V :=
      (contDiff_fst.comp contDiff_snd).contDiffOn
    have hπmap : MapsTo (fun Q : ℝ × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) => Q.2.1) V W₁ :=
      fun Q hQ => hQ.2.1
    have hΘ : ContDiffOn ℝ ∞ Θ V :=
      contDiffOn_fst.prodMk ((hθ₁.comp hπ hπmap).prodMk
        (((hdθ.comp hπ hπmap).clm_apply
          (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn).prodMk
        ((hdθ.comp hπ hπmap).clm_apply
          (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn)))
    have hΘmap : MapsTo Θ V D₂ := fun Q hQ =>
      hmemB Q.1 (θ Q.2.1) (abs_sub_lt_iff.2 ⟨by linarith [hQ.1.2], by linarith [hQ.1.1]⟩)
        hQ.2.1.2
    have : ProperSpace (ℝ × EuclideanSpace ℝ (Fin c₂.dim) × EuclideanSpace ℝ (Fin c₂.dim) ×
        EuclideanSpace ℝ (Fin c₂.dim)) := FiniteDimensional.proper ℝ _
    have hpre := MapCInfConvergenceOnCompacts.precomp (f := Θ) hV hD₂ hHconv hΘ hΘmap hHs hHinf
    -- the stage maps on the slice
    have hstage : ∀ k, ∀ y ∈ W₁ ×ˢ ((univ : Set (EuclideanSpace ℝ (Fin c.dim))) ×ˢ
        (univ : Set (EuclideanSpace ℝ (Fin c.dim)))),
        rowSliceMetricCoord ((Z (φ (id (k + N)))).S.base.metric ((Z (φ (id (k + N)))).T + s))
          (fun y => ψ (k + N) (c.toSpaceTime (y, ⟨s, hs⟩))) c' y =
        lrstRowMetricCoord (Z (φ (k + N))).S.base.metric (Z (φ (k + N))).T (ψ (k + N)) c₂ c₂'
          (Θ (s, y)) := by
      rintro k ⟨z, v, w⟩ ⟨hz, -⟩
      have hsθ : (s, θ z) ∈ B₂ := hmemB s (θ z) (by rw [sub_self, abs_zero]; exact hε2) hz.2
      have hfun : (lrstRead (ψ (k + N)) (Z (φ (k + N))).p c₂ c₂' ∘ fun z' => (s, z')) =
          (fun y => ψ (k + N) (c₂.toSpaceTime (y, ⟨s, hs2'⟩))) ∘ c₂'.symm := by
        funext z'
        simp only [Function.comp_apply, lrstRead, hs2', ↓reduceDIte]
        rfl
      have hψ' : MDifferentiableAt (𝓡 c₂.dim) 𝓘(ℝ, E)
          ((fun y => ψ (k + N) (c₂.toSpaceTime (y, ⟨s, hs2'⟩))) ∘ c₂'.symm) (θ z) := by
        rw [← hfun]
        exact ((hJ k _ hsθ).comp (θ z) (f := fun z' => (s, z'))
          (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt).mdifferentiableAt
          (by simp)
      have hθd : DifferentiableAt ℝ θ z :=
        (hθ₁.contDiffAt (hW₁.mem_nhds hz)).differentiableAt (by simp)
      have hid : ∀ᶠ z' in 𝓝 z, (fun y => ψ (k + N) (c.toSpaceTime (y, ⟨s, hs⟩))) (c'.symm z') =
          (fun y => ψ (k + N) (c₂.toSpaceTime (y, ⟨s, hs2'⟩))) (c₂'.symm (θ z')) := by
        filter_upwards [hW₀.mem_nhds hz.1] with z' hz'
        rw [show c₂'.symm (θ z') = χ (c'.symm z') from c₂'.left_inv hz'.2.2,
          hχU _ hz'.2.1]
      rw [rowSliceMetricCoord_eq_comp_chart _ _ _ c' c₂' θ v w hid hψ' hθd]
      change _ = lrstRowMetricCoord (Z (φ (k + N))).S.base.metric (Z (φ (k + N))).T
        (ψ (k + N)) c₂ c₂' (s, θ z, fderiv ℝ θ z v, fderiv ℝ θ z w)
      simp only [lrstRowMetricCoord, hs2', ↓reduceDIte]
      rfl
    -- the limit on the slice
    have hlimit : ∀ y ∈ W₁ ×ˢ ((univ : Set (EuclideanSpace ℝ (Fin c.dim))) ×ˢ
        (univ : Set (EuclideanSpace ℝ (Fin c.dim)))),
        sliceMetricCoord (c.metric s) c' y = lrstChartMetricCoord c₂ c₂' (Θ (s, y)) := by
      rintro ⟨z, v, w⟩ ⟨hz, -⟩
      have ha : c'.symm z ∈ U ∩ χ ⁻¹' c₂'.source := hz.1.2
      have heq : (fun x => c₂'.symm (c₂' (χ x))) =ᶠ[𝓝 (c'.symm z)] χ := by
        filter_upwards [hUS.mem_nhds ha] with x hx
        exact c₂'.left_inv hx.2
      have hiso : ∀ v v' : TangentSpace (𝓡 c.dim) (c'.symm z),
          (c.metric s).inner (c'.symm z) v v' = (c₂.metric s).inner
            (c₂'.symm (c₂' (χ (c'.symm z))))
            (mfderiv (𝓡 c.dim) (𝓡 c₂.dim) (fun x => c₂'.symm (c₂' (χ x))) (c'.symm z) v)
            (mfderiv (𝓡 c.dim) (𝓡 c₂.dim) (fun x => c₂'.symm (c₂' (χ x))) (c'.symm z) v') := by
        intro v v'
        rw [heq.mfderiv_eq, c₂'.left_inv ha.2]
        exact (hχiso _ ha.1 v v').symm
      have hθ'md : MDifferentiableAt (𝓡 c.dim) 𝓘(ℝ, EuclideanSpace ℝ (Fin c₂.dim))
          (fun x => c₂' (χ x)) (c'.symm z) :=
        ((hc₂sm.contMDiffAt (c₂'.open_source.mem_nhds ha.2)).comp _
          (hχd ⟨_, ha.1⟩).contMDiffAt).mdifferentiableAt (by simp)
      exact sliceMetricCoord_eq_of_isometric (c.metric s) (c₂.metric s) hc' hc₂'
        (fun x => c₂' (χ x)) hz.1.1 hθ'md (c₂'.map_source ha.2) hiso v w
    -- restriction to the slice
    refine ⟨W₁, hW₁.mem_nhds hz₀W₁, fun S hS hSW q => ?_⟩
    let Λ : EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin c.dim) ×
          EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) :=
      ContinuousLinearMap.inr ℝ ℝ _
    have hΛ : ‖Λ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by simp [Λ, Prod.norm_def]
    have hΛa : ∀ y, Λ y + ((s : ℝ), (0 : EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim))) = (s, y) :=
      fun y => by simp [Λ]
    have hSV : ({s} ×ˢ S : Set (ℝ × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim))) ⊆ V := by
      rintro ⟨r, y⟩ ⟨hr, hy⟩
      rw [mem_singleton_iff] at hr
      subst hr
      exact ⟨⟨by linarith, by linarith⟩, hSW hy⟩
    have hD : ∀ y ∈ S, Λ y + ((s : ℝ), (0 : EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim))) ∈
        ({s} ×ˢ S : Set (ℝ × EuclideanSpace ℝ (Fin c.dim) ×
          EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim))) ∩ V := fun y hy => by
      rw [hΛa]
      exact ⟨⟨rfl, hy⟩, hSV ⟨rfl, hy⟩⟩
    have hsl := ChartScalar.mapCPConvergenceOn_affine_slice hV
      (fun k => ((hHs k).comp hΘ hΘmap).of_le (by exact_mod_cast le_top))
      ((hHinf.comp hΘ hΘmap).of_le (by exact_mod_cast le_top)) Λ hΛ _ hD
      (hpre _ (isCompact_singleton.prod hS) hSV q)
    have hsl' : MapCPConvergenceOn S q
        (fun k y => lrstRowMetricCoord (Z (φ (k + N))).S.base.metric (Z (φ (k + N))).T
          (ψ (k + N)) c₂ c₂' (Θ (s, y)))
        (fun y => lrstChartMetricCoord c₂ c₂' (Θ (s, y))) := by
      simpa only [hΛa, Function.comp_apply] using hsl
    exact mapCPConvergenceOn_of_shift N (lrwtSlice_mapCPConvergenceOn_congr
      (hW₁.prod (isOpen_univ.prod isOpen_univ)) hSW (fun k y hy => hstage k y hy)
      (fun y hy => hlimit y hy) hsl')
  -- the global statement
  have hglob : MapCInfConvergenceOnCompacts
      (K ×ˢ ((univ : Set (EuclideanSpace ℝ (Fin c.dim))) ×ˢ
        (univ : Set (EuclideanSpace ℝ (Fin c.dim)))))
      (fun k => rowSliceMetricCoord ((Z (φ (id k))).S.base.metric ((Z (φ (id k))).T + s))
        (fun y => ψ k (c.toSpaceTime (y, ⟨s, hs⟩))) c')
      (sliceMetricCoord (c.metric s) c') := by
    refine MapCInfConvergenceOnCompacts.of_nhds fun x hx => ?_
    obtain ⟨W, hW, hconv⟩ := hloc x.1 hx.1
    exact ⟨W ×ˢ (univ ×ˢ univ), prod_mem_nhds hW (prod_mem_nhds univ_mem univ_mem), hconv⟩
  exact hglob _ (hK.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
    (prod_mono subset_rfl (prod_mono (subset_univ _) (subset_univ _))) p

end RicciFlow.Bamler.Structure
