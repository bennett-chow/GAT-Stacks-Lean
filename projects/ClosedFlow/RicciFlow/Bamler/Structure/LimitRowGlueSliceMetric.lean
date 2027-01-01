/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueSmoothSlice
import RicciFlow.Bamler.Structure.LimitRowGlueSliceMetricRow
import RicciFlow.Bamler.Structure.LimitRowGlueSliceMetricChain

/-! # Slice-metric convergence of the local maps of an atlas member

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31, journal
9.21(a), metric line), proof l.6018–6186.

`limitRowGlueLocalSliceMetric` proves `LimitRowGlueLocalSliceMetricStatement E`: for an atlas
member `K`, the coordinate metrics of `(ψ^K_k)^* g_k(T_k + s)` in a chart `c'` of a regular
chart `c` of `R` converge in `C^∞` to those of `c.metric s` on compacta of the slice
coordinates over `W_K`.

*Proof.* Both sides are local, so it suffices to show convergence on a neighbourhood
`W₀ × F × F` of each point (`MapCInfConvergenceOnCompacts.of_locally_eventually_eqOn_compact`).
Near `z₀`, the slice transition `χ` from `c` to the lift of `K.lim` is a smooth isometry
(`RegularChart.exists_sliceTransition_isometry`); put `θ = e ∘ χ ∘ c'⁻¹` for the chart `e` of
`K.lim.Carrier` at `χ(c'⁻¹ z₀)`. Then

* `sliceMetricCoord (c.metric s) c' (z, v, w) = h^∞(θ z)(Dθ v, Dθ w)` for the coordinate form
  `h^∞ = lrsmForm (K.lim.metric s)` (isometry of `χ`, `inner_mfderiv_eq_lrsmForm`);
* for large `k`, `ψ^K_k ∘ c'⁻¹ = ι_k ∘ toCarrier_k ∘ e⁻¹ ∘ θ` on `W₀` (`lrglMap_eq`), with `ι_k`
  the stage slice read in the row manifold, an isometric immersion
  (`LimitRow.windowRegularChart_slice_inner`); so the row coordinate metric is
  `h^k(θ z)(Dθ v, Dθ w)` for `h^k = lrsmForm` of the pull-back
  `localPullMetric ((K.chart k).metric s) (toCarrier k)`.

The pull-backs converge intrinsically to `K.lim.metric s` (`ConvergenceChart.metric_tendsto`
at `[s, s]`), hence `h^k → h^∞` in `C^∞` on the chart target (`lrsmForm_convergence`), and so
do their pull-backs by the fixed map `θ` (`MapCInfConvergenceOnCompacts.pullbackForm_comp_fderiv`)
and their evaluations (`mapCInf_eval_prod`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`LimitRowGlueLocalSliceMetricStatement E`**: the slice metrics of the local maps of an
atlas member converge in every chart. See the module docstring. -/
theorem limitRowGlueLocalSliceMetric : LimitRowGlueLocalSliceMetricStatement.{u} E := by
  classical
  intro _ Y Z _ φ R C hZ a M hlt _ τ _ K c s hs c' hc' L hLt hL hLW p
  have hR : R.times = Iic 0 := hZ.2.1
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  have hopen : IsOpen (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) :
      Set R.times) := by
    have he : (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) : Set R.times) =
        {t : R.times | a < (t : ℝ)} ∩ {t : R.times | (t : ℝ) < 0} := by
      ext t
      exact ⟨fun h => ⟨h.1.2.1, h.1.2.2⟩,
        fun h => ⟨⟨(show (t : ℝ) < 0 from h.2).le, h.1, h.2⟩, t.2⟩⟩
    rw [he]
    exact (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hJ : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times).OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter (by rw [hR]; exact ordConnected_Iic)
  have hleft : ∀ t : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times : Set ℝ),
      IsLeftAccumulationTime ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) t := by
    intro t
    have h1 : a < (t : ℝ) := t.2.1.2.1
    have h2 : (t : ℝ) < 0 := t.2.1.2.2
    refine isLeftAccumulationTime_of_ordConnected hJ t ⟨⟨(a + t) / 2, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩, ?_⟩
    · exact show (a + t) / 2 ≤ 0 by linarith
    · linarith
    · linarith
    · exact hmem _ (by linarith)
    · exact show (a + t) / 2 < (t : ℝ) by linarith
  let K' : R.flow.RegularChart :=
    RegularChart.liftTimeRestrictionOfLeftAccumulation (F := R.flow)
      (hJI := inter_subset_right) K.lim hopen hleft
  -- the slice coordinates over `W_K`
  set x : EuclideanSpace ℝ (Fin c.dim) → R.flow.SpaceTime :=
    fun z => c.toSpaceTime (c'.symm z, ⟨s, hs⟩) with hxdef
  have hxc : ContinuousOn x c'.target :=
    c.isOpenEmbedding_toSpaceTime.continuous.comp_continuousOn
      (c'.continuousOn_symm.prodMk continuousOn_const)
  set S : Set (EuclideanSpace ℝ (Fin c.dim)) := c'.target ∩ x ⁻¹' lrglChartDom K with hSdef
  have hSo : IsOpen S := hxc.isOpen_inter_preimage c'.open_target
    (isOpen_lrglDom hZ.2.1 K.lim.isOpen_range_toSpaceTime)
  have hSU : IsOpen (S ×ˢ (univ ×ˢ univ) : Set (EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim))) :=
    hSo.prod (isOpen_univ.prod isOpen_univ)
  have hsymm : ∀ z ∈ c'.target, ContMDiffAt (𝓡 c.dim) (𝓡 c.dim) ∞ c'.symm z := fun z hz =>
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')).contMDiffAt
      (c'.open_target.mem_nhds hz)
  -- the pull-backs of the stage metrics at time `s`
  let G : ℕ → SmoothRiemannianMetric (𝓡 K.lim.dim) K.lim.Carrier := fun n =>
    if h : IsLocalDiffeomorph (𝓡 K.lim.dim) (𝓡 (K.chart n).dim) ∞ (K.toCarrier n) then
      localPullMetric ((K.chart n).metric s) (K.toCarrier n) h
    else K.lim.metric s
  have hG : ∀ n (h : IsLocalDiffeomorph (𝓡 K.lim.dim) (𝓡 (K.chart n).dim) ∞ (K.toCarrier n)),
      G n = localPullMetric ((K.chart n).metric s) (K.toCarrier n) h := fun n h => dite_eq_left h
  suffices hmain : MapCInfConvergenceOnCompacts (S ×ˢ (univ ×ˢ univ))
      (fun k => rowSliceMetricCoord
        ((Z (φ (τ k + M))).S.base.metric ((Z (φ (τ k + M))).T + s))
        (fun y => lrglMap K k (c.toSpaceTime (y, ⟨s, hs⟩))) c')
      (sliceMetricCoord (c.metric s) c') by
    exact hmain _ (hL.prod ((isCompact_closedBall _ _).prod
      (isCompact_closedBall _ _)))
      (fun q hq => ⟨⟨hLt hq.1, hLW _ hq.1⟩, trivial, trivial⟩) p
  apply MapCInfConvergenceOnCompacts.of_locally_eventually_eqOn_compact hSU
  rintro ⟨z0, v0, w0⟩ ⟨hz0, -, -⟩
  -- the slice transition near `c'⁻¹ z₀`
  obtain ⟨hsw, q0, hq0⟩ := hz0.2
  have hq0s : ((q0.2 : K.lim.times) : ℝ) = s := congrArg (fun w => (w.time : ℝ)) hq0
  have htK : s ∈ K.lim.times := hq0s ▸ q0.2.2
  have hK'0 : K'.toSpaceTime (q0.1, ⟨s, htK⟩) = c.toSpaceTime (c'.symm z0, ⟨s, hs⟩) := by
    have hq : (q0.1, (⟨s, htK⟩ : K.lim.times)) = q0 := Prod.ext rfl (Subtype.ext hq0s.symm)
    change (R.flow.restrictSpaceTimeEquiv inter_subset_right
      (K.lim.toSpaceTime (q0.1, ⟨s, htK⟩))).val = _
    rw [hq, hq0]
    rfl
  obtain ⟨-, χ0, U, hU, hy0U, -, hχ, hχd, hiso⟩ :=
    RegularChart.exists_sliceTransition_isometry c K' hs htK hK'0.symm
  let χ : c.Carrier → K.lim.Carrier := χ0
  have hiso' : ∀ y ∈ U, ∀ v w : TangentSpace (𝓡 c.dim) y,
      (K.lim.metric s).inner (χ y) (mfderiv (𝓡 c.dim) (𝓡 K.lim.dim) χ y v)
        (mfderiv (𝓡 c.dim) (𝓡 K.lim.dim) χ y w) = (c.metric s).inner y v w := hiso
  have hχm : ∀ y ∈ U, ContMDiffAt (𝓡 c.dim) (𝓡 K.lim.dim) ∞ χ y := fun y hy =>
    (hχd ⟨y, hy⟩).contMDiffAt
  have hχcont : ContinuousOn χ U := fun y hy => (hχm y hy).continuousAt.continuousWithinAt
  set p0 : K.lim.Carrier := χ (c'.symm z0) with hp0
  -- the neighbourhood `W₀` and the coordinate transition `θ`
  set O1 : Set (EuclideanSpace ℝ (Fin c.dim)) := c'.target ∩ c'.symm ⁻¹' U with hO1def
  have hO1 : IsOpen O1 := c'.continuousOn_symm.isOpen_inter_preimage c'.open_target hU
  have hχc : ContinuousOn (fun z => χ (c'.symm z)) O1 :=
    hχcont.comp (c'.continuousOn_symm.mono inter_subset_left) fun z hz => hz.2
  set W0 : Set (EuclideanSpace ℝ (Fin c.dim)) :=
    (O1 ∩ (fun z => χ (c'.symm z)) ⁻¹' (extChartAt (𝓡 K.lim.dim) p0).source) ∩ S with hW0def
  have hW0 : IsOpen W0 :=
    (hχc.isOpen_inter_preimage hO1 (isOpen_extChartAt_source p0)).inter hSo
  have hz0W : z0 ∈ W0 := ⟨⟨⟨hz0.1, hy0U⟩, mem_extChartAt_source p0⟩, hz0⟩
  set θ : EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin K.lim.dim) :=
    fun z => extChartAt (𝓡 K.lim.dim) p0 (χ (c'.symm z)) with hθdef
  have hθc : ContDiffOn ℝ ∞ θ W0 := by
    intro z hz
    have hsrc : χ (c'.symm z) ∈ (chartAt (EuclideanSpace ℝ (Fin K.lim.dim)) p0).source := by
      rw [← extChartAt_source (𝓡 K.lim.dim)]
      exact hz.1.2
    have hθm : ContMDiffAt (𝓡 c.dim) (𝓡 K.lim.dim) ∞ θ z :=
      (contMDiffAt_extChartAt' hsrc).comp z ((hχm _ hz.1.1.2).comp z (hsymm z hz.1.1.1))
    exact (contMDiffAt_iff_contDiffAt.1 hθm).contDiffWithinAt
  have hθmap : MapsTo θ W0 (extChartAt (𝓡 K.lim.dim) p0).target := fun z hz =>
    (extChartAt (𝓡 K.lim.dim) p0).map_source hz.1.2
  have hθinv : ∀ z ∈ W0, (extChartAt (𝓡 K.lim.dim) p0).symm (θ z) = χ (c'.symm z) :=
    fun z hz => (extChartAt (𝓡 K.lim.dim) p0).left_inv hz.1.2
  -- convergence of the coordinate forms
  have hconvG : MetricCInfConvergenceOnCompacts G (K.lim.metric s) (K.lim.metric s) := by
    intro Kc hKc m ε hε
    have hsub : Icc s s ⊆ K.lim.times := by
      rw [Icc_self]
      exact singleton_subset_iff.2 htK
    obtain ⟨N, hN⟩ := eventually_atTop.1 (K.metric_tendsto Kc hKc s s hsub m ε hε)
    refine ⟨N, fun k hk => ?_⟩
    obtain ⟨hn, hb⟩ := hN k hk
    rw [hG k hn]
    exact hb s ⟨le_rfl, le_rfl⟩
  have hQ := mapCInf_lrsmForm_comp G (K.lim.metric s) hconvG p0 hW0 hθc hθmap
  have hEv : ∀ z ∈ W0, (fun z' => χ (c'.symm z')) =ᶠ[𝓝 z]
      fun z' => (extChartAt (𝓡 K.lim.dim) p0).symm (θ z') := fun z hz =>
    Filter.eventually_of_mem (hW0.mem_nhds hz) fun z' hz' => (hθinv z' hz').symm
  have hθd : ∀ z ∈ W0, DifferentiableAt ℝ θ z := fun z hz =>
    (hθc.contDiffAt (hW0.mem_nhds hz)).differentiableAt (by simp)
  have hfm : ∀ z ∈ W0, MDifferentiableAt (𝓡 c.dim) (𝓡 K.lim.dim) (fun z' => χ (c'.symm z')) z :=
    fun z hz => ((hχm _ hz.1.1.2).comp z (hsymm z hz.1.1.1)).mdifferentiableAt (by simp)
  refine ⟨W0 ×ˢ (univ ×ˢ univ),
    fun k q => lrsmForm (G k) p0 (θ q.1) (fderiv ℝ θ q.1 q.2.1) (fderiv ℝ θ q.1 q.2.2),
    hW0.prod (isOpen_univ.prod isOpen_univ), ⟨hz0W, trivial, trivial⟩,
    hQ.congr (hW0.prod (isOpen_univ.prod isOpen_univ)) (fun _ _ _ => rfl) ?_, ?_⟩
  · -- the limit coordinate metric
    rintro ⟨z, v, w⟩ ⟨hz, -, -⟩
    exact sliceMetricCoord_eq_lrsmForm (c.metric s) c' (K.lim.metric s) χ (hiso' _ hz.1.1.2)
      ((hχm _ hz.1.1.2).mdifferentiableAt (by simp))
      ((hsymm z hz.1.1.1).mdifferentiableAt (by simp)) p0 θ (hEv z hz) (hθd z hz) (hθmap hz) v w
  · -- the row coordinate metrics, for large `k`
    intro Kc _ hKc
    filter_upwards [K.eventually_embedding] with k hk
    rintro ⟨z, v, w⟩ hq
    have hz : z ∈ W0 := (hKc hq).2.1
    let ι : (K.chart k).Carrier → (Z (φ (τ k + M))).M :=
      fun y => ((K.chart k).slice ⟨s, hk.1 htK⟩ y).val
    have hΨ : ∀ z' ∈ W0, lrglMap K k (c.toSpaceTime (c'.symm z', ⟨s, hs⟩)) =
        ι (K.toCarrier k (χ (c'.symm z'))) := by
      intro z' hz'
      have hy : c'.symm z' ∈ U := hz'.1.1.2
      have hw : K.lim.toSpaceTime (χ (c'.symm z'), ⟨s, htK⟩) =
          limitRowWindowPoint Z φ R M a (c.toSpaceTime (c'.symm z', ⟨s, hs⟩)).time.2 hsw
            (c.toSpaceTime (c'.symm z', ⟨s, hs⟩)).point :=
        limitRowWindowPoint_eq_of_restrict (x := c.toSpaceTime (c'.symm z', ⟨s, hs⟩)) hsw _
          (hχ _ hy).symm
      have hx : c.toSpaceTime (c'.symm z', ⟨s, hs⟩) ∈ lrglChartDom K := ⟨hsw, _, hw⟩
      exact lrglMap_eq K k hx (χ (c'.symm z'), ⟨s, htK⟩) hw (hk.1 htK)
    have hrow : ∀ (y : (K.chart k).Carrier) (V W : TangentSpace (𝓡 (K.chart k).dim) y),
        ((Z (φ (τ k + M))).S.base.metric ((Z (φ (τ k + M))).T + s)).inner (ι y)
          (mfderiv (𝓡 (K.chart k).dim) 𝓘(ℝ, E) ι y V)
          (mfderiv (𝓡 (K.chart k).dim) 𝓘(ℝ, E) ι y W) = ((K.chart k).metric s).inner y V W :=
      fun y V W => LimitRow.windowRegularChart_slice_inner (Z (φ (τ k + M))) a (hlt (τ k))
        (K.chart k) ⟨s, hk.1 htK⟩ y V W
    have hιm : ∀ y, MDifferentiableAt (𝓡 (K.chart k).dim) 𝓘(ℝ, E) ι y := fun y =>
      ((LimitRow.contMDiff_windowRegularChart_slice (Z (φ (τ k + M))) a (hlt (τ k))
        (K.chart k) ⟨s, hk.1 htK⟩).contMDiffAt).mdifferentiableAt (by simp)
    change rowSliceMetricCoord ((Z (φ (τ k + M))).S.base.metric ((Z (φ (τ k + M))).T + s))
        (fun y => lrglMap K k (c.toSpaceTime (y, ⟨s, hs⟩))) c' (z, v, w) =
      lrsmForm (G k) p0 (θ z) (fderiv ℝ θ z v) (fderiv ℝ θ z w)
    rw [hG k hk.2.2]
    exact rowSliceMetricCoord_eq_lrsmForm _ _ c' ι (K.toCarrier k) χ ((K.chart k).metric s)
      hk.2.2 hrow hιm p0 θ (Filter.eventually_of_mem (hW0.mem_nhds hz) hΨ) (hfm z hz)
      (hEv z hz) (hθd z hz) (hθmap hz) v w

end RicciFlow.Bamler.Structure
