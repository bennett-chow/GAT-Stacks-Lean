/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitTieSpaceTimeSliceChildren
import RicciFlow.Analysis.Calculus.Compactness.CommonSmoothClosedSets
import RicciFlow.Analysis.Calculus.Compactness.LocalLimitGluing
import RicciFlow.Analysis.Calculus.Compactness.EventualSmoothComposition
import RicciFlow.Analysis.Calculus.Compactness.CanonicalSmoothConvergence

/-! # The joint limit of a space-time coordinate family (child (b1))

Proof of the frozen `SpaceTimeCoordJointLimitStatement`
(`CentredLimitTieSpaceTimeSliceChildren.lean`; Bamler III, arXiv:2009.03243v2, around lines
7125–7140, `Lem_conv_P_star`).

Route. `N × ℝ` is second countable (`ChartedSpace.secondCountable_of_sigmaCompact`), so
countably many points `P` of `N × (a, b)` have chart balls `ball (c P) (r P)` in the product
chart `chartAt P.1 × id` whose preimages cover `N × (a, b)`; each closed ball of twice the radius
lies in the chart target times `(a, b)`. On every closed ball `Q` the coordinates read in the
chart are eventually smooth on the open ball of twice the radius, with all jets eventually
bounded (`coord_bounded`), so `exists_common_smooth_closed_set_limits` gives one subsequence
along which all jets converge on all balls. The ball limits glue to one function
(`exists_global_limit_of_local_uniform_limits`), which is smooth on `N × (a, b)`. For an
arbitrary atlas chart, convergence on compacts is local (`mapCInfConvergenceOnCompacts_of_local`)
and near each point follows from a ball by the smooth chart change
(`mapCInfConvergenceOnCompacts_precomp_of_eventually_smooth`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Calculus.Compactness
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Compact smooth convergence is local.** If near every point of `U` the sequence and the
limit agree on an open set with a sequence converging there, the convergence holds on the
compact subsets of `U`. -/
theorem mapCInfConvergenceOnCompacts_of_local {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [LocallyCompactSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Set V} (f : ℕ → V → W) (g : V → W)
    (hloc : ∀ x ∈ U, ∃ D : Set V, IsOpen D ∧ x ∈ D ∧ ∃ (f' : ℕ → V → W) (g' : V → W),
      (∀ n, EqOn (f n) (f' n) D) ∧ EqOn g g' D ∧ MapCInfConvergenceOnCompacts D f' g') :
    MapCInfConvergenceOnCompacts U f g := by
  intro K hK hKU p ε hε
  choose! D hDo hxD f' g' hf' hg' hc using hloc
  have hcpt : ∀ x ∈ K, ∃ L : Set V, IsCompact L ∧ x ∈ interior L ∧ L ⊆ D x := fun x hx =>
    exists_compact_subset (hDo x (hKU hx)) (hxD x (hKU hx))
  choose! L hLc hxL hLD using hcpt
  obtain ⟨t, htK, hKt⟩ := hK.elim_nhds_subcover (fun x => interior (L x))
    (fun x hx => isOpen_interior.mem_nhds (hxL x hx))
  have hk : ∀ x ∈ t, ∃ k0 : ℕ, ∀ n : ℕ, k0 ≤ n → ∀ r : ℕ, r ≤ p → ∀ y ∈ L x,
      mapDerivNorm r (f' x n) (g' x) y ≤ ε := fun x hx =>
    hc x (hKU (htK x hx)) (L x) (hLc x (htK x hx)) (hLD x (htK x hx)) p ε hε
  choose! k0 hk0 using hk
  refine ⟨t.sup k0, fun n hn r hr y hy => ?_⟩
  obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.mp (hKt hy)
  have hyL : y ∈ L x := interior_subset hyx
  have hxU : x ∈ U := hKU (htK x hxt)
  have hyD : y ∈ D x := hLD x (htK x hxt) hyL
  have heq : (fun z => f n z - g z) =ᶠ[𝓝 y] fun z => f' x n z - g' x z := by
    filter_upwards [(hDo x hxU).mem_nhds hyD] with z hz
    rw [hf' x hxU n hz, hg' x hxU hz]
  have h := hk0 x hxt n ((Finset.le_sup hxt).trans hn) r hr y hyL
  unfold mapDerivNorm at h ⊢
  rwa [(heq.iteratedFDeriv ℝ r).eq_of_nhds]

/-- **A chart change in a product chart is smooth.** For atlas charts `ch`, `ch'`, the map
`x ↦ (ch' (ch.symm x.1), x.2)` is smooth at every `x` with `x.1 ∈ ch.target` and
`ch.symm x.1 ∈ ch'.source`. -/
theorem contDiffAt_chartChange_prod {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    {ch ch' : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin d)) N)
    (hch' : ch' ∈ atlas (EuclideanSpace ℝ (Fin d)) N) {x : EuclideanSpace ℝ (Fin d) × ℝ}
    (hx : x.1 ∈ ch.target) (hx' : ch.symm x.1 ∈ ch'.source) :
    ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) × ℝ =>
      ((ch' (ch.symm x.1), x.2) : EuclideanSpace ℝ (Fin d) × ℝ)) x := by
  have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × ℝ) (𝓡 d) ∞
      (fun x : EuclideanSpace ℝ (Fin d) × ℝ => ch.symm x.1) x :=
    ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hch)).contMDiffAt
      (ch.open_target.mem_nhds hx)).comp x contDiff_fst.contMDiff.contMDiffAt
  have h2 : ContMDiffAt (𝓡 d) (𝓡 d) ∞ ch' (ch.symm x.1) :=
    (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hch')).contMDiffAt
      (ch'.open_source.mem_nhds hx')
  have h3 : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) × ℝ => ch' (ch.symm x.1)) x :=
    (h2.comp x h1).contDiffAt
  exact h3.prodMk contDiffAt_snd

/-- **Smoothness from a product chart.** A function on `N × ℝ` whose reading in the product
chart `ch × id` is smooth at `(ch z.1, z.2)` is smooth at `z` (for `z.1 ∈ ch.source`). -/
theorem contMDiffAt_of_contDiffAt_chart_prod {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    {ch : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin d)) N) {f : N × ℝ → ℝ} {z : N × ℝ}
    (hz : z.1 ∈ ch.source)
    (hf : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) × ℝ => f (ch.symm x.1, x.2))
      (ch z.1, z.2)) :
    ContMDiffAt ((𝓡 d).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f z := by
  have hc : ContMDiffAt ((𝓡 d).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × ℝ) ∞
      (fun w : N × ℝ => ((ch w.1, w.2) : EuclideanSpace ℝ (Fin d) × ℝ)) z :=
    (((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hch)).contMDiffAt
      (ch.open_source.mem_nhds hz)).comp z contMDiffAt_fst).prodMk_space contMDiffAt_snd
  refine (hf.contMDiffAt.comp z hc).congr_of_eventuallyEq ?_
  filter_upwards [(ch.open_source.prod isOpen_univ).mem_nhds
    (show z ∈ ch.source ×ˢ (univ : Set ℝ) from ⟨hz, mem_univ _⟩)] with w hw
  exact (congrArg f (show ((ch.symm (ch w.1), w.2) : N × ℝ) = w from
    Prod.ext (ch.left_inv hw.1) rfl)).symm

/-- **Eventual smoothness in a product chart.** On a compact subset of `ch.target × (a, b)`
the coordinates of a space-time coordinate family, read in the product chart `ch × id`, are
eventually smooth (`exhausts`, `domain_open`, `coord_smooth`). -/
theorem SpaceTimeCoordFamily.eventually_contDiffOn_chart {Y : ℝ} {X : ℕ → LimitRow.{u} E Y}
    {φ : ℕ → ℕ} {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    {g : ℝ → SmoothRiemannianMetric (𝓡 d) N} {k : ℕ} {yy : ∀ i, Fin k → ℝ → (X i).M → ℝ}
    {a b : ℝ} (F : SpaceTimeCoordFamily X φ g yy a b) (j : Fin k)
    {ch : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin d)) N) {L : Set (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hL : IsCompact L) (hLW : L ⊆ ch.target ×ˢ Ioo a b) :
    ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) × ℝ =>
      yy (φ i) j ((X (φ i)).T + x.2) (F.map i (ch.symm x.1, x.2))) L := by
  have hσc : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) × ℝ => ((ch.symm x.1, x.2) : N × ℝ))
      L :=
    ((ch.continuousOn_symm.comp continuous_fst.continuousOn fun x hx => (hLW hx).1).prodMk
      continuous_snd.continuousOn)
  have hσL : (fun x : EuclideanSpace ℝ (Fin d) × ℝ => ((ch.symm x.1, x.2) : N × ℝ)) '' L ⊆
      univ ×ˢ Ioo a b := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨mem_univ _, (hLW hx).2⟩
  filter_upwards [F.exhausts _ (hL.image_of_continuousOn hσc) hσL] with i hi
  intro x hx
  have hdom : ((ch.symm x.1, x.2) : N × ℝ) ∈ F.domain i := hi ⟨x, hx, rfl⟩
  refine (contDiffAt_chart_prod_of_contMDiffAt hch (hLW hx).1
    (f := fun x : N × ℝ => yy (φ i) j ((X (φ i)).T + x.2) (F.map i x)) ?_).contDiffWithinAt
  exact (F.coord_smooth i j).contMDiffAt ((F.domain_open i).mem_nhds hdom)

/-- **Child (b1) proved: the joint limit in product charts.** See the module docstring for the
route: a countable cover by product-chart balls, one common subsequence for all jets on all
balls, gluing, and transfer to arbitrary atlas charts by the smooth chart change. -/
theorem spaceTimeCoordJointLimit : SpaceTimeCoordJointLimitStatement.{u} E := by
  intro Y X φ d N _ _ _ _ _ g k yy a b F μ hμ
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin d)) N
  obtain ⟨ch, hcha, hchs⟩ : ∃ ch : N × ℝ → OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d)),
      (∀ P, ch P ∈ atlas (EuclideanSpace ℝ (Fin d)) N) ∧ ∀ P, P.1 ∈ (ch P).source :=
    ⟨fun P => chartAt _ P.1, fun P => chart_mem_atlas _ _, fun P => mem_chart_source _ _⟩
  obtain ⟨c, hcdef⟩ : ∃ c : N × ℝ → EuclideanSpace ℝ (Fin d) × ℝ,
      ∀ P, c P = (ch P P.1, P.2) := ⟨fun P => (ch P P.1, P.2), fun _ => rfl⟩
  have hrad : ∀ P : N × ℝ, ∃ r : ℝ, 0 < r ∧
      (P.2 ∈ Ioo a b → closedBall (c P) (2 * r) ⊆ (ch P).target ×ˢ Ioo a b) := by
    intro P
    by_cases hP : P.2 ∈ Ioo a b
    · have hmem : c P ∈ (ch P).target ×ˢ Ioo a b := by
        rw [hcdef]
        exact ⟨(ch P).map_source (hchs P), hP⟩
      obtain ⟨ε, hε, hball⟩ :=
        Metric.isOpen_iff.mp ((ch P).open_target.prod isOpen_Ioo) _ hmem
      exact ⟨ε / 4, by positivity, fun _ => (closedBall_subset_ball (by linarith)).trans hball⟩
    · exact ⟨1, one_pos, fun h => absurd h hP⟩
  choose r hr hrW using hrad
  have hle : ∀ P, r P ≤ 2 * r P := fun P => by linarith [hr P]
  have hlt : ∀ P, r P < 2 * r P := fun P => by linarith [hr P]
  -- the countable cover
  obtain ⟨O, hOdef⟩ : ∃ O : N × ℝ → Set (N × ℝ), ∀ P, O P = ((ch P).source ×ˢ univ) ∩
      (fun z : N × ℝ => ((ch P z.1, z.2) : EuclideanSpace ℝ (Fin d) × ℝ)) ⁻¹'
        ball (c P) (r P) :=
    ⟨fun P => ((ch P).source ×ˢ univ) ∩
      (fun z : N × ℝ => ((ch P z.1, z.2) : EuclideanSpace ℝ (Fin d) × ℝ)) ⁻¹' ball (c P) (r P),
      fun _ => rfl⟩
  have hOo : ∀ P, IsOpen (O P) := fun P => by
    rw [hOdef]
    exact (((ch P).continuousOn.comp continuous_fst.continuousOn fun z hz => hz.1).prodMk
      continuous_snd.continuousOn).isOpen_inter_preimage ((ch P).open_source.prod isOpen_univ)
      isOpen_ball
  have hPO : ∀ P, P ∈ O P := fun P => by
    rw [hOdef]
    refine ⟨⟨hchs P, mem_univ _⟩, ?_⟩
    change ((ch P P.1, P.2) : EuclideanSpace ℝ (Fin d) × ℝ) ∈ ball (c P) (r P)
    rw [← hcdef]
    exact mem_ball_self (hr P)
  have hOmem : ∀ P z, z ∈ O P →
      z.1 ∈ (ch P).source ∧ ((ch P z.1, z.2) : EuclideanSpace ℝ (Fin d) × ℝ) ∈
        ball (c P) (r P) := fun P z hz => by
    rw [hOdef] at hz
    exact ⟨hz.1.1, hz.2⟩
  obtain ⟨t, htW, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := univ ×ˢ Ioo a b) (f := O)
    fun P _ => mem_nhdsWithin_of_mem_nhds ((hOo P).mem_nhds (hPO P))
  have : Countable t := htc.to_subtype
  -- the coordinates on the chart balls
  set f : Fin k × t → ℕ → EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun i n x =>
    yy (φ (μ n)) i.1 ((X (φ (μ n))).T + x.2) (F.map (μ n) ((ch i.2).symm x.1, x.2)) with hfdef
  have hQW : ∀ i : Fin k × t, closedBall (c i.2) (2 * r i.2) ⊆ (ch i.2).target ×ˢ Ioo a b :=
    fun i => hrW i.2 (htW i.2.2).2
  have hfS : ∀ i : Fin k × t, ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (f i n) (ball (c i.2) (2 * r i.2)) := by
    intro i
    exact (hμ.tendsto_atTop.eventually (F.eventually_contDiffOn_chart i.1 (hcha i.2)
      (ProperSpace.isCompact_closedBall _ _) (hQW i))).mono fun n hn =>
        hn.mono ball_subset_closedBall
  have hbound : ∀ (i : Fin k × t) (q : ℕ), ∃ C : ℝ≥0, ∀ᶠ n in atTop,
      ∀ x ∈ closedBall (c i.2) (r i.2),
        ‖iteratedFDerivWithin ℝ q (f i n) (ball (c i.2) (2 * r i.2)) x‖ ≤ C := by
    intro i q
    obtain ⟨C, hC⟩ := F.coord_bounded i.1 (ch i.2) (hcha i.2) _
      (ProperSpace.isCompact_closedBall _ _)
      ((closedBall_subset_closedBall (hle _)).trans (hQW i)) q
    refine ⟨C.toNNReal, (hμ.tendsto_atTop.eventually hC).mono fun n hn x hx => ?_⟩
    rw [iteratedFDerivWithin_of_isOpen q isOpen_ball (closedBall_subset_ball (hlt _) hx)]
    exact (hn x hx).trans (Real.le_coe_toNNReal C)
  obtain ⟨κ, v, hκ, hv⟩ := exists_common_smooth_closed_set_limits
    (fun i : Fin k × t => ball (c i.2) (2 * r i.2)) (fun i => closedBall (c i.2) (r i.2))
    (fun _ => isOpen_ball.uniqueDiffOn) (fun _ => convex_closedBall _ _)
    (fun _ => ProperSpace.isCompact_closedBall _ _)
    (fun i => uniqueDiffOn_convex (convex_closedBall _ _)
      (by rw [interior_closedBall _ (hr i.2).ne']; exact ⟨_, mem_ball_self (hr i.2)⟩))
    (fun _ => closedBall_subset_ball (hlt _))
    (fun i => by rw [interior_closedBall _ (hr i.2).ne', closure_ball _ (hr i.2).ne'])
    f hfS hbound
  -- gluing
  obtain ⟨G, hG⟩ := exists_global_limit_of_local_uniform_limits (V := ℝ)
    (Y := fun _ => EuclideanSpace ℝ (Fin d) × ℝ)
    (fun n (z : Fin k × (N × ℝ)) =>
      yy (φ (μ (κ n))) z.1 ((X (φ (μ (κ n)))).T + z.2.2) (F.map (μ (κ n)) z.2))
    (fun (i : Fin k × t) (x : EuclideanSpace ℝ (Fin d) × ℝ) => (i.1, ((ch i.2).symm x.1, x.2)))
    (fun i => closedBall (c i.2) (r i.2)) v (fun i => (hv i).2.1)
  have hgc : ∀ i : Fin k × t, ContDiffOn ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin d) × ℝ => G (i.1, ((ch i.2).symm x.1, x.2)))
      (closedBall (c i.2) (r i.2)) := fun i => (hv i).1.congr (hG i).1
  have hconvP : ∀ i : Fin k × t, MapCInfConvergenceOnCompacts (ball (c i.2) (r i.2))
      (fun n => f i (κ n)) (fun x => G (i.1, ((ch i.2).symm x.1, x.2))) := by
    intro i
    refine mapCInfConvergenceOnCompacts_of_eventual_uniform_jets isOpen_ball _ _
      ((hκ.tendsto_atTop.eventually (hfS i)).mono fun n hn =>
        hn.mono (ball_subset_ball (hle _)))
      ((hgc i).mono ball_subset_closedBall) fun K _ hKU q => ?_
    refine TendstoUniformlyOn.congr_right (TendstoUniformlyOn.congr
      (((hv i).2.2 q).mono (hKU.trans ball_subset_closedBall))
      (Eventually.of_forall fun n x hx => iteratedFDerivWithin_of_isOpen q isOpen_ball
        (ball_subset_ball (hle _) (hKU hx)))) fun x hx => ?_
    have hxQ : x ∈ closedBall (c i.2) (r i.2) := ball_subset_closedBall (hKU hx)
    rw [← iteratedFDerivWithin_congr (hG i).1 hxQ q, ← iteratedFDerivWithin_univ]
    exact iteratedFDerivWithin_congr_set (eventuallyEqSet_univ.mpr
      (mem_of_superset (isOpen_ball.mem_nhds (hKU hx)) ball_subset_closedBall)) q
  refine ⟨κ, hκ, fun j q s => G (j, (q, s)), fun j z hz => ?_, fun j ch' hch' => ?_⟩
  · -- joint smoothness
    obtain ⟨P, hPt, hzP⟩ := mem_iUnion₂.mp (hcov hz)
    obtain ⟨hzs, hzb⟩ := hOmem P z hzP
    have hcz : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) × ℝ =>
        G (j, ((ch P).symm x.1, x.2))) (ch P z.1, z.2) :=
      (hgc (j, ⟨P, hPt⟩)).contDiffAt (mem_of_superset (isOpen_ball.mem_nhds hzb)
        ball_subset_closedBall)
    exact (contMDiffAt_of_contDiffAt_chart_prod (f := Function.uncurry fun q s => G (j, (q, s)))
      (hcha P) hzs hcz).contMDiffWithinAt
  · -- convergence in an arbitrary atlas chart
    refine mapCInfConvergenceOnCompacts_of_local _ _ fun x hx => ?_
    have hz : ((ch'.symm x.1, x.2) : N × ℝ) ∈ univ ×ˢ Ioo a b := ⟨mem_univ _, hx.2⟩
    obtain ⟨P, hPt, hzP⟩ := mem_iUnion₂.mp (hcov hz)
    have hτ : ContinuousOn (fun y : EuclideanSpace ℝ (Fin d) × ℝ => ((ch'.symm y.1, y.2) : N × ℝ))
        (ch'.target ×ˢ Ioo a b) :=
      (ch'.continuousOn_symm.comp continuous_fst.continuousOn fun y hy => hy.1).prodMk
        continuous_snd.continuousOn
    have hDo := hτ.isOpen_inter_preimage (ch'.open_target.prod isOpen_Ioo) (hOo P)
    have hkey : ∀ y ∈ (ch'.target ×ˢ Ioo a b) ∩
        (fun y : EuclideanSpace ℝ (Fin d) × ℝ => ((ch'.symm y.1, y.2) : N × ℝ)) ⁻¹' O P,
        (((ch P).symm (ch P (ch'.symm y.1)), y.2) : N × ℝ) = (ch'.symm y.1, y.2) := by
      intro y hy
      have hs : ch'.symm y.1 ∈ (ch P).source := (hOmem P _ hy.2).1
      rw [(ch P).left_inv hs]
    refine ⟨_, hDo, ⟨hx, hzP⟩, fun n y => f (j, ⟨P, hPt⟩) (κ n) (ch P (ch'.symm y.1), y.2),
      fun y => G (j, ((ch P).symm (ch P (ch'.symm y.1)), y.2)), fun n y hy => ?_,
      fun y hy => ?_, ?_⟩
    · exact congrArg (fun w : N × ℝ => yy (φ (μ (κ n))) j ((X (φ (μ (κ n)))).T + w.2)
        (F.map (μ (κ n)) w)) (hkey y hy).symm
    · exact congrArg (fun w : N × ℝ => G (j, w)) (hkey y hy).symm
    · exact mapCInfConvergenceOnCompacts_precomp_of_eventually_smooth hDo isOpen_ball
        (fun n => f (j, ⟨P, hPt⟩) (κ n)) (fun x => G (j, ((ch P).symm x.1, x.2)))
        (fun y => ((ch P (ch'.symm y.1), y.2) : EuclideanSpace ℝ (Fin d) × ℝ))
        (hconvP (j, ⟨P, hPt⟩))
        ((hκ.tendsto_atTop.eventually (hfS (j, ⟨P, hPt⟩))).mono fun n hn =>
          hn.mono (ball_subset_ball (hle _)))
        ((hgc (j, ⟨P, hPt⟩)).mono ball_subset_closedBall)
        (fun y hy => (contDiffAt_chartChange_prod hch' (hcha P) hy.1.1
          (hOmem P _ hy.2).1).contDiffWithinAt)
        fun y hy => (hOmem P _ hy.2).2

end RicciFlow.Bamler.Structure
