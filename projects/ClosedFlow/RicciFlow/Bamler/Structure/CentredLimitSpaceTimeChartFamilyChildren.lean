/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitTieSpaceTimeSliceChildren
import RicciFlow.Bamler.Structure.LimitRowWorldlineTransportChildren

/-! # Child (a), the space-time chart family of the centred limit, over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, around
lines 7125–7140 (`Lem_conv_P_star`, `Lem_splitting_map_HE_control_beyond`); Bamler II,
arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31).

`centredLimitSpaceTimeChartFamily_of_children` proves the frozen
`CentredLimitSpaceTimeChartFamilyStatement` (`CentredLimitTieSpaceTimeSliceChildren.lean`) as an
adapter onto proved Theorem 9.31 machinery, over two children about the normalized splitting
coordinates read along the glued maps:

* the glued maps `Dg` of Theorem 9.31 along the whole sequence, tied to `C`
  (`LimitRowSpacetimeMapsAlong''`), are obtained once, on the window `(-1, 0)`, exactly as in
  `centredLimitCylinderCurvatureSmall_of_children`: the window `Setting`
  (`IsLimitRowSlabLimit.exists_setting_restrict`), `limitRowSpacetimeWholeSequence'` over
  `limitRowSpacetimeGlueAlongTendsto_of_core limitRowGlueMapsCoreTendsto'
  limitRowGlueFloorsWorldline`;
* chart points of `c` at interior times in `(-1, 0)` lie in `ℛ*` only through
  `mem_limitRowStar_of_regularStar` with `limitRowRegularStar`;
* `F.map i (q, s) = Dg.map i (c(q, π s))`, with `π` the projection onto the closed window, so the
  map is total and continuous; domains are `(univ × (a, b)) ∩ c(·, π ·)⁻¹ U_i`;
* each slice `F.slice s` is built from the fields of `Dg` (`stSliceOfMaps`), so its charts are
  `F.map i (·, s)` by definition;
* the reach at `-1/2` is `Dg.point_tendsto` at constant time `-1/2`, passed to `κ ∘ κ'`.

The two children are `CentredChartFamilyCoordSmoothStatement` (smoothness of the pulled-back
coordinates on the domains) and `CentredChartFamilyJetBoundStatement` (uniform jet bounds).

No `hCharts`, Prop 17.3, Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, Nash-transfer,
`LimitRowWindowNashTransfer`, `NoncollapsedRFLimit*`, `ℛ = ℛ*`, `Box210NullEvery`, fixed-time
nullity, `prop161_frontier`, `cor162_canonical_frontier`, all-`φ` or all-`Δ` binder, 15.80 Gen
file, `CentredPastRadiusFloor`, `WindowCurvatureBound`, `Enlarged*` or `CurvatureDecay` input is a
binder of any statement here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The window points of a regular chart -/

section Window

variable {I : Set ℝ} {Fl : MetricFlow.{u} I}

/-- The chart time `π t ∈ [a, b] ⊆ interior c.times` nearest to `t` (`projIcc`). -/
def stChartWindowTime (c : Fl.RegularChart) {a b : ℝ} (hab : a ≤ b)
    (hsub : Icc a b ⊆ interior c.times) (t : ℝ) : c.times :=
  ⟨projIcc a b hab t, interior_subset (hsub (projIcc a b hab t).2)⟩

/-- On the window, `π t = t`. -/
theorem stChartWindowTime_coe_of_mem (c : Fl.RegularChart) {a b : ℝ} (hab : a ≤ b)
    (hsub : Icc a b ⊆ interior c.times) {t : ℝ} (ht : t ∈ Icc a b) :
    (stChartWindowTime c hab hsub t : ℝ) = t := by
  change ((projIcc a b hab t : Icc a b) : ℝ) = t
  rw [projIcc_of_mem hab ht]

/-- `π` is continuous. -/
theorem continuous_stChartWindowTime (c : Fl.RegularChart) {a b : ℝ} (hab : a ≤ b)
    (hsub : Icc a b ⊆ interior c.times) : Continuous (stChartWindowTime c hab hsub) :=
  (continuous_subtype_val.comp continuous_projIcc).subtype_mk _

/-- The space-time point `c(q, π s)` of the chart, a total continuous map of `(q, s)`. -/
def stChartWindowPoint (c : Fl.RegularChart) {a b : ℝ} (hab : a ≤ b)
    (hsub : Icc a b ⊆ interior c.times) (x : c.Carrier × ℝ) : Fl.SpaceTime :=
  c.toSpaceTime (x.1, stChartWindowTime c hab hsub x.2)

/-- `(q, s) ↦ c(q, π s)` is continuous. -/
theorem continuous_stChartWindowPoint (c : Fl.RegularChart) {a b : ℝ} (hab : a ≤ b)
    (hsub : Icc a b ⊆ interior c.times) : Continuous (stChartWindowPoint c hab hsub) :=
  c.isOpenEmbedding_toSpaceTime.continuous.comp
    (continuous_fst.prodMk ((continuous_stChartWindowTime c hab hsub).comp continuous_snd))

/-- A time slice `q ↦ c(q, t)` of a regular chart is continuous. -/
theorem continuous_stChartSlice (c : Fl.RegularChart) (t : c.times) :
    Continuous fun q : c.Carrier => c.toSpaceTime (q, t) :=
  c.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const)

end Window

/-! ## Slice convergences from the glued maps -/

/-- **The slice convergence of the glued maps at one chart time.** If the chart slice
`c(·, t)` lies in `ℛ*`, the glued maps `Dg` (Bamler II Theorem 9.31 along the whole sequence)
read along `c(·, t)` form a `SliceConvergence` onto `(c.Carrier, g'_s)`, `s = t`, with charts
`q ↦ Dg.map i (c(q, t))`: domains, smoothness, injectivity, metric convergence and both floors
are the fields of `Dg` on the compact images `c(K, t) ⊆ ℛ*`. -/
def stSliceOfMaps [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y}
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)}
    (Dg : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id) (c : R.flow.RegularChart)
    (s : ℝ) (t : c.times) (hts : (t : ℝ) = s)
    (hstar : ∀ q, c.toSpaceTime (q, t) ∈ limitRowStar Z φ R C M a hI hIn hcompat) :
    SliceConvergence Z φ s (c.metric s) where
  domain i := {q | c.toSpaceTime (q, t) ∈ Dg.domain i}
  domain_open i := (Dg.domain_open i).preimage (continuous_stChartSlice c t)
  exhausts K hK := by
    have hKs : (fun q => c.toSpaceTime (q, t)) '' K ⊆ limitRowStar Z φ R C M a hI hIn hcompat := by
      rintro _ ⟨q, -, rfl⟩
      exact hstar q
    filter_upwards [Dg.exhausts _ (hK.image (continuous_stChartSlice c t)) hKs] with i hi
    exact fun q hq => hi (mem_image_of_mem _ hq)
  chart i q := Dg.map i (c.toSpaceTime (q, t))
  chart_smooth i := Dg.slice_smooth c i t t.2
  chart_injOn i := by
    intro q₁ h₁ q₂ h₂ heq
    exact congrArg Prod.fst (c.injective_toSpaceTime (Dg.injOn i _ h₁ _ h₂ rfl heq))
  metric_converges c' hc' K hKt hK p := by
    subst hts
    exact Dg.slice_metric c t t.2 c' hc' K hKt hK (fun _ _ => hstar _) p
  radius_lower K hK := by
    subst hts
    have hKs : (fun q => c.toSpaceTime (q, t)) '' K ⊆ limitRowStar Z φ R C M a hI hIn hcompat := by
      rintro _ ⟨q, -, rfl⟩
      exact hstar q
    obtain ⟨r, hr, hev⟩ := Dg.radius_lower _ (hK.image (continuous_stChartSlice c t)) hKs
    exact ⟨r, hr, hev.mono fun i hi q hq => hi _ (mem_image_of_mem _ hq)⟩
  density_lower K hK := by
    subst hts
    have hKs : (fun q => c.toSpaceTime (q, t)) '' K ⊆ limitRowStar Z φ R C M a hI hIn hcompat := by
      rintro _ ⟨q, -, rfl⟩
      exact hstar q
    obtain ⟨η, hη, c₁, hc₁, hev⟩ := Dg.density_lower _ (hK.image (continuous_stChartSlice c t)) hKs
    exact ⟨η, hη, c₁, hc₁, hev.mono fun i hi σ hσ q hq => hi σ hσ _ (mem_image_of_mem _ hq)⟩

/-! ## The children -/

variable (E) in
/-- **Child (a1): the pulled-back coordinates are smooth on the domains** (Bamler III around
lines 7125–7140; Bamler II Theorem 9.31, joint smoothness of the glued maps). For the centred
rows, any glued maps `Dg` of Theorem 9.31 along the whole sequence on the window `(-1, 0)`, any
regular chart `c` and any window `[a, b] ⊆ interior c.times ∩ (-1, 0)`, every coordinate
`(q, s) ↦ Bᵢ(yᵢ - yᵢ(pᵢ, zᵢ))_j(Tᵢ + s, Dg.map i (c(q, π s)))` is smooth on
`(c.Carrier × (a, b)) ∩ c(·, π ·)⁻¹ U_i`.

*Why true (route).* Near a point `(q₀, s₀)` of the domain, `π = id` and, in the chart
`c' = chartAt q₀`, the map is `lrstRead (Dg.map i) _ c c' (s, c' q)`, smooth on
`lrstChartRegion₀ c c' U_i` (`Dg.joint_smooth`), composed with the smooth `(q, s) ↦ (s, c' q)`.
The row time `Tᵢ + s = zᵢ + 1/2 + s ∈ (zᵢ - 1/2, zᵢ + 1/2)` is interior to
`[zᵢ - δᵢ⁻¹, zᵢ + 1]`, where `(t, x) ↦ yᵢ(t, x)` is smooth (`CentredPastRows.smooth`); the
normalization is affine with constant coefficients. Size: 150–250 lines (chart bookkeeping).

*Refute verdict.* Not vacuous (flat static rows, identity maps, linear `y`). No junk: the domain
lies in `univ × (a, b)` with `[a, b] ⊆ (-1, 0)`, so the times read are interior regular times and
`π s = s` there. Universal in `Dg`, `c`, `[a, b]`; no subsequence. -/
def CentredChartFamilyCoordSmoothStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C → ∀ M : ℕ,
    Setting (limitRowWindow (h.limitRow Y hent) φ R M (-1))
      (limitRowWindowCorrespondence (h.limitRow Y hent) φ R C M (-1)) (∅ ∩ Ioo (-1) 0)
      (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow (h.limitRow Y hent) φ R M (-1) o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow (h.limitRow Y hent) φ R M (-1) o).times.Nontrivial)
      (hcompat : RegularPartsCompatible (limitRowWindow (h.limitRow Y hent) φ R M (-1)))
      (Dg : LimitRowSpacetimeMapsAlong'' (h.limitRow Y hent) φ R C M (-1) hI hIn hcompat id)
      (c : R.flow.RegularChart) (a b : ℝ) (hab : a ≤ b) (hsub : Icc a b ⊆ interior c.times),
    Icc a b ⊆ Ioo (-1) 0 → ∀ i j,
      ContMDiffOn ((𝓡 c.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun x : c.Carrier × ℝ => centredPoleCoords B y (fun i => (z i).time) p (φ i) j
          ((h.limitRow Y hent (φ i)).T + x.2) (Dg.map i (stChartWindowPoint c hab hsub x)))
        ((univ ×ˢ Ioo a b) ∩ stChartWindowPoint c hab hsub ⁻¹' Dg.domain i)

variable (E) in
/-- **Child (a2): uniform jet bounds of the pulled-back coordinates** (Bamler III around lines
7125–7140, `Lem_splitting_map_HE_control_beyond`, `Lem_conv_P_star`; Bamler II Theorem 9.31).
In the setting of child (a1), in every product chart `ch × id` of `c.Carrier × ℝ` and on every
compact `K ⊆ ch.target × (a, b)`, each jet of
`(x₁, s) ↦ Bᵢ(yᵢ - yᵢ(pᵢ, zᵢ))_j(Tᵢ + s, Dg.map i (c(ch⁻¹ x₁, π s)))` is eventually bounded
uniformly in `i`, along the whole sequence.

*Why true (route).* `c(ch⁻¹ × π)(K)` is a compact subset of `ℛ*`, eventually inside `U_i`, and
its image points converge within `C` along the whole sequence (`Dg.point_tendsto`), so their
`P*`-distance to the base point `(pᵢ, zᵢ + 1/2)` of the rows stays bounded (the conjugate kernels
converge in `W₁`). `Lem_splitting_map_HE_control_beyond` bounds the normalized strong splitting
coordinates by `C(1 + d_{P*})` there: a uniform `C⁰` bound on a compact neighbourhood. The pulled
back coordinates solve the heat equation of `Dg.map i^* g` with the drift of `Dg.map i^* ∂_t`;
the coefficients converge in `C^∞` (`Dg.joint_metric`, `Dg.time_vector`), so interior parabolic
(Schauder) estimates bound every jet on `K`. Size: beyond 400 lines; next split: (a2-i) the `C⁰`
bound (HE control plus `P*`-distance), (a2-ii) interior parabolic estimates in product charts.

*Refute verdict.* Not vacuous (flat static rows, identity maps, linear `y`: constant jets).
Junk: the jets are read on `K ⊆ ch.target × (a, b)` where, eventually, the function is smooth on
a neighbourhood (child (a1)), so `iteratedFDeriv` is not a junk zero; `π s = s` on `(a, b)`.
Subsequence: along the whole sequence, which needs bounds on `P*`-distances to the base point,
not the centre convergence `hconv` (only along `κ`), and these hold along the whole sequence.
Quantifiers: `Cb` depends on `j, ch, K, r` and the data, not on `i` or `x`. -/
def CentredChartFamilyJetBoundStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C → ∀ M : ℕ,
    Setting (limitRowWindow (h.limitRow Y hent) φ R M (-1))
      (limitRowWindowCorrespondence (h.limitRow Y hent) φ R C M (-1)) (∅ ∩ Ioo (-1) 0)
      (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow (h.limitRow Y hent) φ R M (-1) o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow (h.limitRow Y hent) φ R M (-1) o).times.Nontrivial)
      (hcompat : RegularPartsCompatible (limitRowWindow (h.limitRow Y hent) φ R M (-1)))
      (Dg : LimitRowSpacetimeMapsAlong'' (h.limitRow Y hent) φ R C M (-1) hI hIn hcompat id)
      (c : R.flow.RegularChart) (a b : ℝ) (hab : a ≤ b) (hsub : Icc a b ⊆ interior c.times),
    Icc a b ⊆ Ioo (-1) 0 →
    ∀ j, ∀ ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    ∀ K : Set (EuclideanSpace ℝ (Fin c.dim) × ℝ), IsCompact K → K ⊆ ch.target ×ˢ Ioo a b →
    ∀ r : ℕ, ∃ Cb : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ r (fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
        centredPoleCoords B y (fun i => (z i).time) p (φ i) j
          ((h.limitRow Y hent (φ i)).T + x.2)
          (Dg.map i (stChartWindowPoint c hab hsub (ch.symm x.1, x.2)))) x‖ ≤ Cb

/-- **Child (a1), proved.** Near a domain point `x`, in the chart `c' = chartAt x.1`, the map
`Dg.map i (c(q, π s))` agrees with `lrstRead (Dg.map i) _ c c' (s, c' q)`, smooth by
`Dg.joint_smooth`; the row coordinates are smooth at the interior row time
(`CentredPastRows.smooth`), and the normalization is affine. -/
theorem centredChartFamilyCoordSmooth : CentredChartFamilyCoordSmoothStatement.{u} E := by
  intro _ _ A X e y w T₀ L z p B δ D h Y hent φ R C _ M _ hI hIn hcompat Dg c a b hab hsub hwin
    i j
  rintro x ⟨⟨-, hxab⟩, hxD⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  set c' := chartAt (EuclideanSpace ℝ (Fin c.dim)) x.1 with hc'def
  have hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier := chart_mem_atlas _ x.1
  have hjs := Dg.joint_smooth c i c' hc'
  have hcont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
      stChartWindowPoint c hab hsub (c'.symm q.2, q.1)) (Ioo a b ×ˢ c'.target) :=
    (continuous_stChartWindowPoint c hab hsub).comp_continuousOn
      ((c'.continuousOn_symm.comp continuous_snd.continuousOn fun q hq => hq.2).prodMk
        continuous_fst.continuousOn)
  have hWopen := hcont.isOpen_inter_preimage (isOpen_Ioo.prod c'.open_target) (Dg.domain_open i)
  have hWsub : (Ioo a b ×ˢ c'.target) ∩ (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
      stChartWindowPoint c hab hsub (c'.symm q.2, q.1)) ⁻¹' Dg.domain i ⊆
      lrstChartRegion₀ c c' (Dg.domain i) := by
    rintro q ⟨⟨hq1, hq2⟩, hq3⟩
    refine ⟨hsub (Ioo_subset_Icc_self hq1), hq2, fun hq => ?_⟩
    have hτ : stChartWindowTime c hab hsub q.1 = ⟨q.1, hq⟩ :=
      Subtype.ext (stChartWindowTime_coe_of_mem c hab hsub (Ioo_subset_Icc_self hq1))
    change c.toSpaceTime (c'.symm q.2, stChartWindowTime c hab hsub q.1) ∈ Dg.domain i at hq3
    rwa [hτ] at hq3
  have hq₀ : (x.2, c' x.1) ∈ (Ioo a b ×ˢ c'.target) ∩
      (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
        stChartWindowPoint c hab hsub (c'.symm q.2, q.1)) ⁻¹' Dg.domain i := by
    refine ⟨⟨hxab, mem_chart_target _ _⟩, ?_⟩
    change stChartWindowPoint c hab hsub (c'.symm (c' x.1), x.2) ∈ Dg.domain i
    rw [c'.left_inv (mem_chart_source _ x.1)]
    exact hxD
  have hread := (hjs.mono hWsub).contMDiffAt (hWopen.mem_nhds hq₀)
  have hc's : ContMDiffAt (𝓡 c.dim) (𝓡 c.dim) ∞ c' x.1 :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')
      (mem_chart_source _ x.1)
  have hψ : ContMDiffAt ((𝓡 c.dim).prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) ∞
      (fun y' : c.Carrier × ℝ => (y'.2, c' y'.1)) x :=
    contMDiffAt_snd.prodMk_space (hc's.comp x contMDiffAt_fst)
  have hΦ : ContMDiffAt ((𝓡 c.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞
      (fun y' : c.Carrier × ℝ => Dg.map i (stChartWindowPoint c hab hsub y')) x := by
    refine (hread.comp x hψ).congr_of_eventuallyEq ?_
    filter_upwards [(c'.open_source.prod isOpen_Ioo).mem_nhds
      (show x ∈ c'.source ×ˢ Ioo a b from ⟨mem_chart_source _ x.1, hxab⟩)] with y' hy'
    have hyt : y'.2 ∈ c.times := interior_subset (hsub (Ioo_subset_Icc_self hy'.2))
    have hτ : stChartWindowTime c hab hsub y'.2 = ⟨y'.2, hyt⟩ :=
      Subtype.ext (stChartWindowTime_coe_of_mem c hab hsub (Ioo_subset_Icc_self hy'.2))
    simp only [Function.comp_apply, lrstRead, lrstSliceRead, hyt, ↓reduceDIte,
      c'.left_inv hy'.1, stChartWindowPoint, hτ]
  have hxw := hwin (Ioo_subset_Icc_self hxab)
  have hst := h.start_add (φ i)
  have hyl : ∀ l, ContMDiffAt ((𝓡 c.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun y' : c.Carrier × ℝ => y (φ i) l ((z (φ i)).time + 1 / 2 + y'.2)
        (Dg.map i (stChartWindowPoint c hab hsub y'))) x := by
    intro l
    have hmem : Icc (splittingStart (z (φ i)).time (δ (φ i)) 1) ((z (φ i)).time + 1) ×ˢ
        (univ : Set (X (φ i)).data.M) ∈
        𝓝 ((z (φ i)).time + 1 / 2 + x.2, Dg.map i (stChartWindowPoint c hab hsub x)) :=
      prod_mem_nhds (Icc_mem_nhds (by linarith [hxw.1]) (by linarith [hxw.2])) univ_mem
    have hy0 := (h.smooth (φ i) l).contMDiffAt hmem
    have htime : ContMDiffAt ((𝓡 c.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun y' : c.Carrier × ℝ => (z (φ i)).time + 1 / 2 + y'.2) x :=
      ((contDiff_const.add contDiff_id).contMDiff.contMDiffAt).comp x contMDiffAt_snd
    exact hy0.comp x (htime.prodMk hΦ)
  have hv : ContMDiffAt ((𝓡 c.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Fin 2 → ℝ) ∞
      (fun y' : c.Carrier × ℝ => fun l => y (φ i) l ((z (φ i)).time + 1 / 2 + y'.2)
        (Dg.map i (stChartWindowPoint c hab hsub y'))) x :=
    contMDiffAt_pi_space.2 hyl
  have hlin : ContDiff ℝ ∞ (fun v : Fin 2 → ℝ =>
      ∑ l, B (φ i) j l * (v l - y (φ i) l (z (φ i)).time (p (φ i)))) :=
    ContDiff.sum fun l _ => contDiff_const.mul ((contDiff_apply ℝ ℝ l).sub contDiff_const)
  exact hlin.contMDiff.contMDiffAt.comp x hv

/-! ## The assembly -/

/-- **Child (a) over children (a1) and (a2).** One family of glued maps `Dg` along the whole
sequence on the window `(-1, 0)`; the window `[-1/2 - ε, -1/2 + ε]` with `ε ≤ 1/4` inside
`interior c.times`; `F.map i (q, s) = Dg.map i (c(q, π s))`; slices from `stSliceOfMaps`; the
coordinate fields from (a1), (a2); the reach from `Dg.point_tendsto` at time `-1/2`. -/
theorem centredLimitSpaceTimeChartFamily_of_children
    (hsm : CentredChartFamilyCoordSmoothStatement.{u} E)
    (hjet : CentredChartFamilyJetBoundStatement.{u} E) :
    CentredLimitSpaceTimeChartFamilyStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ _ _ _ _ _ _ κ' hκ' c hc hci _
  have htol := h.limitRow_tolerance_tendsto Y hent
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict htol hlim (-1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (by norm_num) hlt hS
  have hcompat := hS.regularPartsCompatible'
  have hglue : LimitRowSpacetimeGlueAlongTendstoStatement.{u} E :=
    limitRowSpacetimeGlueAlongTendsto_of_core limitRowGlueMapsCoreTendsto'
      limitRowGlueFloorsWorldline
  obtain ⟨Dg⟩ := limitRowSpacetimeWholeSequence' (E := E) Y (h.limitRow Y hent) htol φ R C hlim
    (-1) N hlt hS hI hIn hcompat fun σ hσ => by
      obtain ⟨ns, hns, D', -, hpt⟩ := hglue Y (h.limitRow Y hent) htol φ R C hlim (-1) N hlt hS
        hI hIn hcompat σ hσ
      exact ⟨ns, hns, ⟨⟨D', fun x hx s hs hsm =>
        hpt x (D'.star_subset_regular hx) hx.1 s hs hsm⟩⟩⟩
  -- the window `[-1/2 - ε, -1/2 + ε]`
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hci
  have hε : 0 < min (ρ / 2) (1 / 4 : ℝ) := lt_min (by linarith) (by norm_num)
  have hε1 : min (ρ / 2) (1 / 4 : ℝ) ≤ ρ / 2 := min_le_left _ _
  have hε2 : min (ρ / 2) (1 / 4 : ℝ) ≤ 1 / 4 := min_le_right _ _
  generalize min (ρ / 2) (1 / 4 : ℝ) = ε at hε hε1 hε2
  have hab : (-1 / 2 - ε : ℝ) ≤ -1 / 2 + ε := by linarith
  have hsub : Icc (-1 / 2 - ε) (-1 / 2 + ε) ⊆ interior c.times := by
    intro t ht
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hwin : Icc (-1 / 2 - ε) (-1 / 2 + ε) ⊆ Ioo (-1 : ℝ) 0 :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hstar : ∀ (q : c.Carrier) (t : c.times), (t : ℝ) ∈ Icc (-1 / 2 - ε) (-1 / 2 + ε) →
      c.toSpaceTime (q, t) ∈ limitRowStar (h.limitRow Y hent) φ R C N (-1) hI hIn hcompat :=
    fun q t ht => mem_limitRowStar_of_regularStar (limitRowRegularStar E) htol hlim hS hI hIn
      hcompat (c.isRegularPoint (q, t)
        (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hsub ht)))) (hwin ht)
  have hGstar : ∀ x : c.Carrier × ℝ, stChartWindowPoint c hab hsub x ∈
      limitRowStar (h.limitRow Y hent) φ R C N (-1) hI hIn hcompat :=
    fun x => hstar x.1 _ (projIcc _ _ hab x.2).2
  have hGc := continuous_stChartWindowPoint c hab hsub
  refine ⟨ε, hε, hsub.trans interior_subset,
    { domain := fun i => (univ ×ˢ Ioo (-1 / 2 - ε) (-1 / 2 + ε)) ∩
        stChartWindowPoint c hab hsub ⁻¹' Dg.domain i
      domain_open := fun i => (isOpen_univ.prod isOpen_Ioo).inter
        ((Dg.domain_open i).preimage hGc)
      exhausts := fun K hK hKw => by
        have hKs : stChartWindowPoint c hab hsub '' K ⊆
            limitRowStar (h.limitRow Y hent) φ R C N (-1) hI hIn hcompat := by
          rintro _ ⟨x, -, rfl⟩
          exact hGstar x
        filter_upwards [Dg.exhausts _ (hK.image hGc) hKs] with i hi
        exact fun x hx => ⟨hKw hx, hi (mem_image_of_mem _ hx)⟩
      map := fun i x => Dg.map i (stChartWindowPoint c hab hsub x)
      slice := fun s hs => stSliceOfMaps Dg.toLimitRowSpacetimeMapsAlong' c s
        (stChartWindowTime c hab hsub s)
        (stChartWindowTime_coe_of_mem c hab hsub (Ioo_subset_Icc_self hs))
        (fun q => hstar q _ (projIcc _ _ hab s).2)
      slice_chart := fun _ _ _ _ => rfl
      coord_smooth := hsm hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim N hS hI hIn hcompat
        Dg c _ _ hab hsub hwin
      coord_bounded := hjet hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim N hS hI hIn
        hcompat Dg c _ _ hab hsub hwin }, fun q' => ?_⟩
  -- the reach at `-1/2` along `κ ∘ κ'`
  have hm : (-1 / 2 : ℝ) ∈ Icc (-1 / 2 - ε) (-1 / 2 + ε) := ⟨by linarith, by linarith⟩
  have hτ : stChartWindowTime c hab hsub (-1 / 2) = ⟨-1 / 2, hc⟩ :=
    Subtype.ext (stChartWindowTime_coe_of_mem c hab hsub hm)
  have hx := hstar q' ⟨-1 / 2, hc⟩ hm
  have hpt := Dg.point_tendsto _ hx (fun _ => -1 / 2) tendsto_const_nhds fun k => by
    refine ⟨?_, by norm_num⟩
    rw [h.limitRow_shiftStart]
    have := h.inv_ge (φ (id k))
    linarith
  have h2 := hpt.comp' (hκ.comp hκ')
  change CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -1 / 2)
    (fun n => Dg.map ((κ ∘ κ') n) (c.toSpaceTime (q', stChartWindowTime c hab hsub (-1 / 2))))
    (c.toSpaceTime (q', ⟨-1 / 2, hc⟩))
  rw [hτ]
  exact h2

/-- **Child (a) over child (a2)**, child (a1) being proved (`centredChartFamilyCoordSmooth`). -/
theorem centredLimitSpaceTimeChartFamily_of_jetBound
    (hjet : CentredChartFamilyJetBoundStatement.{u} E) :
    CentredLimitSpaceTimeChartFamilyStatement.{u} E :=
  centredLimitSpaceTimeChartFamily_of_children centredChartFamilyCoordSmooth hjet

end RicciFlow.Bamler.Structure
