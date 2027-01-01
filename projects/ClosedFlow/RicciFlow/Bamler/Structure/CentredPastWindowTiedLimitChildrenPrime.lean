/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastWindowTiedLimitChildren
import RicciFlow.Bamler.Structure.CentredPastTiedLinesChildrenPrime
import RicciFlow.Order.StrictMonoDiagonal

/-! # Space-time bounds for the window children of (W) and of (S2′) (b)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50 (TeX line 5331) and lines
7127–7131 (`Lem_conv_P_star`: "the maps `yᵢ` are locally uniformly bounded on
`P^*`-parabolic neighborhoods"); Bamler II, arXiv:2008.09298v2, Theorem 9.31.

**Why primed.** The local bound hypothesis of (G) `LimitRowWindowTiedCompactnessStatement`
(`CentredPastWindowTiedLimitChildren.lean`) reads `y` only along row sequences at the **fixed**
time `x'.time`. It never bounds `y` on space-time compacta, so the `C⁰` hypothesis of the
interior estimates `limitRowHeatChartGrad`/`limitRowHeatChartJet` (a bound on compact
`S ⊆ ℛ*`, at varying times) cannot be derived from it: a family that is bounded on each fixed
slice but blows up at times `tᵢ → t₀` (Tychonoff-type) is not excluded. The primed (G′)
`LimitRowWindowTiedCompactnessStatement'` reads `y` at row times `Tᵢ + sₙ` along sequences
`sₙ → x'.time` (`CentredLimitPointsConverge C κ s xs x'`), which is the space-time bound of
`Lem_conv_P_star`. The matching (B′) `CentredPastWindowCoordBoundStatement'` is the space-time
form of (B).

Proved here:

* `centredPastWindowPointwise_of_children'`, `centredPastWindowTiedLimit_of_children'`,
  `centredPastTiedLimit'_of_windowChildren'`: (W) and (S1′) over (G′), (B′), (L), (H), as the
  unprimed closers;
* `limitRowTiedSplittingLines_of_children'`: (S2′)'s leaf (b) `LimitRowTiedSplittingLinesStatement`
  over (G′) and two named children, (b-bd) `LimitRowSplittingCoordBoundStatement` (the space-time
  bound of the splitting maps) and (b-lines) `LimitRowTiedLinesOfTieStatement` (Theorem 15.50
  (v): lines of a tied limit). The splitting maps are smooth heat solutions only on
  `[Tᵢ - εᵢ⁻¹, Tᵢ - εᵢ]`, so (G′) is used on the windows `(-(m + 2), -1/(m + 2))`, and a diagonal
  (`exists_strictMono_diagonal`) over `m` gives one subsequence for all negative times;
* `centredPastTiedLines'_of_children''`: (S2′) over (a′), (G′), (b-bd), (b-lines) and (c).

No statement here takes `hCharts`, Prop 17.3, a Cor 17.2 frontier, `Unif`, `hOther`, a Nash
transfer, `prop161_frontier`, `NoncollapsedRFLimit*`, `Box210NullEvery`, `hBoot`,
`CentredPastRadiusFloor`, `WindowCurvatureBound`, `Enlarged*`, `CurvatureDecay`, or
`Thm1550Compactness/TimeInvariant/Product`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection (hessTensorAt)
open DifferentialGeometry.Geometry.Operator (gradientFun)
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] neZero_finrank_euclidean_four

/-! ## The primed children -/

variable (E) in
/-- **Child (G′): tied windowed compactness under a space-time bound, generic** (Bamler III
Theorem 15.50 (i), lines 7127–7131, with `Lem_conv_P_star`; Bamler II Theorem 9.31). As (G)
`LimitRowWindowTiedCompactnessStatement`, except that the local bound is read at row times
`Tᵢ + sₙ` along every time sequence `sₙ → t(x')` and row sequence converging within `C` to `x'`
at those times: near every regular window point the coordinates are bounded on space-time
neighbourhoods, along every subsequence.

*Route.* The glued maps `Dg` of Theorem 9.31 along the whole sequence
(`limitRowSpacetimeWholeSequence'`); the space-time bound gives, by contradiction and
Theorem 9.31(c) for moving points, the `C⁰` bound of the reads on compacta of `ℛ*`; the chart
gradient bound on the window `[Tᵢ + a, Tᵢ + b]` (as `limitRowHeatChartGrad`, with end `b`) gives
local equicontinuity; a countable dense family, a diagonal and the Cauchy argument
`exists_tendsto_of_dense_equicont` give `ξ` and `y∞`.

*Refute note.* Flat `ℝ⁴`: static flat rows, `C` the identity correspondence, `y` linear
coordinates; the space-time bound holds (coordinates of convergent points are bounded) and
`y∞` is the linear coordinate of the limit. The Tychonoff-type family (bounded on every fixed
slice, unbounded at times `tᵢ → t₀`) violates the hypothesis at the point of time `t₀` to
which the bad points accumulate (take `sₙ = tₙ`), so it is excluded. Without any bound it fails
(`yᵢ = i ℓ`). Not vacuous: the hypotheses hold for flat rows, and the tie is not vacuous at
regular points, which are reached (`LimitRowRegularReachStatement`). Smoothness and the heat
equation are asked only eventually and only on `[Tᵢ + a, Tᵢ + b]`; ties are claimed only at
times in the open window `(a, b)`. Quantifiers: `ξ`, `y∞` after `κ`; `θ` universal. -/
def LimitRowWindowTiedCompactnessStatement' (k : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y)
    (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C → ∀ a b : ℝ, a < b → b ≤ 0 →
    (∀ᶠ i in atTop, ∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (y i j)) (Icc ((Z i).T + a) ((Z i).T + b) ×ˢ univ)) →
    (∀ᶠ i in atTop, ∀ j, ∀ s ∈ Icc ((Z i).T + a) ((Z i).T + b), ∀ x,
      HasDerivWithinAt (fun s => y i j s x) (sliceLaplacian (Z i).S.base.metric s (y i j s) x)
        (Icc ((Z i).T + a) ((Z i).T + b)) s) →
    (∀ x ∈ R.flow.regularPart, (x.time : ℝ) ∈ Ioo a b → ∃ U ∈ 𝓝 x, ∃ Cb : ℝ,
      ∀ κ : ℕ → ℕ, StrictMono κ → ∀ x' ∈ U, ∀ s : ℕ → ℝ,
        Tendsto s atTop (𝓝 (x'.time : ℝ)) → ∀ xs : ∀ n, (Z (φ (κ n))).M,
        CentredLimitPointsConverge C κ s xs x' →
        ∀ᶠ n in atTop, ∀ j, |y (φ (κ n)) j ((Z (φ (κ n))).T + s n) (xs n)| ≤ Cb) →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∃ ξ : ℕ → ℕ, StrictMono ξ ∧
      ∃ yinf : Fin k → R.flow.SpaceTime → ℝ,
        ∀ θ : ℕ → ℕ, StrictMono θ → ∀ x ∈ R.flow.regularPart, (x.time : ℝ) ∈ Ioo a b →
          LimitRowPointTieAt C y (fun n => κ (ξ (θ n))) (x.time : ℝ) (fun l => yinf l x) x

variable (E) in
/-- **Child (B′): the space-time local bound of the centred coordinates** (Bamler III
`Lem_splitting_map_HE_control_beyond`, lines 6454–6488, with `Lem_conv_P_star`, line 7129). As
(B) `CentredPastWindowCoordBoundStatement`, except that the normalized coordinates are read at
row times `zᵢ + 1/2 + sₙ` along every time sequence `sₙ → t(x')` and row sequence converging
within `C` to `x'` at those times. It supplies exactly the bound hypothesis of (G′) at the
window `(a, -1/2)`.

*Route.* As (B): the strong splitting with `δᵢ → 0` bounds the coordinates by
`C(1 + d_{P*})` from the centre; the `P*`-distance of row points converging within `C` to points
of a small `P*`-ball about `x` stays bounded, also when their times converge instead of being
fixed (`P*`-balls are space-time neighbourhoods).

*Refute note.* True; `U` is chosen by the prover. Flat `ℝ⁴` (static flat rows, linear `y`)
satisfies it. Points of `U` and the times `sₙ` eventually lie in a compact subinterval of
`(-∞, -1/2)`; only eventual bounds are claimed. -/
def CentredPastWindowCoordBoundStatement' : Prop :=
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
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ x ∈ R.flow.regularPart, (x.time : ℝ) < -1 / 2 → ∃ U ∈ 𝓝 x, ∃ Cb : ℝ,
      ∀ κ : ℕ → ℕ, StrictMono κ → ∀ x' ∈ U, ∀ s : ℕ → ℝ,
        Tendsto s atTop (𝓝 (x'.time : ℝ)) → ∀ xs : ∀ n, (X (φ (κ n))).data.M,
        CentredLimitPointsConverge C κ s xs x' →
        ∀ᶠ n in atTop, ∀ j, |centredPoleCoords B y (fun i => (z i).time) p (φ (κ n)) j
          ((z (φ (κ n))).time + 1 / 2 + s n) (xs n)| ≤ Cb

/-! ## The primed closers of (W) and (S1′) -/

/-- **(W)'s pointwise half from (G′) and (B′).** As `centredPastWindowPointwise_of_children`. -/
theorem centredPastWindowPointwise_of_children'
    (hG : LimitRowWindowTiedCompactnessStatement'.{u} E 2)
    (hB : CentredPastWindowCoordBoundStatement'.{u} E) :
    CentredPastWindowPointwiseStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim a κ hκ
  by_cases ha : a < -1 / 2
  swap
  · refine ⟨id, strictMono_id, fun _ _ => 0, fun θ _ x _ hx => ?_⟩
    exact absurd (hx.1.trans hx.2) ha
  have htol := h.limitRow_tolerance_tendsto Y hent
  have hδ : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨h.tendsto, Eventually.of_forall h.pos⟩
  have hev : ∀ᶠ i in atTop, Icc ((z i).time + 1 / 2 + a) ((z i).time + 1 / 2 + -1 / 2) ⊆
      Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1) := by
    filter_upwards [(tendsto_inv_nhdsGT_zero.comp hδ).eventually_ge_atTop (-(1 / 2) - a)]
      with i hi
    simp only [Function.comp_apply] at hi
    refine Icc_subset_Icc ?_ (by linarith)
    simp only [splittingStart, one_pow, mul_one]
    linarith
  have hsh := fun i => poleShifted_linearAction_smooth_heat (X i).data.S.base.metric
    (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1)) (y i) (B i) (z i).time (p i)
    (h.smooth i) (fun j t ht x => h.heat i j t ht x)
  have hsm : ∀ᶠ i in atTop, ∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (centredPoleCoords B y (fun i => (z i).time) p i j))
      (Icc ((h.limitRow Y hent i).T + a) ((h.limitRow Y hent i).T + -1 / 2) ×ˢ univ) := by
    filter_upwards [hev] with i hi j
    exact ((hsh i).1 j).mono (prod_mono hi subset_rfl)
  have hheat : ∀ᶠ i in atTop, ∀ j, ∀ s ∈ Icc ((h.limitRow Y hent i).T + a)
      ((h.limitRow Y hent i).T + -1 / 2), ∀ x,
      HasDerivWithinAt (fun s => centredPoleCoords B y (fun i => (z i).time) p i j s x)
        (sliceLaplacian (h.limitRow Y hent i).S.base.metric s
          (centredPoleCoords B y (fun i => (z i).time) p i j s) x)
        (Icc ((h.limitRow Y hent i).T + a) ((h.limitRow Y hent i).T + -1 / 2)) s := by
    filter_upwards [hev] with i hi j s hs x
    exact ((hsh i).2 j s (hi hs) x).mono hi
  have hbd := hB hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim
  obtain ⟨ξ, hξ, yinf, ht⟩ := hG Y (h.limitRow Y hent)
    (centredPoleCoords B y (fun i => (z i).time) p) htol φ R C hlim a (-1 / 2) ha
    (by norm_num) hsm hheat (fun x hx hxw => hbd x hx hxw.2) κ hκ
  exact ⟨ξ, hξ, yinf, ht⟩

/-- **(W) over (G′), (B′), (L) and (H).** As `centredPastWindowTiedLimit_of_children`. -/
theorem centredPastWindowTiedLimit_of_children'
    (hG : LimitRowWindowTiedCompactnessStatement'.{u} E 2)
    (hB : CentredPastWindowCoordBoundStatement'.{u} E)
    (hL : CentredPastWindowLocalLimitStatement.{u} E)
    (hH : CentredPastWindowLimitHeatStatement.{u} E) :
    CentredPastWindowTiedLimitStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim a κ hκ
  obtain ⟨ξ, hξ, yinf, htie⟩ := centredPastWindowPointwise_of_children' hG hB hdim A X e y w T₀
    L z p B δ D h Y hent φ R C hlim a κ hκ
  have htie' : ∀ θ : ℕ → ℕ, StrictMono θ → ∀ x ∈ R.flow.regularPart,
      (x.time : ℝ) ∈ Ioo a (-1 / 2) →
      CentredLimitPointTieAt C (fun n => (κ ∘ ξ) (θ n)) (x.time : ℝ) (fun l => yinf l x) x :=
    htie
  have hloc := hL hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim a (κ ∘ ξ) (hκ.comp hξ)
    yinf htie'
  have hht := hH hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim a (κ ∘ ξ) (hκ.comp hξ)
    yinf htie'
  have htol := h.limitRow_tolerance_tendsto Y hent
  have hP := centredLimitPastSplitting'_of_kernelFloor (E := E) centredBaseKernelFloor
  -- the identities on one nonempty chart slice of the window
  have key : ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
      s ∈ Ioo a (-1 / 2) → Nonempty c.Carrier →
      ((∀ (j l : Fin 2) (q : c.Carrier), (c.metric s).inner q
        (gradientFun (c.metric s) (fun q' => yinf j (c.toSpaceTime (q', ⟨s, hs⟩))) q)
        (gradientFun (c.metric s) (fun q' => yinf l (c.toSpaceTime (q', ⟨s, hs⟩))) q) =
          if j = l then 1 else 0) ∧
        (∀ (l : Fin 2) (q : c.Carrier),
          hessTensorAt (c.metric s) (fun q' => yinf l (c.toSpaceTime (q', ⟨s, hs⟩))) q = 0) ∧
        ∀ l : Fin 2, ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞
          (fun q' => yinf l (c.toSpaceTime (q', ⟨s, hs⟩)))) ∧
      (∀ (q : c.Carrier) (l : Fin 2), HasDerivAt (fun σ => c.chartValue (yinf l) σ q) 0 s) := by
    intro c s hs hsw hne
    have hs0 : s < 0 := by linarith [hsw.2]
    have hsi : s ∈ interior c.times := limitRow_mem_interior_times htol hlim c hs hs0 hne
    obtain ⟨q₀⟩ := hne
    have hcd : c.dim = 4 := (limitRow_chart_dim_eq htol hlim c q₀ hs hsi hs0).trans hdim
    have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) :=
      ⟨by rw [finrank_euclideanSpace_fin, hcd]; norm_num⟩
    obtain ⟨ε, hε, hsub, hsubw, Ψ, hsm, hagree, hslice⟩ := hloc c s hsi hsw
    have hsε : s ∈ Ioo (s - ε) (s + ε) := ⟨by linarith, by linarith⟩
    obtain ⟨Lc, ψ, hψ, hcl⟩ := hslice s hsε
    obtain ⟨hgr, hhe⟩ := ((hP hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim c s hs hsw.2
      hcd).2 Lc).2 ψ hψ _ hcl
    have hfun : ∀ l, (fun q' => yinf l (c.toSpaceTime (q', ⟨s, hs⟩))) = fun q' => Ψ l q' s :=
      fun l => funext fun q' => hagree s hs hsε l q'
    refine ⟨⟨fun j l q => ?_, fun l q => ?_, fun l => ?_⟩, fun q l => ?_⟩
    · rw [hfun j, hfun l]
      exact hgr j l q
    · rw [hfun l]
      exact hhe l q
    · rw [hfun l]
      exact hcl.1 l
    · have hd := hht c s ε hε hsub hsubw Ψ hsm hagree s hsε l q
      have hlap : sliceLaplacian c.metric s (fun q' => Ψ l q' s) q = 0 :=
        laplacian_eq_zero_of_hessTensorAt_eq_zero (c.metric s) (hcl.1 l) q (hhe l q)
      rw [hlap] at hd
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hsε.1 hsε.2] with σ hσ
      rw [c.chartValue_of_mem _ (hsub (Ioo_subset_Icc_self hσ))]
      exact hagree σ _ hσ l q
  refine ⟨ξ, hξ, yinf, htie, ⟨?_, ?_, ?_⟩, fun l => ?_⟩
  · intro c s hs hsw
    by_cases hne : Nonempty c.Carrier
    · exact ⟨(key c s hs hsw hne).1.1, (key c s hs hsw hne).1.2.1⟩
    · exact ⟨fun _ _ q => (hne ⟨q⟩).elim, fun _ q => (hne ⟨q⟩).elim⟩
  · intro c s hsi hsw q l
    exact (key c s (interior_subset hsi) hsw ⟨q⟩).2 q l
  · intro c s hs hsw l
    by_cases hne : Nonempty c.Carrier
    · exact (key c s hs hsw hne).1.2.2 l
    · exact fun q => (hne ⟨q⟩).elim
  · -- continuity through the open embedding of a chart at an interior time
    rintro x ⟨⟨c, hcn, ⟨q, σ⟩, hq⟩, hxw⟩
    have hσ : (σ : ℝ) = x.time := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hq
    have hσw : (σ : ℝ) ∈ Ioo a (-1 / 2) := hσ ▸ hxw
    have hσi : (σ : ℝ) ∈ interior c.times := by
      rw [mem_interior_iff_mem_nhds, hσ]
      have hRn : ∀ t : ℝ, t < 0 → R.times ∈ 𝓝 t := fun t ht => by
        rw [hlim.2.1]
        exact Iic_mem_nhds ht
      rw [nhdsWithin_eq_nhds.2 (hRn _ (by linarith [hxw.2]))] at hcn
      exact hcn
    obtain ⟨ε, hε, -, -, Ψ, hsm, hagree, -⟩ := hloc c σ hσi hσw
    have hσε : (σ : ℝ) ∈ Ioo ((σ : ℝ) - ε) ((σ : ℝ) + ε) := ⟨by linarith, by linarith⟩
    have hΨc : ContinuousAt (Function.uncurry (Ψ l)) (q, (σ : ℝ)) :=
      ((hsm l).contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
        ⟨mem_univ _, hσε⟩)).continuousAt
    have hpr : Continuous fun r : c.Carrier × c.times => (r.1, (r.2 : ℝ)) :=
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    have h1 : ContinuousAt (Function.uncurry (Ψ l) ∘
        fun r : c.Carrier × c.times => (r.1, (r.2 : ℝ))) (q, σ) :=
      hΨc.comp_of_eq hpr.continuousAt rfl
    have h2 : ContinuousAt (yinf l ∘ c.toSpaceTime) (q, σ) := by
      refine h1.congr ?_
      have hU : {r : c.Carrier × c.times | (r.2 : ℝ) ∈ Ioo ((σ : ℝ) - ε) ((σ : ℝ) + ε)} ∈
          𝓝 (q, σ) :=
        (isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd)).mem_nhds hσε
      filter_upwards [hU] with r hr
      exact (hagree r.2 r.2.2 hr l r.1).symm
    have h3 := (c.isOpenEmbedding_toSpaceTime.continuousAt_iff).1 h2
    rw [hq] at h3
    exact h3.continuousWithinAt

/-- **(S1′) over the four primed window children.** -/
theorem centredPastTiedLimit'_of_windowChildren'
    (hG : LimitRowWindowTiedCompactnessStatement'.{u} E 2)
    (hB : CentredPastWindowCoordBoundStatement'.{u} E)
    (hL : CentredPastWindowLocalLimitStatement.{u} E)
    (hH : CentredPastWindowLimitHeatStatement.{u} E) :
    CentredPastTiedLimitStatement'.{u} E :=
  centredPastTiedLimit'_of_window (centredPastWindowTiedLimit_of_children' hG hB hL hH)

/-! ## Leaf (b) of (S2′) over (G′) -/

/-- **Reindexing a within-`C` convergence along a pointwise equal subsequence**, with the
values of any row functions unchanged. -/
theorem CentredLimitPointsConverge.congr_index [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    {κ₁ κ₂ : ℕ → ℕ} (hκ : ∀ n, κ₁ n = κ₂ n) {s : ℕ → ℝ} {xs : ∀ n, (Z (φ (κ₁ n))).M}
    {q : R.flow.SpaceTime} (h : CentredLimitPointsConverge C κ₁ s xs q) :
    ∃ xs' : ∀ n, (Z (φ (κ₂ n))).M, CentredLimitPointsConverge C κ₂ s xs' q ∧
      ∀ (f : ∀ i, (Z i).M → ℝ) n, f (φ (κ₁ n)) (xs n) = f (φ (κ₂ n)) (xs' n) := by
  obtain rfl : κ₁ = κ₂ := funext hκ
  exact ⟨xs, h, fun _ _ => rfl⟩

variable (E) in
/-- **Child (b-bd): the space-time local bound of splitting maps** (Bamler III
`Lem_splitting_map_HE_control_beyond`, lines 6454–6488, and `Lem_conv_P_star`, line 7129).
Generic over limit rows carrying strong `(k, εᵢ, 1)`-splitting maps `yⁱ` at the poles,
`εᵢ → 0`, and an `𝔽`-limit `(φ, R, C)`: near every regular point `x` of negative time there are
a neighbourhood `U` and a bound `Cb` such that, along every subsequence, `yⁱ` read at row times
`Tᵢ + sₙ` on row sequences converging within `C` to a point `x' ∈ U` at times `sₙ → t(x')` is
eventually `≤ Cb`. This is the bound hypothesis of (G′) on every window `(a, b)`, `b ≤ 0`.

*Route.* HE control: by `IsStrongSplittingMap.mean` and the Gram bound, `|yⁱ| ≤ C(Y)(1 + d)` with
`d` the `P*`-distance from the pole `(pᵢ, Tᵢ)` (entropy `≥ -Y`); row points converging within `C`
to points of a small neighbourhood of `x` (at converging times) have bounded `P*`-distance.

*Refute note.* True; `Cb` depends on `x`, not on `κ`, `x'` or `s`. Without `mean` it fails
(`yⁱ + cᵢ`, `cᵢ → ∞`), but `mean` is a field of `IsStrongSplittingMap`. Flat `ℝ⁴` rows with
linear coordinates satisfy it. The times `sₙ → t(x') < 0` eventually lie in the splitting band
`[Tᵢ - εᵢ⁻¹, Tᵢ - εᵢ]`. -/
def LimitRowSplittingCoordBoundStatement (k : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y)
    (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (Z i).S.base.metric (Z i).K (Z i).T (Z i).tolerance 1
      (Z i).p (y i)) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C →
    ∀ x ∈ R.flow.regularPart, (x.time : ℝ) < 0 → ∃ U ∈ 𝓝 x, ∃ Cb : ℝ,
      ∀ κ : ℕ → ℕ, StrictMono κ → ∀ x' ∈ U, ∀ s : ℕ → ℝ,
        Tendsto s atTop (𝓝 (x'.time : ℝ)) → ∀ xs : ∀ n, (Z (φ (κ n))).M,
        CentredLimitPointsConverge C κ s xs x' →
        ∀ᶠ n in atTop, ∀ j, |y (φ (κ n)) j ((Z (φ (κ n))).T + s n) (xs n)| ≤ Cb

variable (E) in
/-- **Child (b-lines): lines of a tied limit** (Bamler III Theorem 15.50 (ii), (v), TeX lines
5331–5434, at `k = 2`, `Δ = 2`). With the binders of (b) `LimitRowTiedSplittingLinesStatement`,
let `y∞` be tied along `ζ ∘ ξ ∘ ρ`, for **every** `ρ`, at every regular point of negative time.
Then through every regular point of negative time passes a `1`-Lipschitz curve in the regular
part of its slice along which `y∞_l` increases at unit rate.

*Route.* Theorem 15.50 (i)–(iii) along a further subsequence of `ζ ∘ ξ` gives a smooth limit
`y'∞` on `ℛ_{<0}` with orthonormal gradients and vanishing Hessian; the ties along every `ρ`
pin `y∞ = y'∞` at every regular point (each is reached along a tail,
`LimitRowRegularReachStatement`; tails are among the `ρ`); the premises (iv)
`Thm1550KernelIdentityStatement` and (v) `Thm1550CompletenessStatement` give the complete
gradient lines.

*Refute note.* True as stated: the tie is asked along every strictly monotone `ρ`, tails
included, so `y∞` is pinned wherever a tail reaches, which is every regular point of negative
time. Not vacuous: flat `ℝ⁴` rows with linear splitting maps. `ℝ × T³` limits are excluded by
the splitting hypothesis. -/
def LimitRowTiedLinesOfTieStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Thm1550CompletenessStatement.{u} E 4 2 2 →
  Thm1550KernelIdentityStatement.{u} E 2 → Module.finrank ℝ E = 4 →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin 2 → ℝ → (Z i).M → ℝ),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (Z i).S.base.metric (Z i).K (Z i).T (Z i).tolerance 1
      (Z i).p (y i)) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ ζ : ℕ → ℕ, StrictMono ζ →
      ∀ ξ : ℕ → ℕ, StrictMono ξ → ∀ yinf : Fin 2 → R.flow.SpaceTime → ℝ,
        (∀ x ∈ R.flow.regularPart, (x.time : ℝ) < 0 → ∀ ρ : ℕ → ℕ, StrictMono ρ →
          ∀ xs : ∀ n, (Z (φ (ζ (ξ (ρ n))))).M,
          CentredLimitPointsConverge C (ζ ∘ ξ ∘ ρ) (fun _ => (x.time : ℝ)) xs x → ∀ a,
            Tendsto (fun n => y (φ (ζ (ξ (ρ n)))) a ((Z (φ (ζ (ξ (ρ n))))).T + x.time) (xs n))
              atTop (𝓝 (yinf a x))) →
        ∀ x ∈ R.flow.regularPart, (x.time : ℝ) < 0 → ∀ l : Fin 2,
          ∃ γ : ℝ → R.flow.Slice x.time, γ 0 = x.point ∧
            (∀ σ, (⟨x.time, γ σ⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart) ∧
            LipschitzWith 1 γ ∧ ∀ σ, yinf l ⟨x.time, γ σ⟩ = yinf l x + σ

/-- **Leaf (b) over (G′), (b-bd) and (b-lines).** The splitting maps are smooth heat solutions
on `[Tᵢ - εᵢ⁻¹, Tᵢ - εᵢ]`, which eventually contains `[Tᵢ - (m + 2), Tᵢ - (m + 2)⁻¹]`; (G′) on
the window `(-(m + 2), -(m + 2)⁻¹)` with the bound (b-bd) gives, along any subsequence, a further
one with a tied limit `yₘ`. A diagonal (`exists_strictMono_diagonal`) gives one `d` whose tail
from `m` is tied on window `m`; `y∞(x) = y_{m(x)}(x)` for a window `m(x)` containing `t(x)`; a
sequence along `ζ ∘ d ∘ ρ` is, from index `m`, one along the tail from `m`; (b-lines) gives the
lines. -/
theorem limitRowTiedSplittingLines_of_children'
    (hG : LimitRowWindowTiedCompactnessStatement'.{u} E 2)
    (hbd : LimitRowSplittingCoordBoundStatement.{u} E 2)
    (hlines : LimitRowTiedLinesOfTieStatement.{u} E) :
    LimitRowTiedSplittingLinesStatement.{u} E := by
  intro _ hComp hKer hdim Y Z y htol hsplit φ R C hlim ζ hζ
  set aw : ℕ → ℝ := fun m => -((m : ℝ) + 2) with haw
  set bw : ℕ → ℝ := fun m => -((m : ℝ) + 2)⁻¹ with hbw
  have hm2 : ∀ m : ℕ, (0 : ℝ) < (m : ℝ) + 2 := fun m => by positivity
  have hab : ∀ m, aw m < bw m := fun m => by
    have h1 : ((m : ℝ) + 2)⁻¹ < (m : ℝ) + 2 := by
      have : ((m : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [m.cast_nonneg (α := ℝ)])
      linarith [m.cast_nonneg (α := ℝ)]
    simp only [haw, hbw]
    linarith
  have hb0 : ∀ m, bw m ≤ 0 := fun m => by
    simp only [hbw, neg_nonpos]
    exact (inv_pos.2 (hm2 m)).le
  -- eventually the window lies in the splitting band
  have hev : ∀ m, ∀ᶠ i in atTop, Icc ((Z i).T + aw m) ((Z i).T + bw m) ⊆
      Icc (splittingStart (Z i).T (Z i).tolerance 1) (splittingEnd (Z i).T (Z i).tolerance 1) := by
    intro m
    filter_upwards [(tendsto_order.1 htol).2 _ (inv_pos.2 (hm2 m))] with i hi
    have hε := (Z i).tolerance_mem.1
    have h1 : (m : ℝ) + 2 < (Z i).tolerance⁻¹ := (lt_inv_comm₀ hε (hm2 m)).1 hi
    refine Icc_subset_Icc ?_ ?_
    · simp only [splittingStart, one_pow, mul_one, haw]
      linarith
    · simp only [splittingEnd, one_pow, mul_one, hbw]
      linarith
  have hsm : ∀ m, ∀ᶠ i in atTop, ∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (y i j)) (Icc ((Z i).T + aw m) ((Z i).T + bw m) ×ˢ univ) := fun m => by
    filter_upwards [hev m] with i hi j
    exact ((hsplit i).smooth j).mono (prod_mono hi subset_rfl)
  have hheat : ∀ m, ∀ᶠ i in atTop, ∀ j, ∀ s ∈ Icc ((Z i).T + aw m) ((Z i).T + bw m), ∀ x,
      HasDerivWithinAt (fun s => y i j s x) (sliceLaplacian (Z i).S.base.metric s (y i j s) x)
        (Icc ((Z i).T + aw m) ((Z i).T + bw m)) s := fun m => by
    filter_upwards [hev m] with i hi j s hs x
    exact ((hsplit i).heat j s (hi hs) x).mono hi
  -- the diagonal
  let P : ℕ → (ℕ → ℕ) → Prop := fun m f => ∃ yk : Fin 2 → R.flow.SpaceTime → ℝ,
    ∀ θ : ℕ → ℕ, StrictMono θ → ∀ x ∈ R.flow.regularPart, (x.time : ℝ) ∈ Ioo (aw m) (bw m) →
      LimitRowPointTieAt C y (fun n => ζ (f (θ n))) (x.time : ℝ) (fun l => yk l x) x
  have hstep : ∀ m (g : ℕ → ℕ), StrictMono g → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P m (g ∘ ψ) := by
    intro m g hg
    obtain ⟨ξ, hξ, yk, ht⟩ := hG Y Z y htol φ R C hlim (aw m) (bw m) (hab m) (hb0 m) (hsm m)
      (hheat m) (fun x hx hxw => hbd Y Z y htol hsplit φ R C hlim x hx
        (hxw.2.trans_le (hb0 m))) (ζ ∘ g) (hζ.comp hg)
    exact ⟨ξ, hξ, yk, fun θ hθ x hx hxw => ht θ hθ x hx hxw⟩
  have hsub : ∀ m (f : ℕ → ℕ), StrictMono f → P m f →
      ∀ ψ : ℕ → ℕ, StrictMono ψ → P m (f ∘ ψ) := by
    rintro m f - ⟨yk, ht⟩ ψ hψ
    exact ⟨yk, fun θ hθ x hx hxw => ht (ψ ∘ θ) (hψ.comp hθ) x hx hxw⟩
  obtain ⟨d, hd, hP⟩ := _root_.exists_strictMono_diagonal hstep hsub
  choose yk hyk using hP
  -- the window of a negative time
  have hwin : ∀ t : ℝ, ∃ m : ℕ, t < 0 → t ∈ Ioo (aw m) (bw m) := by
    intro t
    by_cases ht : t < 0
    · obtain ⟨m, hm⟩ := exists_nat_gt (max (-t) (-t)⁻¹)
      have h1 : -t < (m : ℝ) + 2 := by linarith [le_max_left (-t) (-t)⁻¹]
      have h2 : (-t)⁻¹ < (m : ℝ) + 2 := by linarith [le_max_right (-t) (-t)⁻¹]
      have h3 : ((m : ℝ) + 2)⁻¹ < -t := inv_lt_of_inv_lt₀ (by linarith) h2
      exact ⟨m, fun _ => ⟨by simp only [haw]; linarith, by simp only [hbw]; linarith⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose mw hmw using hwin
  set yinf : Fin 2 → R.flow.SpaceTime → ℝ := fun l x => yk (mw (x.time : ℝ)) l x with hyinf
  have htie : ∀ x ∈ R.flow.regularPart, (x.time : ℝ) < 0 → ∀ ρ : ℕ → ℕ, StrictMono ρ →
      ∀ xs : ∀ n, (Z (φ (ζ (d (ρ n))))).M,
      CentredLimitPointsConverge C (ζ ∘ d ∘ ρ) (fun _ => (x.time : ℝ)) xs x → ∀ a,
        Tendsto (fun n => y (φ (ζ (d (ρ n)))) a ((Z (φ (ζ (d (ρ n))))).T + x.time) (xs n))
          atTop (𝓝 (yinf a x)) := by
    intro x hx hx0 ρ hρ xs hc a
    obtain ⟨m, hm⟩ : ∃ m, m = mw (x.time : ℝ) := ⟨_, rfl⟩
    have hmx : (x.time : ℝ) ∈ Ioo (aw m) (bw m) := hm ▸ hmw _ hx0
    have hsh : StrictMono fun n : ℕ => n + m := fun _ _ h => Nat.add_lt_add_right h m
    have hc' := hc.comp hsh
    have hge : ∀ n, m ≤ ρ (n + m) := fun n =>
      (Nat.le_add_left m n).trans (hρ.id_le (n + m))
    set θ : ℕ → ℕ := fun n => ρ (n + m) - m with hθ
    have hθm : StrictMono θ := fun i j hij => by
      simp only [hθ]
      exact Nat.sub_lt_sub_right (hge i) (hρ (Nat.add_lt_add_right hij m))
    have heq : ∀ n, ((ζ ∘ d ∘ ρ) ∘ fun n => n + m) n = ζ ((fun j => d (j + m)) (θ n)) :=
      fun n => by simp only [Function.comp_apply, hθ, Nat.sub_add_cancel (hge n)]
    obtain ⟨xs', hc'', hf⟩ := hc'.congr_index heq
    have ht := hyk m θ hθm x hx hmx xs' hc'' a
    have ht' : Tendsto (fun n => y (φ (ζ (d (ρ (n + m))))) a
        ((Z (φ (ζ (d (ρ (n + m)))))).T + x.time) (xs (n + m))) atTop (𝓝 (yk m a x)) :=
      ht.congr fun n => (hf (fun i q => y i a ((Z i).T + x.time) q) n).symm
    have hy : yinf a x = yk m a x := by simp only [hyinf, hm]
    rw [hy]
    exact (tendsto_add_atTop_iff_nat m).1 ht'
  exact ⟨d, hd, yinf, htie,
    hlines hComp hKer hdim Y Z y htol hsplit φ R C hlim ζ hζ d hd yinf htie⟩

/-- **(S2′) over (a′), (G′), (b-bd), (b-lines) and (c).** -/
theorem centredPastTiedLines'_of_children''
    (ha' : CentredPastBaseChangeTransportStatement'.{u} E)
    (hG : LimitRowWindowTiedCompactnessStatement'.{u} E 2)
    (hbd : LimitRowSplittingCoordBoundStatement.{u} E 2)
    (hlines : LimitRowTiedLinesOfTieStatement.{u} E)
    (hc : LimitRowRegularReachStatement.{u} E) :
    CentredPastTiedLinesStatement'.{u} E :=
  centredPastTiedLines'_of_children' ha' (limitRowTiedSplittingLines_of_children' hG hbd hlines) hc

end RicciFlow.Bamler.Structure
