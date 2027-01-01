/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowThm1550SubseqCompactnessSplit
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingCompactness
import RicciFlow.Bamler.Structure.LimitRowGlueAssembly

/-! # (Lc-2) `LimitRowThm1550ExtractionStatement k` split: pointwise diagonal and upgrade

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX 5331–5345), proof, first paragraph (TeX 5346–5348:
"after passing to a subsequence, ... converge in `C^∞_loc`").

(Lc-2) extracts, from the uniform chart bounds `Thm1550ChartBounds D y`, along any `κ`, a further
subsequence `ρ` and `y∞` with `Thm1550Converges D y (κ ∘ ρ) y∞`. The port of the proved
`exists_coordinateLimit_of_bounds` (`LimitFromStrongSplittingCompactness`) splits into:

* (Lc-2P) `LimitRowThm1550PointwiseDiagonalStatement k`, proved as
  `limitRowThm1550PointwiseDiagonal`: one subsequence `ρ` along which the values
  `yⁱ_l(T_i + t(x), ψᵢ(x))` converge at **every** `x ∈ ℛ_{(a,0)}` (countable chart cover of
  `ℛ_{(a,0)}` + one diagonal); it uses `R.times = Iic 0` from `IsLimitRowSlabLimit`;
* (Lc-2S) `LimitRowThm1550PointwiseUpgradeStatement k`, proved as
  `limitRowThm1550PointwiseUpgrade`: pointwise convergence along any `ξ` on `ℛ_{(a,0)}` plus the
  bounds upgrade to `Thm1550Converges D y ξ y∞` (`contDiffOn_and_mapCInf_of_pointwise_bounds`,
  the Arzelà–Ascoli subsequence principle on an open set, in chart regions and on slices).

Glue: `limitRowThm1550Extraction_of_children`, with `y∞ := limUnder` of the pointwise limits;
`limitRowThm1550Extraction` proves (Lc-2). Neither child uses the tolerances, the splitting
hypothesis or the setting: both are generic analysis over the bounds predicate. No hypothesis
here is `hstar`, B1 or
`NashRowOriginalRadius*`; the draft `LimitRowSplittingCoordBoundProof` is not imported.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.SmoothFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Generic: pointwise convergence and uniform bounds on an open set -/

section Generic

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

/-- **The subsequence principle on an open set** (steps 2–4 of
`exists_coordinateLimit_of_bounds`, for one sequence on one open set `U`): eventual `C^∞` and
uniform `C^r` bounds on compacta of `U`, plus pointwise convergence on `U`, give `C^∞`
convergence on compacta of `U` to a limit that is `C^∞` on `U`. -/
theorem contDiffOn_and_mapCInf_of_pointwise_bounds {U : Set H} (hU : IsOpen U)
    (f : ℕ → H → ℝ) (g : H → ℝ)
    (hb : ∀ K : Set H, IsCompact K → K ⊆ U → ∀ r : ℕ, ∃ B : ℝ, ∀ᶠ i in atTop, ∀ z ∈ K,
      ContDiffAt ℝ ∞ (f i) z ∧ ‖iteratedFDeriv ℝ r (f i) z‖ ≤ B)
    (hpt : ∀ z ∈ U, Tendsto (fun i => f i z) atTop (𝓝 (g z))) :
    ContDiffOn ℝ ∞ g U ∧ MapCInfConvergenceOnCompacts U f g := by
  -- along any further subsequence, a `C^p`-convergent one with limit `g`
  have hstep : ∀ V : Set H, IsOpen V → ∀ S : Set H, IsCompact S → V ⊆ S → S ⊆ U →
      ∀ p : ℕ, ∀ σ : ℕ → ℕ, StrictMono σ →
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ContDiffOn ℝ (p : ℕ∞ω) g V ∧
        ∀ K : Set H, IsCompact K → K ⊆ V → MapCPConvergenceOn K p (fun k => f (σ (ρ k))) g := by
    intro V hV S hS hVS hSU p σ hσ
    have hσt : Tendsto σ atTop atTop := hσ.tendsto_atTop
    obtain ⟨B₀, hB₀⟩ := hb S hS hSU 0
    obtain ⟨ρ, G, hρ, hG, hconv⟩ := exists_local_cP_subseq hV p (fun k => f (σ k))
      (by
        filter_upwards [hσt.eventually hB₀] with k hk z hz
        exact (((hk z (hVS hz)).1).of_le (by exact_mod_cast le_top)).contDiffWithinAt)
      (fun q _ K hK hKV => by
        obtain ⟨B, hB⟩ := hb K hK (hKV.trans (hVS.trans hSU)) q
        exact ⟨B, (hσt.eventually hB).mono fun k hk z hz => (hk z hz).2⟩)
    have hGeq : ∀ z ∈ V, G z = g z := by
      intro z hz
      refine tendsto_nhds_unique (tendsto_of_mapCPConvergenceOn
        (hconv {z} isCompact_singleton (singleton_subset_iff.mpr hz)) (mem_singleton z)) ?_
      exact (hpt z (hSU (hVS hz))).comp ((hσ.comp hρ).tendsto_atTop)
    refine ⟨ρ, hρ, hG.congr fun z hz => (hGeq z hz).symm, fun K hK hKV => ?_⟩
    refine mapCPConvergenceOn_congr_nhds (hconv K hK hKV) fun x hx => ?_
    filter_upwards [hV.mem_nhds (hKV hx)] with z hz using hGeq z hz
  refine ⟨fun z hz => ?_, fun K hK hKU p => ?_⟩
  · -- smoothness of the limit near each point of `U`
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z hz
    have hcl : Metric.closedBall z (ε / 2) ⊆ U :=
      (Metric.closedBall_subset_ball (by linarith)).trans hball
    have hloc : ContDiffOn ℝ ∞ g (Metric.ball z (ε / 2)) := by
      refine contDiffOn_infty.mpr fun p => ?_
      obtain ⟨-, -, hp, -⟩ := hstep _ Metric.isOpen_ball _ (isCompact_closedBall _ _)
        Metric.ball_subset_closedBall hcl p id strictMono_id
      exact hp
    exact (hloc.contDiffAt (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self (by linarith)))).contDiffWithinAt
  · -- the contradiction argument along `f` itself
    obtain ⟨V, hV, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
    by_contra hbad
    simp only [MapCPConvergenceOn, not_forall, not_exists, not_le] at hbad
    obtain ⟨ε, hε, hfreq⟩ := hbad
    have hfr : ∃ᶠ k in atTop, ∃ r ≤ p, ∃ x ∈ K, ε < mapDerivNorm r (f k) g x := by
      refine frequently_atTop.mpr fun k0 => ?_
      obtain ⟨k, hk, r, hr, x, hx, hlt⟩ := hfreq k0
      exact ⟨k, hk, r, hr, x, hx, hlt⟩
    obtain ⟨σ, hσ, hσbad⟩ := extraction_of_frequently_atTop hfr
    obtain ⟨ρ, -, -, hconv⟩ := hstep V hV _ hVc subset_closure hVU p σ hσ
    obtain ⟨k0, hk0⟩ := hconv K hK hKV (ε / 2) (by positivity)
    obtain ⟨r, hr, x, hx, hlt⟩ := hσbad (ρ k0)
    have := hk0 k0 le_rfl r hr x hx
    linarith

end Generic

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child (Lc-2P): one diagonal subsequence with pointwise limits on all of `ℛ_{(a,0)}`**
(TeX 5346–5348, "after passing to a subsequence").

*TeX.* Uniform `C^r` bounds on compacta of `ℛ_{(a,0)}`; along any subsequence, a further
subsequence along which `yⁱ ∘ ψᵢ` converges at every point of `ℛ_{(a,0)}`.
*Why true.* Every `x ∈ ℛ_{(a,0)}` is regular, so it is `c(p, t(x))` for a regular chart `c` whose
times are a neighbourhood of `t(x)` in `R.times = (-∞, 0]` (the clause `R.times = Iic 0` of
`IsLimitRowSlabLimit`; for a co-null `R.times` with gaps this fails), hence (as `t(x) < 0`) in
`ℝ`; with
`c' = chartAt p` the point `(t(x), c' p)` lies in the open chart region
`lrstChartRegion₀ c c' (thm1550Reg R.flow a)` (`isOpen_lrstChartRegion₀`, `thm1550Reg` open), so
in a ball `B` with compact closure inside it. The chart image of `B` is an open neighbourhood of
`x` (`RegularChart.isOpenEmbedding_toSpaceTime`). `ℛ` is second countable
(`secondCountableTopology_regularPart_of_ordConnected`, `Iic 0` is ord-connected and nontrivial),
so countably many such balls cover `ℛ_{(a,0)}` (`TopologicalSpace.isOpen_iUnion_countable`, as in
`exists_countable_uniformCover`). On each ball the first clause of `Thm1550ChartBounds` (on the
compact closed ball, `r = 0, 1`) gives eventual `C¹` and `C¹` bounds along `φ ∘ κ`; one diagonal
over `Fin k ×` the countable cover
(`exists_countable_indexed_finite_order_subsequence_of_eventual_regularity`, `p = 0`, as in step 1
of `exists_coordinateLimit_of_bounds`) gives `ρ` with uniform convergence on compacta of each
ball, hence pointwise convergence at every `x`.
*Paper check.* Flat rows, linear `yⁱ`, `D.map = id`: `ρ = id`, the values are constant in `i`.
*Size.* 120–160 (cover 60–80, diagonal 40, reading `x` as a chart point 20). -/
def LimitRowThm1550PointwiseDiagonalStatement (k : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y)
    (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (a : ℝ) (M : ℕ)
    (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
    (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat),
    R.times = Iic 0 → Thm1550ChartBounds D y → ∀ κ : ℕ → ℕ, StrictMono κ →
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ∀ (l : Fin k), ∀ x ∈ thm1550Reg R.flow a, ∃ v : ℝ,
      Tendsto (fun i => y (φ (κ (ρ i))) l ((Z (φ (κ (ρ i)))).T + x.time)
        (D.map (κ (ρ i)) x)) atTop (𝓝 v)

variable (E) in
/-- **Child (Lc-2S): pointwise convergence plus uniform bounds is `C^∞_loc` convergence**
(TeX 5346–5348, Arzelà–Ascoli).

*TeX.* If `yⁱ ∘ ψᵢ → y∞` pointwise on `ℛ_{(a,0)}` and the chart reads are bounded in every `C^r`
on compacta, then `yⁱ ∘ ψᵢ → y∞` in `C^∞_loc(ℛ_{(a,0)})`, in space-time and on slices, and `y∞`
is smooth on the slices.
*Why true.* (Space-time.) `lrstChartRegion₀ c c' (thm1550Reg R.flow a)` is open
(`isOpen_lrstChartRegion₀`); for compact `K` in it take an open `V ⊇ K` with compact closure in it
(`exists_open_between_and_isCompact_closure`). On `closure V` the first clause of the bounds gives
eventual `C^∞` and `C^{p+1}` bounds along `φ ∘ ξ`, hence along every further subsequence; by
`exists_local_cP_subseq` every further subsequence has a `C^p`-convergent one on `V`, whose limit
is the read of `y∞` on `V` by the pointwise hypothesis (the read at `q` is the value at
`c(c'⁻¹ q.2, q.1) ∈ ℛ_{(a,0)}`, of time `q.1`); `mapCPConvergenceOn_congr_nhds` and the
contradiction argument of step 4 of `exists_coordinateLimit_of_bounds` give `C^p` convergence on
`K` along `ξ` itself. (Slices.) The same on `c'.target` with the second clause of the bounds;
`C^p`-limits on balls in `chartAt` targets give `C^∞` of the chart expressions of
`p ↦ y∞_l(c(p, s))`, hence `ContMDiff` (step 3 of `exists_coordinateLimit_of_bounds`).
*Paper check.* Flat rows, linear `yⁱ`, `D.map = id`, `y∞ = yⁱ`: constant sequences converge.
*Size.* 150–200 (one generic open-set lemma, ~70, used twice; smoothness 30; reads 40). -/
def LimitRowThm1550PointwiseUpgradeStatement (k : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y)
    (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (a : ℝ) (M : ℕ)
    (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
    (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat),
    Thm1550ChartBounds D y → ∀ ξ : ℕ → ℕ, StrictMono ξ →
    ∀ yinf : Fin k → R.flow.SpaceTime → ℝ,
    (∀ (l : Fin k), ∀ x ∈ thm1550Reg R.flow a,
      Tendsto (fun i => y (φ (ξ i)) l ((Z (φ (ξ i))).T + x.time) (D.map (ξ i) x)) atTop
        (𝓝 (yinf l x))) →
    Thm1550Converges D y ξ yinf

/-! ## Proof of (Lc-2S) -/

/-- `ℛ_{(a,0)}` is open in the natural topology. -/
theorem isOpen_thm1550Reg {I : Set ℝ} (F : MetricFlow.{u} I) (a : ℝ) :
    IsOpen (thm1550Reg F a) :=
  F.isOpen_regularPart.inter ((isOpen_Ioi.preimage F.continuous_time).inter
    (isOpen_Iio.preimage F.continuous_time))

/-- The chart region over an open set of space-time is open (as `isOpen_lrstChartRegion₀`). -/
theorem lc2_isOpen_lrstChartRegion₀ {I : Set ℝ} {F : MetricFlow.{u} I} (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    {S : Set F.SpaceTime} (hS : IsOpen S) : IsOpen (lrstChartRegion₀ c c' S) := by
  rcases isEmpty_or_nonempty F.SpaceTime with hE | ⟨⟨d⟩⟩
  · convert isOpen_empty
    ext q
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨h1, -, -⟩
    exact hE.elim (c.toSpaceTime (c'.symm q.2, ⟨q.1, interior_subset h1⟩))
  · have hc : ContinuousOn (lrstRead (fun x : F.SpaceTime => x) d c c')
        (interior c.times ×ˢ c'.target) :=
      (continuousOn_lrstRead_id c c' d).mono fun q hq => ⟨interior_subset hq.1, hq.2⟩
    have h := hc.isOpen_inter_preimage (isOpen_interior.prod c'.open_target) hS
    convert h using 1
    ext q
    rw [mem_lrstChartRegion₀_iff c c' d]
    simp only [mem_inter_iff, mem_prod, mem_preimage]
    tauto

/-- **(Lc-2S) proved**: `contDiffOn_and_mapCInf_of_pointwise_bounds` on each chart region and on
each chart target of a slice in `ℛ_{(a,0)}`. -/
theorem limitRowThm1550PointwiseUpgrade (k : ℕ) :
    LimitRowThm1550PointwiseUpgradeStatement.{u} E k := by
  classical
  intro _ Y Z y φ R C a M hI hIn hcompat D hB ξ hξ yinf hpt
  have hξt : Tendsto ξ atTop atTop := hξ.tendsto_atTop
  refine ⟨fun l c c' hc' => ?_, fun c s hs hsl => ?_⟩
  · refine (contDiffOn_and_mapCInf_of_pointwise_bounds
      (lc2_isOpen_lrstChartRegion₀ c c' (isOpen_thm1550Reg R.flow a)) _ _
      (fun K hK hKU r => ?_) fun q hq => ?_).2
    · obtain ⟨B, hBK⟩ := hB.1 l c c' hc' K hK hKU r
      exact ⟨B, hξt.eventually hBK⟩
    · have h : q.1 ∈ c.times := interior_subset hq.1
      have hx : Tendsto (fun i => y (φ (ξ i)) l ((Z (φ (ξ i))).T + q.1)
          (D.map (ξ i) (c.toSpaceTime (c'.symm q.2, ⟨q.1, h⟩)))) atTop
          (𝓝 (yinf l (c.toSpaceTime (c'.symm q.2, ⟨q.1, h⟩)))) := hpt l _ (hq.2.2 h)
      simpa only [lrstChartFun, lrstSliceRead, h, ↓reduceDIte] using hx
  · have hU : ∀ (l : Fin k), ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
        ContDiffOn ℝ ∞ (fun z => yinf l (c.toSpaceTime (c'.symm z, ⟨s, hs⟩))) c'.target ∧
        MapCInfConvergenceOnCompacts c'.target
          (fun i z => y (φ (ξ i)) l ((Z (φ (ξ i))).T + s)
            (D.map (ξ i) (c.toSpaceTime (c'.symm z, ⟨s, hs⟩))))
          (fun z => yinf l (c.toSpaceTime (c'.symm z, ⟨s, hs⟩))) := by
      intro l c' hc'
      refine contDiffOn_and_mapCInf_of_pointwise_bounds c'.open_target _ _
        (fun K hK hKU r => ?_) fun z _ => hpt l _ (hsl _)
      obtain ⟨B, hBK⟩ := hB.2 c s hs hsl l c' hc' K hKU hK r
      exact ⟨B, hξt.eventually hBK⟩
    refine ⟨fun l p => ?_, fun l c' hc' => (hU l c' hc').2⟩
    have hc := chart_mem_atlas (EuclideanSpace ℝ (Fin c.dim)) p
    have hat : ContMDiffAt (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞
        (fun z => yinf l (c.toSpaceTime ((chartAt (EuclideanSpace ℝ (Fin c.dim)) p).symm z,
          ⟨s, hs⟩))) (chartAt (EuclideanSpace ℝ (Fin c.dim)) p p) :=
      ((hU l _ hc).1.contDiffAt ((chartAt (EuclideanSpace ℝ (Fin c.dim)) p).open_target.mem_nhds
        (mem_chart_target _ p))).contMDiffAt
    have hch : ContMDiffAt (𝓡 c.dim) (𝓡 c.dim) ∞ (chartAt (EuclideanSpace ℝ (Fin c.dim)) p) p :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
        (mem_chart_source _ p)
    refine (hat.comp p hch).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt (EuclideanSpace ℝ (Fin c.dim)) p).open_source.mem_nhds
      (mem_chart_source _ p)] with w hw
    simp only [Function.comp_apply, (chartAt (EuclideanSpace ℝ (Fin c.dim)) p).left_inv hw]

/-! ## Proof of (Lc-2P) -/

/-- A point of `ℛ_{(a,0)}` (over `I = (-∞, 0]`) is a chart point at an interior chart time. -/
theorem lc2_exists_chart {J : Set ℝ} (hJ : J = Iic 0) {F : MetricFlow.{u} J} {a : ℝ}
    {x : F.SpaceTime} (hx : x ∈ thm1550Reg F a) : ∃ c : F.RegularChart, ∃ p : c.Carrier,
      ∃ h : (x.time : ℝ) ∈ interior c.times,
        c.toSpaceTime (p, ⟨x.time, interior_subset h⟩) = x := by
  subst hJ
  obtain ⟨c, hc, ⟨p, t⟩, hpt⟩ := hx.1
  have ht : (t : ℝ) = x.time := by rw [← hpt]; rfl
  have hN : c.times ∈ 𝓝 (x.time : ℝ) := by
    rwa [nhdsWithin_eq_nhds.mpr (Iic_mem_nhds hx.2.2)] at hc
  refine ⟨c, p, mem_interior_iff_mem_nhds.mpr hN, ?_⟩
  have e : (⟨x.time, interior_subset (mem_interior_iff_mem_nhds.mpr hN)⟩ : c.times) = t :=
    Subtype.ext ht.symm
  rw [e, hpt]

/-- **(Lc-2P) proved**: a countable cover of `ℛ_{(a,0)}` by chart images of balls with compact
closure in chart regions (second countability of `ℛ`), and one diagonal
(`exists_countable_indexed_finite_order_subsequence_of_eventual_regularity`, `p = 0`). -/
theorem limitRowThm1550PointwiseDiagonal (k : ℕ) :
    LimitRowThm1550PointwiseDiagonalStatement.{u} E k := by
  classical
  intro _ Y Z y φ R C a M hI hIn hcompat D hT hB κ hκ
  set S := thm1550Reg R.flow a with hSdef
  have hSo : IsOpen S := isOpen_thm1550Reg R.flow a
  choose c p hint hcp using fun x : S => lc2_exists_chart hT (a := a) x.2
  set c' : ∀ x : S, OpenPartialHomeomorph (c x).Carrier (EuclideanSpace ℝ (Fin (c x).dim)) :=
    fun x => chartAt _ (p x) with hc'def
  have hc' : ∀ x, c' x ∈ atlas _ (c x).Carrier := fun x => chart_mem_atlas _ (p x)
  set q : ∀ x : S, ℝ × EuclideanSpace ℝ (Fin (c x).dim) :=
    fun x => (((x : R.flow.SpaceTime).time : ℝ), c' x (p x)) with hqdef
  have hq : ∀ x, q x ∈ lrstChartRegion₀ (c x) (c' x) S := by
    intro x
    refine ⟨hint x, mem_chart_target _ (p x), fun h => ?_⟩
    have e : (c' x).symm (q x).2 = p x := (chartAt _ (p x)).left_inv (mem_chart_source _ (p x))
    rw [e]
    convert x.2 using 1
    exact hcp x
  have hreg : ∀ x : S, ∃ δ : ℝ, 0 < δ ∧
      Metric.closedBall (q x) δ ⊆ lrstChartRegion₀ (c x) (c' x) S := by
    intro x
    obtain ⟨ε, hε, hball⟩ :=
      Metric.isOpen_iff.mp (lc2_isOpen_lrstChartRegion₀ (c x) (c' x) hSo) _ (hq x)
    exact ⟨ε / 2, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hball⟩
  choose δ hδ hδR using hreg
  -- chart neighbourhoods
  set A : ∀ x : S, Set ((c x).Carrier × (c x).times) := fun x =>
    {w | w.1 ∈ (c' x).source ∧ (((w.2 : ℝ), c' x w.1) : ℝ × EuclideanSpace ℝ (Fin (c x).dim)) ∈
      Metric.ball (q x) (δ x)} with hAdef
  have hA : ∀ x : S, A x ∈ 𝓝 (p x, (⟨(x : R.flow.SpaceTime).time, interior_subset (hint x)⟩ :
      (c x).times)) := by
    intro x
    have hcont : ContinuousOn (fun w : (c x).Carrier × (c x).times =>
        (((w.2 : ℝ), c' x w.1) : ℝ × EuclideanSpace ℝ (Fin (c x).dim))) ((c' x).source ×ˢ univ) :=
      (continuous_subtype_val.comp continuous_snd).continuousOn.prodMk
        ((c' x).continuousOn.comp continuousOn_fst fun w hw => hw.1)
    have ho := hcont.isOpen_inter_preimage ((c' x).open_source.prod isOpen_univ)
      (Metric.isOpen_ball (x := q x) (ε := δ x))
    refine Filter.mem_of_superset (ho.mem_nhds ⟨⟨mem_chart_source _ (p x), mem_univ _⟩,
      Metric.mem_ball_self (hδ x)⟩) fun w hw => ⟨hw.1.1, hw.2⟩
  have hO : ∀ x : S, (c x).toSpaceTime '' A x ∈ 𝓝 (x : R.flow.SpaceTime) := by
    intro x
    have h := (c x).isOpenEmbedding_toSpaceTime.isOpenMap.image_mem_nhds (hA x)
    rwa [hcp x] at h
  have hSR : S ⊆ R.flow.regularPart := fun x hx => hx.1
  have : SecondCountableTopology R.flow.regularPart :=
    secondCountableTopology_regularPart_of_ordConnected (by rw [hT]; exact ordConnected_Iic)
      (by rw [hT]; exact ⟨-1, by norm_num, 0, by norm_num, by norm_num⟩)
  have : SecondCountableTopology S := (Topology.IsEmbedding.inclusion hSR).secondCountableTopology
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.countable_cover_nhds
    (f := fun x : S => Subtype.val ⁻¹' ((c x).toSpaceTime '' A x))
    fun x => continuous_subtype_val.continuousAt.preimage_mem_nhds (hO x)
  have : Countable T := hTc.to_subtype
  -- the reads and the diagonal
  have hκt : Tendsto κ atTop atTop := hκ.tendsto_atTop
  obtain ⟨ρ, G, hρ, hG⟩ :=
    exists_countable_indexed_finite_order_subsequence_of_eventual_regularity
      (ι := Fin k × T) (fun j => ℝ × EuclideanSpace ℝ (Fin (c j.2).dim)) (fun _ => ℝ)
      (fun j => Metric.ball (q j.2) (δ j.2)) (fun _ => Metric.isOpen_ball) (fun _ => 0)
      (fun j i q' => if h : q'.1 ∈ (c j.2).times then
          y (φ (κ i)) j.1 ((Z (φ (κ i))).T + q'.1)
            (lrstSliceRead (D.map (κ i)) (c j.2) (c' j.2) q'.1 h q'.2)
        else 0)
      (fun j => by
        obtain ⟨B, hBK⟩ := hB.1 j.1 (c j.2) (c' j.2) (hc' j.2) _ (isCompact_closedBall _ _)
          (hδR j.2) 0
        filter_upwards [hκt.eventually hBK] with i hi z hz
        exact (((hi z (Metric.ball_subset_closedBall hz)).1).of_le
          (by exact_mod_cast le_top)).contDiffWithinAt)
      (fun j r _ K hK hKU => by
        obtain ⟨B, hBK⟩ := hB.1 j.1 (c j.2) (c' j.2) (hc' j.2) K hK
          (hKU.trans (Metric.ball_subset_closedBall.trans (hδR j.2))) r
        exact ⟨B, (hκt.eventually hBK).mono fun i hi z hz => (hi z hz).2⟩)
  refine ⟨ρ, hρ, fun l x hx => ?_⟩
  have hxU : (⟨x, hx⟩ : S) ∈ ⋃ t ∈ T, Subtype.val ⁻¹' ((c t).toSpaceTime '' A t) :=
    hTU.symm ▸ mem_univ _
  obtain ⟨t, ht, ⟨w1, w2⟩, ⟨hw1, hwb⟩, hwx⟩ := mem_iUnion₂.mp hxU
  have hconv := tendsto_of_mapCPConvergenceOn ((hG (l, ⟨t, ht⟩)).2 {((w2 : ℝ), c' t w1)}
    isCompact_singleton (singleton_subset_iff.mpr hwb)) (mem_singleton _)
  refine ⟨_, hconv.congr fun i => ?_⟩
  simp only at hwx
  subst hwx
  simp only [lrstSliceRead, w2.2, ↓reduceDIte, (c' t).left_inv hw1, Subtype.coe_eta,
    RegularChart.toSpaceTime_time]

/-! ## The glue -/

/-- **(Lc-2) over (Lc-2P) and (Lc-2S)**, every `k`: the diagonal `ρ` of (Lc-2P), `y∞` the
pointwise limits (`limUnder`), and the upgrade (Lc-2S) along `κ ∘ ρ`. -/
theorem limitRowThm1550Extraction_of_children {k : ℕ}
    (hP : LimitRowThm1550PointwiseDiagonalStatement.{u} E k)
    (hS : LimitRowThm1550PointwiseUpgradeStatement.{u} E k) :
    LimitRowThm1550ExtractionStatement.{u} E k := by
  intro _ Y Z y _ _ φ R C hZ a M _ _ hI hIn hcompat D hB κ hκ
  obtain ⟨ρ, hρ, hpt⟩ := hP Y Z y φ R C a M hI hIn hcompat D hZ.2.1 hB κ hκ
  refine ⟨ρ, hρ, fun l x => limUnder atTop (fun i => y (φ (κ (ρ i))) l
    ((Z (φ (κ (ρ i)))).T + x.time) (D.map (κ (ρ i)) x)), ?_⟩
  refine hS Y Z y φ R C a M hI hIn hcompat D hB (κ ∘ ρ) (hκ.comp hρ) _ fun l x hx => ?_
  obtain ⟨v, hv⟩ := hpt l x hx
  exact tendsto_nhds_limUnder ⟨v, hv⟩

/-- **(L-c) over (Lc-1), (Lc-2P) and (Lc-2S)**, every `k`. -/
theorem limitRowThm1550SubseqCompactness_of_boundsDiagonalUpgrade {k : ℕ}
    (hB : LimitRowThm1550ChartBoundsStatement.{u} E k)
    (hP : LimitRowThm1550PointwiseDiagonalStatement.{u} E k)
    (hS : LimitRowThm1550PointwiseUpgradeStatement.{u} E k) :
    LimitRowThm1550SubseqCompactnessStatement.{u} E k :=
  limitRowThm1550SubseqCompactness_of_children hB (limitRowThm1550Extraction_of_children hP hS)

/-- **(Lc-2) proved**, every `k`. -/
theorem limitRowThm1550Extraction (k : ℕ) : LimitRowThm1550ExtractionStatement.{u} E k :=
  limitRowThm1550Extraction_of_children (limitRowThm1550PointwiseDiagonal k)
    (limitRowThm1550PointwiseUpgrade k)

/-- **(Lc-2) over the single child (Lc-2P)** ((Lc-2S) is proved). -/
theorem limitRowThm1550Extraction_of_pointwiseDiagonal {k : ℕ}
    (hP : LimitRowThm1550PointwiseDiagonalStatement.{u} E k) :
    LimitRowThm1550ExtractionStatement.{u} E k :=
  limitRowThm1550Extraction_of_children hP (limitRowThm1550PointwiseUpgrade k)

/-- **(b-lines-Gen) over (Lc-1) and (L-t1)** ((Lc-2) is proved), every `n` and `k`. -/
theorem limitRowTiedLinesOfTieGen_of_bounds_heatEquation {n k : ℕ}
    (hB : LimitRowThm1550ChartBoundsStatement.{u} E k)
    (hHeat : Thm1550LimitHeatEquationStatement.{u} E k) :
    LimitRowTiedLinesOfTieStatementGen.{u} E n k :=
  limitRowTiedLinesOfTieGen_of_boundsExtraction_heatEquation hB (limitRowThm1550Extraction k)
    hHeat

/-- **(b-lines) at `n = 4` over (Lc-1) and (L-t1)** at `k = 2` ((Lc-2) is proved). -/
theorem limitRowTiedLinesOfTie_of_bounds_heatEquation
    (hB : LimitRowThm1550ChartBoundsStatement.{u} E 2)
    (hHeat : Thm1550LimitHeatEquationStatement.{u} E 2) :
    LimitRowTiedLinesOfTieStatement.{u} E :=
  limitRowTiedLinesOfTie_of_boundsExtraction_heatEquation hB (limitRowThm1550Extraction 2) hHeat

end RicciFlow.Bamler.Structure
