/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RowBallChartTransferChildren
import RicciFlow.Bamler.Structure.LimitRowSliceEngineProved

/-! # The row-slice chart transfer over a chart child and a maps child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_tdrrm` (h), l.4862–4864,
with `Lem_tdrrm` (a), (g) and Bamler II, Theorem 9.31 (journal Theorem 9.21).

The source manifold of `SliceChartTransfer` is taken to be the carrier of one regular chart `c`
of the limit with `t` among its times, with the chart metric at time `t`; the realization in the
slice is `y ↦ c(y, t)`, and chartwise it is the identity of `c`.

* `SliceChartTransfer.ofRegularChart` (**proved**): a regular chart `c` with `t ∈ c.times`, whose
  time-`t` slice is regular and lies in `S`, together with maps from its carrier which are
  eventually locally `(1 + δ)`-Lipschitz on a compact `K` and eventually capture `B k`, gives
  `SliceChartTransfer` data of dimension `dim c`.
* `Thm1560RowSliceChartNbhdStatement` (**open child**, limit geometry, `Lem_tdrrm` (a), (g)): a
  regular chart about `q` whose time-`t` slice lies in `B(q, ρ')`, with a compact closed chart
  ball of a radius `ρ₁ > ρ` about the chart point of `q`, and whose image over a time interval
  about `t` lies in a compact subset of the regular part.
* `Thm1560RowSliceChartMapsStatement` (**open child**, Theorem 9.31): for every such chart, maps
  from its carrier to the rows that are eventually locally `(1 + δ)`-Lipschitz on the compact
  set and eventually capture the row balls `B(aₖ, ρ)`.
* `thm1560RowSliceChartTransfer_of_children` (**proved over the two children**):
  `Thm1560RowSliceChartTransferStatement`, the dimension `dim c = dim E` coming from the proved
  slice engine `limitRowSliceEngine` (Theorem 9.21 (a)).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry RicciFlow.Geometry.RicciFlowSpacetime
open RicciFlow.Bamler.Volume RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry.CheegerGromovVolume
open scoped ENNReal Topology NNReal Manifold ContDiff
universe u uE uN

namespace RicciFlow.Bamler.Structure

section Generic

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {N : ℕ → Type uN} [∀ k, TopologicalSpace (N k)] [∀ k, ChartedSpace E (N k)]
  [∀ k, IsManifold 𝓘(ℝ, E) ∞ (N k)]

/-- **Slice-chart transfer data from one regular chart.** If `c` is a regular chart of `F` with
`t ∈ c.times`, its time-`t` slice `y ↦ c(y, t)` is regular and lies in `S`, and continuous maps
`f k` from the chart carrier are eventually locally `(1 + δ)`-Lipschitz on a compact `K` for
the chart metric at time `t` and eventually capture `B k`, then there is `SliceChartTransfer`
data of dimension `dim c`: source `(c.Carrier, g'_t)`, `U` the whole carrier, realization
`y ↦ c(y, t)` (injective since `c` is an embedding), chartwise the identity of `c`. -/
theorem SliceChartTransfer.ofRegularChart {I : Set ℝ} {F : MetricFlow.{u} I} {t : ℝ}
    {S : Set F.regularPart} {h : ∀ k, SmoothRiemannianMetric 𝓘(ℝ, E) (N k)}
    {B : ∀ k, Set (N k)} (c : F.RegularChart) (ht : t ∈ c.times)
    (hreg : ∀ y, c.toSpaceTime (y, ⟨t, ht⟩) ∈ F.regularPart)
    (himage : ((↑) : F.regularPart → F.SpaceTime) ⁻¹'
      range (fun y => c.toSpaceTime (y, ⟨t, ht⟩)) ⊆ S)
    {K : Set c.Carrier} (hK : IsCompact K) (f : ∀ k, C(c.Carrier, N k))
    (hlip : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ p ∈ K, ∃ V ∈ 𝓝 p, ∀ y ∈ V, ∀ z ∈ V,
      riemannianEDistOf (h k) (f k y) (f k z) ≤
        ENNReal.ofReal (1 + δ) * riemannianEDistOf (c.metric t) y z)
    (hnest : ∀ᶠ k in atTop, B k ⊆ f k '' K) :
    Nonempty (SliceChartTransfer.{u, uE, uN, u} F t S c.dim h B) :=
  ⟨{ M := c.Carrier
     g := c.metric t
     K := K
     isCompact := hK
     U := univ
     isOpen := isOpen_univ
     subset := subset_univ K
     f := f
     lipschitz := hlip
     nest := hnest
     c := fun y => c.toSpaceTime (y, ⟨t, ht⟩)
     injOn := fun y _ z _ hyz => congrArg Prod.fst (c.injective_toSpaceTime hyz)
     regular := fun y _ => hreg y
     chart := fun y _ => ⟨c, rfl, univ, isOpen_univ, mem_univ y, subset_rfl, id,
       contMDiffOn_id, ht, fun y' _ => ⟨rfl, fun e₁ e₂ => by rw [mfderiv_id]; rfl⟩⟩
     image_subset := by rw [image_univ]; exact himage }⟩

end Generic

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child A: a regular chart about `q` inside `B(q, ρ')`** (Bamler III, `Lem_tdrrm` (a), (g)).
Under the hypotheses of `Thm1560RowSliceChartTransferStatement` there are a regular chart `c` of
the limit with `t ∈ c.times`, a time interval `[t - ε, t + ε] ⊆ c.times` over which the image of
`c` lies in a compact subset `Q` of the regular part, whose time-`t` slice lies in the slice ball
`B(q, ρ')`, and a chart point `y₀` over `q` whose closed `g'_t`-ball of some radius `ρ₁ > ρ`
lies in a compact subset `K` of the carrier.

*Why true.* By `Lem_tdrrm` (a) the limit curvature radius at `q` is `≥ θ` (from
`r_Rm(aₖ) > θ` eventually), so by `Lem_tdrrm` (g) closed slice balls `B̄(q, r)`, `r < θ/2`,
are compact in `ℛ_t` with an unscathed product neighbourhood. Fix `ρ < ρ₁ < ρ₂ < ρ'`. The
regular points of the compact `B̄(q, ρ₂)` have chart times that are neighbourhoods of `t < 0`,
so by compactness the flow box of the open `V = B(q, ρ₂)` over `[t - 2ε, t + 2ε]` is a regular
chart `c` (with `ε` small); `Q` is the image of `B̄(q, ρ₂) × [t - ε, t + ε]`, compact in `ℛ`.
Its time-`t` slice is `V ⊆ B(q, ρ')`. A point at chart distance `≤ ρ₁` from `y₀` lies at slice
distance `≤ ρ₁` from `q` (chart curves are slice curves), so the closed chart ball is closed in
the carrier and contained in the compact `B̄(q, ρ₁) ⊆ V`; take it for `K`. -/
def Thm1560RowSliceChartNbhdStatement : Prop :=
  LimitRowRegularStarStatement.{u} E →
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
      ∀ (t : ℝ), t < 0 → ∀ (θ : ℝ), 0 < θ →
      ∀ q : R.flow.regularPart, q ∈ (thm1560Spacetime R.flow hI hIn hcompat).slice t →
      ∀ a : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime, LimitRowPointConverges C q.val a →
      ∀ (ρ ρ' : ℝ), 0 < ρ → ρ ≤ θ / 4 → ρ < ρ' → ρ' ≤ θ / 2 →
        (∀ᶠ k in atTop,
          ENNReal.ofReal θ < selbrSlabRadius Z R (φ k) (a k).point.val (a k).time) →
        ∃ (c : R.flow.RegularChart) (ht : t ∈ c.times) (ε : ℝ), 0 < ε ∧
          Icc (t - ε) (t + ε) ⊆ c.times ∧
          (∃ Q : Set R.flow.SpaceTime, IsCompact Q ∧ Q ⊆ R.flow.regularPart ∧
            ∀ (y : c.Carrier) (s : c.times), (s : ℝ) ∈ Icc (t - ε) (t + ε) →
              c.toSpaceTime (y, s) ∈ Q) ∧
          ((↑) : R.flow.regularPart → R.flow.SpaceTime) ⁻¹'
              range (fun y => c.toSpaceTime (y, ⟨t, ht⟩)) ⊆
            (thm1560Spacetime R.flow hI hIn hcompat).sliceBall q ρ' ∧
          ∃ y₀ : c.Carrier, c.toSpaceTime (y₀, ⟨t, ht⟩) = q.val ∧
          ∃ ρ₁ : ℝ, ρ < ρ₁ ∧ ∃ K : Set c.Carrier, IsCompact K ∧
            {y | riemannianEDistOf (c.metric t) y₀ y ≤ ENNReal.ofReal ρ₁} ⊆ K

variable (E) in
/-- **Child B: the convergence maps on a regular chart** (Bamler II, Theorem 9.31, with
`ℛ ⊆ ℛ*`). For every regular chart `c` of the limit with `[t - ε, t + ε] ⊆ c.times` whose image
over that interval lies in a compact `Q ⊆ ℛ`, every chart point `y₀` over `q` (with row points
`aₖ → q`), every `ρ₁ > ρ` and compact `K` containing the closed `g'_t`-ball `B̄(y₀, ρ₁)`, there
are continuous maps `f k` from the carrier of `c` to the rows which are eventually locally
`(1 + δ)`-Lipschitz on `K` from `g'_t` to `g_{𝔱aₖ}`, for every `δ > 0`, and eventually capture
the row balls `B_{g_{𝔱aₖ}}(aₖ, ρ)`.

*Why true.* By `ℛ ⊆ ℛ*` and Theorem 9.31 there are time-preserving diffeomorphisms `ψₖ` from an
open exhaustion of `ℛ*` onto open sets of the rows, with `ψₖ^* gₖ → g` in `C^∞_loc`, which
eventually are defined near the compact `Q`; by Theorem 9.31 (c), `ψₖ⁻¹(aₖ) → q`, and
`𝔱aₖ → t`. Let `f k (y) = ψₖ(c(y, 𝔱aₖ))` once `𝔱aₖ ∈ [t - ε, t + ε]` (the constant `aₖ` before).
Then `f k ^* g_{𝔱aₖ} → g'_t` uniformly near `K` (smooth convergence on `Q` and continuity of
`g'` in time), giving `lipschitz` since near-minimizing `g'_t`-curves between nearby points stay
local; and a `g_{𝔱aₖ}`-curve from `aₖ` of length `< ρ` lifts under `f k` (an open embedding near
`K`, eventually) to a curve from `yₖ → y₀` of `g'_t`-length `< (1 + o(1)) ρ < ρ₁` (continuity
argument, the lift staying in `B̄(y₀, ρ₁) ⊆ K`), giving `nest`. -/
def Thm1560RowSliceChartMapsStatement : Prop :=
  LimitRowRegularStarStatement.{u} E →
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
      ∀ (t : ℝ), t < 0 →
      ∀ q : R.flow.regularPart, q ∈ (thm1560Spacetime R.flow hI hIn hcompat).slice t →
      ∀ a : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime, LimitRowPointConverges C q.val a →
      ∀ (ρ : ℝ) (c : R.flow.RegularChart) (ht : t ∈ c.times) (ε : ℝ), 0 < ε →
        Icc (t - ε) (t + ε) ⊆ c.times →
      ∀ Q : Set R.flow.SpaceTime, IsCompact Q → Q ⊆ R.flow.regularPart →
        (∀ (y : c.Carrier) (s : c.times), (s : ℝ) ∈ Icc (t - ε) (t + ε) →
          c.toSpaceTime (y, s) ∈ Q) →
      ∀ y₀ : c.Carrier, c.toSpaceTime (y₀, ⟨t, ht⟩) = q.val →
      ∀ ρ₁ : ℝ, ρ < ρ₁ → ∀ K : Set c.Carrier, IsCompact K →
        {y | riemannianEDistOf (c.metric t) y₀ y ≤ ENNReal.ofReal ρ₁} ⊆ K →
        ∃ f : ∀ k, C(c.Carrier, (Z (φ k)).M),
          (∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ p ∈ K, ∃ V ∈ 𝓝 p, ∀ y ∈ V, ∀ z ∈ V,
            riemannianEDistOf ((Z (φ k)).shiftMetric (a k).time) (f k y) (f k z) ≤
              ENNReal.ofReal (1 + δ) * riemannianEDistOf (c.metric t) y z) ∧
          ∀ᶠ k in atTop,
            riemannianBallOf ((Z (φ k)).shiftMetric (a k).time) (a k).point.val ρ ⊆ f k '' K

/-- **`Thm1560RowSliceChartTransferStatement` over the chart and maps children.** Child A gives
the chart `c`, child B the maps on its carrier, `SliceChartTransfer.ofRegularChart` the data of
dimension `dim c`, and the proved slice engine (Theorem 9.21 (a)) gives `dim c = dim E` since the
carrier is nonempty and `t < 0` is a chart time. -/
theorem thm1560RowSliceChartTransfer_of_children
    (hA : Thm1560RowSliceChartNbhdStatement.{u} E)
    (hB : Thm1560RowSliceChartMapsStatement.{u} E) :
    Thm1560RowSliceChartTransferStatement.{u} E := by
  intro hstar _ Y Z hlim φ R C hZ hI hIn hcompat t ht θ hθ q hq a ha ρ ρ' hρ hρθ hρρ' hρ' hev
  obtain ⟨c, hct, ε, hε, hIcc, ⟨Q, hQ, hQreg, hQc⟩, himage, y₀, hy₀, ρ₁, hρ₁, K, hK, hball⟩ :=
    hA hstar Y Z hlim φ R C hZ hI hIn hcompat t ht θ hθ q hq a ha ρ ρ' hρ hρθ hρρ' hρ' hev
  obtain ⟨f, hlip, hnest⟩ := hB hstar Y Z hlim φ R C hZ hI hIn hcompat t ht q hq a ha ρ c hct
    ε hε hIcc Q hQ hQreg hQc y₀ hy₀ ρ₁ hρ₁ K hK hball
  have hd : c.dim = Module.finrank ℝ E :=
    (limitRowSliceEngine (E := E) Y Z hlim φ R C hZ c t hct ht).1 ⟨y₀⟩
  have hreg : ∀ y, c.toSpaceTime (y, ⟨t, hct⟩) ∈ R.flow.regularPart := fun y =>
    hQreg (hQc y ⟨t, hct⟩ ⟨by linarith, by linarith⟩)
  have hT := SliceChartTransfer.ofRegularChart
    (B := fun k => riemannianBallOf ((Z (φ k)).shiftMetric (a k).time) (a k).point.val ρ)
    c hct hreg himage hK f hlip hnest
  rw [hd] at hT
  exact hT

end RicciFlow.Bamler.Structure
