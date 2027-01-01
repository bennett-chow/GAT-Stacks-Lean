/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550TimeInvariantProof

/-! # (L-t1) `Thm1550LimitHeatEquationStatement k` over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX 5331–5345; proof 5346–5348, "standard local derivative
estimates").

Fix the data of `Thm1550LimitHeatEquationStatement`, a regular chart `c`, an interior chart time
`s`, a point `p` with `c(p, s) ∈ ℛ_{(a,0)}` and a component `l`. Read everything along the curve
`σ ↦ c(p, σ)`:

* the row read `Fᵢ(σ) = yⁱ_l(Tᵢ + σ, ψᵢ(c(p, σ)))` (`thm1550RowChartRead`);
* the row Laplacian `Lᵢ(σ) = (Δ_{gᵢ(Tᵢ+σ)} yⁱ_l(Tᵢ + σ))(ψᵢ(c(p, σ)))` (`thm1550RowChartLap`);
* the limit Laplacian `L∞(σ) = Δ_{g_σ}(y∞_l ∘ c(·, σ))(p)` (`thm1550LimitChartLap`).

Children:

* (Lt1-a) `Thm1550RowHeatChartReadStatement`: on a fixed time interval around `s`, eventually
  `Fᵢ` is differentiable with `|Fᵢ' - Lᵢ| < δ` (the row heat equation `∂_t yⁱ = Δ yⁱ` read
  through `ψᵢ`, the error `dyⁱ(∂_σ Ψᵢ)` tending to `0` by `time_vector` of `D`);
* (Lt1-b) `Thm1550RowLaplacianLimitStatement`: `Lᵢ → L∞` uniformly on a fixed time interval
  around `s` (naturality of `Δ` under the local isometries `ψᵢ` of the pulled-back metrics, and
  joint `C²` convergence of functions and `C¹` convergence of metrics).

Proved here: the pointwise convergence `Fᵢ(σ) → y∞_l(c(p, σ))` near `s`
(`thm1550RowChartRead_tendsto`, the `C⁰` part of `Thm1550Converges` at the single point
`(σ, c'(p))`), and the glue `thm1550LimitHeatEquation_of_children`: uniform convergence of
derivatives gives `HasDerivAt` of the limit (`hasDerivAt_of_tendstoUniformlyOn`).

No hypothesis here is `hstar`, B1 or `NashRowOriginalRadius*`.

*Port route (alternative closure, not used here).* The `n = 4` analogue
`centredPastWindowLimitHeat_of_children` (`CentredPastWindowLimitHeatProof.lean`) proves the same
limit heat equation by `driftEqn_limit`: the moving-chart reads satisfy a drift equation
(`lrhcg_read_contDiffAt`, `lrhcg_heatDrift`, `lrhcg_metricCompact`) whose coefficients converge
(`limitRowChartCoeffTendsto`), and `regularChart_sliceLaplacian_eq_drift` identifies the limit.
Those lemmas take `LimitRowSpacetimeMapsAlong'' … id` but use neither `point_tendsto` nor
`kernel_pairs`, so a retyped copy for `LimitRowSpacetimeMaps` would give (L-t1) directly, with
the `C^∞` convergence of the reads taken from `Thm1550Converges` (after swapping `(σ, z)` to
`(z, σ)`) and joint smoothness of the limit read from the same convergence.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.SmoothFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Reads along `σ ↦ c(p, σ)` -/

section Reads

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow) (Iic (0 : ℝ))}
  {M : ℕ} {a : ℝ} {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)}

open scoped Classical in
/-- The row read `σ ↦ yⁱ_l(Tᵢ + σ, ψᵢ(c(p, σ)))` along `φ ∘ ξ`, `0` off the chart times. -/
def thm1550RowChartRead (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat) {k : ℕ}
    (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ) (ξ : ℕ → ℕ) (c : R.flow.RegularChart) (p : c.Carrier)
    (l : Fin k) (i : ℕ) : ℝ → ℝ :=
  fun σ => if h : σ ∈ c.times then
      y (φ (ξ i)) l ((Z (φ (ξ i))).T + σ) (D.map (ξ i) (c.toSpaceTime (p, ⟨σ, h⟩)))
    else 0

open scoped Classical in
/-- The row Laplacian `σ ↦ (Δ_{gᵢ(Tᵢ+σ)} yⁱ_l(Tᵢ + σ))(ψᵢ(c(p, σ)))`, `0` off the chart
times. -/
def thm1550RowChartLap (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat) {k : ℕ}
    (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ) (ξ : ℕ → ℕ) (c : R.flow.RegularChart) (p : c.Carrier)
    (l : Fin k) (i : ℕ) : ℝ → ℝ :=
  fun σ => if h : σ ∈ c.times then
      sliceLaplacian (Z (φ (ξ i))).S.base.metric ((Z (φ (ξ i))).T + σ)
        (y (φ (ξ i)) l ((Z (φ (ξ i))).T + σ)) (D.map (ξ i) (c.toSpaceTime (p, ⟨σ, h⟩)))
    else 0

end Reads

open scoped Classical in
/-- The limit Laplacian `σ ↦ Δ_{g_σ}(v ∘ c(·, σ))(p)`, `0` off the chart times. -/
def thm1550LimitChartLap {I : Set ℝ} {F : MetricFlow.{u} I} (c : F.RegularChart)
    (v : F.SpaceTime → ℝ) (p : c.Carrier) : ℝ → ℝ :=
  fun σ => if h : σ ∈ c.times then
      laplacian (LeviCivita (c.metric σ)) (c.metric σ) (fun q => v (c.toSpaceTime (q, ⟨σ, h⟩))) p
    else 0

/-! ## Children -/

variable (E) in
/-- **Child (Lt1-a): the row heat equation read along `σ ↦ c(p, σ)`.** On a fixed time
interval around `s`, for every `δ > 0`, eventually the row read `Fᵢ` is differentiable with
`|Fᵢ'(σ) - Lᵢ(σ)| < δ`.

*Why true* (TeX 5346–5348; docstring of `Thm1550TimeInvariantStatement`): pick `ε` with
`[s - ε, s + ε] ⊆ interior c.times ∩ (a, 0)`. The compact curve `c({p} × [s - ε, s + ε])` lies in
`ℛ_{(a,0)} ⊆ ℛ*` (`limitRowRegularStar`), so eventually in `domain (ξ i)` (`exhausts`), where
`Ψᵢ(σ) = ψᵢ(c(p, σ))` is smooth in `σ` (`joint_smooth`, read at `z = c'(p)`). For `i` large,
`Tᵢ + σ` lies in the open splitting band (`εᵢ → 0`), where `yⁱ` is smooth (`smooth`) and solves
`∂_t yⁱ = Δ yⁱ` (`heat`, two-sided at interior band times). The chain rule gives
`Fᵢ'(σ) = Lᵢ(σ) + dyⁱ(∂_σ Ψᵢ)`. Writing `∇yⁱ = dΨᵢ(wᵢ)` (`Ψᵢ` is eventually a local diffeo of
the slices: `dim_eq` and `slice_metric` with a nondegenerate limit), with `wᵢ` the gradient of
`Fᵢ(σ, ·)` for the pulled-back metric, bounded by the `C¹` part of `Thm1550Converges` and
`joint_metric`, the error is `lrstTimeCoord(σ, c'(p), wᵢ)`, which tends to `0` uniformly on the
compact set by `time_vector`.
*Paper check.* `k = 0`: vacuous in `l`. Flat `ℝⁿ` rows, linear `yⁱ`, `ψᵢ = id`: `Fᵢ` is
constant, `Lᵢ = 0`.
*Size.* 200–250 (chain rule through `joint_smooth`, band membership, the local-diffeo step and
the `time_vector` bound; split if longer). -/
def Thm1550RowHeatChartReadStatement (k : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (Z i).S.base.metric (Z i).K (Z i).T (Z i).tolerance 1
      (Z i).p (y i)) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat)
        (ξ : ℕ → ℕ), StrictMono ξ → ∀ yinf : Fin k → R.flow.SpaceTime → ℝ,
      Thm1550Converges D y ξ yinf →
      ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ interior c.times) (p : c.Carrier),
        c.toSpaceTime (p, ⟨s, interior_subset hs⟩) ∈ thm1550Reg R.flow a → ∀ l : Fin k,
        ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, ∀ σ ∈ Ioo (s - ε) (s + ε),
          ∃ d : ℝ, HasDerivAt (thm1550RowChartRead D y ξ c p l i) d σ ∧
            |d - thm1550RowChartLap D y ξ c p l i σ| < δ

variable (E) in
/-- **Child (Lt1-b): the row Laplacians converge to the limit Laplacian** uniformly on a fixed
time interval around `s`: `Lᵢ → L∞`.

*Why true* (TeX 5346–5348): pick `ε` as in (Lt1-a). For `i` large and `σ` near `s`, `ψᵢ` maps a
neighbourhood of `p` in the slice `c(·, σ)` diffeomorphically onto an open set of `Mᵢ`
(`injOn`, `dim_eq`, nondegenerate limit of `slice_metric`), isometrically for the pulled-back
metric `ψᵢ^* gᵢ(Tᵢ + σ)`; naturality of the Laplacian gives
`Lᵢ(σ) = Δ_{ψᵢ^* gᵢ}(Fᵢ(σ, ·))(p)`. In the chart `c'`, `Δ_h f = h^{jk}(∂_j∂_k f - Γ^m_{jk}∂_m f)`
is continuous in `(h, ∂h, ∂f, ∂²f)` at a nondegenerate `h`; `joint_metric` gives
`ψᵢ^* gᵢ → g` in `C¹` and `Thm1550Converges` gives `Fᵢ → y∞_l ∘ c` in `C²`, uniformly on the
compact set `[s - ε, s + ε] × {c'(p)}`.
*Paper check.* Flat rows, linear `yⁱ`, `ψᵢ = id`: `Lᵢ = 0 = L∞`.
*Size.* 200–250 (naturality of `laplacian` under local isometries, coordinate continuity of the
Laplacian; split along these two). -/
def Thm1550RowLaplacianLimitStatement (k : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (Z i).S.base.metric (Z i).K (Z i).T (Z i).tolerance 1
      (Z i).p (y i)) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat)
        (ξ : ℕ → ℕ), StrictMono ξ → ∀ yinf : Fin k → R.flow.SpaceTime → ℝ,
      Thm1550Converges D y ξ yinf →
      ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ interior c.times) (p : c.Carrier),
        c.toSpaceTime (p, ⟨s, interior_subset hs⟩) ∈ thm1550Reg R.flow a → ∀ l : Fin k,
        ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, ∀ σ ∈ Ioo (s - ε) (s + ε),
          |thm1550RowChartLap D y ξ c p l i σ - thm1550LimitChartLap c (yinf l) p σ| < δ

/-! ## Pointwise convergence of the row reads -/

section Pointwise

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow) (Iic (0 : ℝ))}
  {M : ℕ} {a : ℝ} {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)}

/-- **The row reads converge pointwise near `s`**: the `C⁰` part of `Thm1550Converges` at the
single chart point `(σ, c'(p))`, `c' = chartAt p`. -/
theorem thm1550RowChartRead_tendsto (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat)
    {k : ℕ} {y : ∀ i, Fin k → ℝ → (Z i).M → ℝ} {ξ : ℕ → ℕ}
    {yinf : Fin k → R.flow.SpaceTime → ℝ} (hconv : Thm1550Converges D y ξ yinf)
    (c : R.flow.RegularChart) {s : ℝ} (hs : s ∈ interior c.times) (p : c.Carrier)
    (hp : c.toSpaceTime (p, ⟨s, interior_subset hs⟩) ∈ thm1550Reg R.flow a) (l : Fin k) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ σ ∈ Ioo (s - ε) (s + ε),
      Tendsto (fun i => thm1550RowChartRead D y ξ c p l i σ) atTop
        (𝓝 (c.chartValue (yinf l) σ p)) := by
  have hsa : a < s := by
    have := hp.2.1
    simpa using this
  have hs0 : s < 0 := by
    have := hp.2.2
    simpa using this
  have hnhds : interior c.times ∩ Ioo a 0 ∈ 𝓝 s :=
    inter_mem (isOpen_interior.mem_nhds hs) (isOpen_Ioo.mem_nhds ⟨hsa, hs0⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  refine ⟨ε, hε, fun σ hσ => ?_⟩
  have hσb : σ ∈ Metric.ball s ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  obtain ⟨hσint, hσa, hσ0⟩ := hball hσb
  have hσt : σ ∈ c.times := interior_subset hσint
  set c' := chartAt (EuclideanSpace ℝ (Fin c.dim)) p with hc'
  have hleft : c'.symm (c' p) = p := c'.left_inv (mem_chart_source _ p)
  have hreg : ((σ, c' p) : ℝ × EuclideanSpace ℝ (Fin c.dim)) ∈
      lrstChartRegion₀ c c' (thm1550Reg R.flow a) := by
    refine ⟨hσint, mem_chart_target _ p, fun h => ?_⟩
    rw [hleft]
    refine ⟨⟨c, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hσint), _, rfl⟩, ?_, ?_⟩
    · simpa using hσa
    · simpa using hσ0
  have hK := hconv.1 l c c' (chart_mem_atlas _ p) {(σ, c' p)} isCompact_singleton
    (singleton_subset_iff.2 hreg) 0
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨k0, hk0⟩ := hK (δ / 2) (half_pos hδ)
  refine ⟨k0, fun i hi => ?_⟩
  have h0 := hk0 i hi 0 le_rfl (σ, c' p) (mem_singleton _)
  rw [mapDerivNorm, norm_iteratedFDeriv_zero] at h0
  rw [Real.dist_eq]
  simp only [thm1550RowChartRead, RegularChart.chartValue, lrstSliceRead, lrstChartFun, hσt,
    ↓reduceDIte, hleft, Real.norm_eq_abs] at h0 ⊢
  exact lt_of_le_of_lt h0 (half_lt_self hδ)

end Pointwise

/-! ## The glue -/

/-- **(L-t1) over (Lt1-a) and (Lt1-b).** -/
theorem thm1550LimitHeatEquation_of_children {k : ℕ}
    (hA : Thm1550RowHeatChartReadStatement.{u} E k)
    (hB : Thm1550RowLaplacianLimitStatement.{u} E k) :
    Thm1550LimitHeatEquationStatement.{u} E k := by
  intro _ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv c s hs p hp l
  obtain ⟨ε₁, hε₁, hA'⟩ := hA Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf
    hconv c s hs p hp l
  obtain ⟨ε₂, hε₂, hB'⟩ := hB Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf
    hconv c s hs p hp l
  obtain ⟨ε₃, hε₃, hC'⟩ := thm1550RowChartRead_tendsto D hconv c hs p hp l
  set ε := min ε₁ (min ε₂ ε₃) with hεdef
  have hε : 0 < ε := lt_min hε₁ (lt_min hε₂ hε₃)
  have h1 : ε ≤ ε₁ := min_le_left _ _
  have h2 : ε ≤ ε₂ := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : ε ≤ ε₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hsub : ∀ {e : ℝ}, ε ≤ e → Ioo (s - ε) (s + ε) ⊆ Ioo (s - e) (s + e) := fun he =>
    Ioo_subset_Ioo (by linarith) (by linarith)
  have hsU : s ∈ Ioo (s - ε) (s + ε) := ⟨by linarith, by linarith⟩
  have hder : ∀ᶠ i in atTop, ∀ σ : ℝ, σ ∈ Ioo (s - ε) (s + ε) →
      HasDerivAt (thm1550RowChartRead D y ξ c p l i)
        (deriv (thm1550RowChartRead D y ξ c p l i) σ) σ := by
    filter_upwards [hA' 1 one_pos] with i hi σ hσ
    obtain ⟨d, hd, -⟩ := hi σ (hsub h1 hσ)
    exact hd.differentiableAt.hasDerivAt
  have hunif : TendstoUniformlyOn (fun i σ => deriv (thm1550RowChartRead D y ξ c p l i) σ)
      (thm1550LimitChartLap c (yinf l) p) atTop (Ioo (s - ε) (s + ε)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    filter_upwards [hA' (δ / 2) (half_pos hδ), hB' (δ / 2) (half_pos hδ)] with i hiA hiB σ hσ
    obtain ⟨d, hd, hdl⟩ := hiA σ (hsub h1 hσ)
    have hl := hiB σ (hsub h2 hσ)
    simp only [Real.dist_eq]
    rw [hd.deriv]
    calc |thm1550LimitChartLap c (yinf l) p σ - d|
        ≤ |thm1550LimitChartLap c (yinf l) p σ - thm1550RowChartLap D y ξ c p l i σ| +
          |thm1550RowChartLap D y ξ c p l i σ - d| := abs_sub_le _ _ _
      _ < δ / 2 + δ / 2 := by
          rw [abs_sub_comm] at hl hdl
          exact add_lt_add hl hdl
      _ = δ := add_halves δ
  have hmain := hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hunif hder
    (fun σ hσ => hC' σ (hsub h3 hσ)) hsU
  have hlap : thm1550LimitChartLap c (yinf l) p s =
      laplacian (LeviCivita (c.metric s)) (c.metric s)
        (fun q => yinf l (c.toSpaceTime (q, ⟨s, interior_subset hs⟩))) p := by
    simp only [thm1550LimitChartLap, interior_subset hs, ↓reduceDIte]
  rw [hlap] at hmain
  exact hmain

/-! ## Corollaries -/

/-- **(L-t) over (Lt1-a) and (Lt1-b).** -/
theorem thm1550TimeInvariant_of_heatChildren {k : ℕ}
    (hA : Thm1550RowHeatChartReadStatement.{u} E k)
    (hB : Thm1550RowLaplacianLimitStatement.{u} E k) :
    Thm1550TimeInvariantStatement.{u} E k :=
  thm1550TimeInvariant_of_heatEquation (thm1550LimitHeatEquation_of_children hA hB)

/-- **(b-lines-Gen) over (L-c), (Lt1-a) and (Lt1-b)**, every `n` and `k`. -/
theorem limitRowTiedLinesOfTieGen_of_compactness_heatChildren {n k : ℕ}
    (hC : LimitRowThm1550SubseqCompactnessStatement.{u} E k)
    (hA : Thm1550RowHeatChartReadStatement.{u} E k)
    (hB : Thm1550RowLaplacianLimitStatement.{u} E k) :
    LimitRowTiedLinesOfTieStatementGen.{u} E n k :=
  limitRowTiedLinesOfTieGen_of_compactness_heatEquation hC
    (thm1550LimitHeatEquation_of_children hA hB)

/-- **(b-lines) at `n = 4` over (L-c), (Lt1-a) and (Lt1-b) at `k = 2`.** -/
theorem limitRowTiedLinesOfTie_of_compactness_heatChildren
    (hC : LimitRowThm1550SubseqCompactnessStatement.{u} E 2)
    (hA : Thm1550RowHeatChartReadStatement.{u} E 2)
    (hB : Thm1550RowLaplacianLimitStatement.{u} E 2) :
    LimitRowTiedLinesOfTieStatement.{u} E :=
  limitRowTiedLinesOfTie_of_compactness_heatEquation hC
    (thm1550LimitHeatEquation_of_children hA hB)

end RicciFlow.Bamler.Structure
