/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550RowSliceTransferProof
import RicciFlow.Bamler.Structure.Thm1550RowTransplantRegularityProof
import RicciFlow.Bamler.Structure.LimitRowCylinderImageCaptureProof

/-! # Theorem 15.50 (iv): the two row coefficient children over chart-local children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX line 5331), proof, TeX lines 5352–5383.

The frozen children `Thm1550RowSliceGradientConvergenceStatement` and
`Thm1550RowSliceLaplacianConvergenceStatement` (`Thm1550RowSliceTransferProof.lean`) assert
convergence uniformly on a compact subset of a chart slice. Both are proved here over one
chart-local child each, by the proved compact-cover lemma `exists_open_eventually_of_isCompact`
(`LimitRowCylinderImageCaptureProof.lean`):

* `Thm1550RowSliceGradientChartLocalStatement`: every point of `supp w` has an open
  neighbourhood on which, for each `ε > 0`, the gradient pairings are eventually `ε`-close;
* `Thm1550RowSliceLaplacianChartLocalStatement`: every point of the chart carrier has an open
  neighbourhood on which, for each `ε > 0`, `|Δ_{g_j} y_j ∘ ψ_j| ≤ ε` eventually.

*Refute notes (paper check of the parents).* The convergence data suffice: `D.slice_metric` at
`p = 1` gives `C¹` convergence of the coordinate metrics `(z, v, w) ↦ g_j(dψ_j v, dψ_j w)` on
`K × B̄ × B̄` for compact `K ⊆ c'.target` (the slice lies in `ℛ_{(a,0)} ⊆ ℛ*`), and the second
clause of `Thm1550Converges` gives `C^p` convergence of `y_j ∘ ψ_j ∘ c'⁻¹` for every `p`; the
derivative norms there are of the difference, so they control the derivatives once `ψ_j` is
smooth near `c'⁻¹ K`, which holds eventually (`D.exhausts`, `D.slice_smooth`). Eventually
`ψ_j` is injective on an open `V ⊇ supp w` (`thm1550RTR_eventually_embedding`), so the
transplant `e = thm1550Transplant ψ_j (supp w) w` satisfies `e ∘ ψ_j = w` on `V`, hence
`e = w ∘ ψ_j⁻¹` near `ψ_j(supp w)`: no junk value enters.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The chart-local children -/

variable (E) in
/-- **Child (rows, chart-local): the gradient pairing converges near each point of `supp w`.**
In the setting of `Thm1550RowSliceGradientConvergenceStatement`: for every `ε > 0` and
`q₀ ∈ supp w` there is an open `O ∋ q₀` such that, eventually,
`|⟨∇e, ∇y⟩_g(ψ q) - ⟨∇y∞, ∇w⟩_{g∞_s}(q)| ≤ ε` for all `q ∈ O ∩ supp w`.

*Route.* Take `c' = chartAt q₀` and a closed chart ball `B̄ = B̄(c' q₀, r) ⊆ c'.target` with
`c'⁻¹ B̄ ⊆ V` (`thm1550RTR_eventually_embedding`); `O = c'⁻¹ B(c' q₀, r)`. Three steps:
(1) *extraction*: on `B̄`, the coefficients `G_j(z)_{ab} = g_j(dψ_j e_a, dψ_j e_b)` converge
uniformly to those of `g∞_s` (`D.slice_metric`, `p = 0`, along `ξ`), and
`d(y_j ∘ ψ_j ∘ c'⁻¹) → d(y∞ ∘ c'⁻¹)` uniformly (`Thm1550Converges`, second clause, `p = 1`,
with `ψ_j` eventually smooth near `c'⁻¹ B̄`); (2) *identity*: through the local
diffeomorphism `ψ_j ∘ c'⁻¹` (bijective differential), `⟨∇e, ∇y⟩_g(ψ q) =
(G_j^{-1})^{ab} ∂_a(w ∘ c'⁻¹) ∂_b(y_j ∘ ψ_j ∘ c'⁻¹)` at `z = c' q`, using `e ∘ ψ_j = w` near
`q`, and likewise for the limit with `ψ = id`; (3) *analysis*: the map
`(G, α, β) ↦ G^{-1}(α, β)` is continuous on `{det G ≠ 0}` and the limit data range over a
compact set there (`det G∞ > 0` on `B̄`), so uniform convergence of the inputs gives uniform
convergence of the outputs.

*Refute note.* If `supp w = ∅` the claim is vacuous. For a static row with identity maps the
error is `0`. The data used (`slice_metric`, `Converges`, the eventual embedding) are hypotheses
or fields of the binders. Verdict: true. -/
def Thm1550RowSliceGradientChartLocalStatement (k : ℕ) : Prop :=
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
      ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
        (∀ p, c.toSpaceTime (p, ⟨s, hs⟩) ∈ thm1550Reg R.flow a) →
        ∀ (l : Fin k) (w : c.Carrier → ℝ), ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ w →
          HasCompactSupport w → ∀ ε : ℝ, 0 < ε → ∀ q₀ ∈ tsupport w,
          ∃ O : Set c.Carrier, IsOpen O ∧ q₀ ∈ O ∧ ∀ᶠ j in atTop, ∀ q ∈ O, q ∈ tsupport w →
          |((Z (φ (ξ j))).S.base.metric ((Z (φ (ξ j))).T + s)).inner
                (thm1550SliceMap D (ξ j) c hs q)
                (gradientFun ((Z (φ (ξ j))).S.base.metric ((Z (φ (ξ j))).T + s))
                  (thm1550Transplant (thm1550SliceMap D (ξ j) c hs) (tsupport w) w)
                  (thm1550SliceMap D (ξ j) c hs q))
                (gradientFun ((Z (φ (ξ j))).S.base.metric ((Z (φ (ξ j))).T + s))
                  (y (φ (ξ j)) l ((Z (φ (ξ j))).T + s)) (thm1550SliceMap D (ξ j) c hs q)) -
            (c.metric s).inner q
              (gradientFun (c.metric s) (fun q => yinf l (c.toSpaceTime (q, ⟨s, hs⟩))) q)
              (gradientFun (c.metric s) w q)| ≤ ε

variable (E) in
/-- **Child (rows, chart-local): the Laplacians of the splitting maps tend to `0` near each
chart point.** In the setting of `Thm1550RowSliceLaplacianConvergenceStatement`: for every
`q₀` of the chart carrier and `ε > 0` there is an open `O ∋ q₀` such that, eventually,
`|Δ_{g_j} y_j(ψ_j q)| ≤ ε` for all `q ∈ O`.

*Route.* As for the gradient: `c' = chartAt q₀`, a closed chart ball `B̄ ⊆ c'.target` with
`c'⁻¹ B̄` inside the open set where `ψ_j` is eventually an injective local diffeomorphism
(`thm1550RTR_eventually_embedding` with `K = c'⁻¹ B̄`), `O = c'⁻¹ B(c' q₀, r)`.
(1) *extraction*: `C¹` convergence of the coefficients `G_j → G∞` (`D.slice_metric`, `p = 1`)
and `C²` convergence of `y_j ∘ ψ_j ∘ c'⁻¹ → y∞ ∘ c'⁻¹` (`Thm1550Converges`, `p = 2`) on `B̄`;
(2) *identity*: `Δ_g y(ψ q) = Δ_{ψ^* g}(y ∘ ψ)(q)` (`laplacian_comp_of_local_isometry_on`,
after transporting the model `ℝ^{dim c} ≃ E`, `dim c = dim E` by `D.dim_eq`) and the
Voss–Weyl form `|G|^{-1/2} ∂_a(|G|^{1/2} G^{ab} ∂_b ỹ)` in the chart
(`laplacian_eq_chartVossWeyl_of_contMDiffOn`); (3) *analysis*: this expression is continuous
in the `1`-jet of `G` (on `det G ≠ 0`) and the `2`-jet of `ỹ`, so it converges uniformly on
`B̄` to `Δ_{g∞} y∞ = tr ∇²y∞ = 0` (`Thm1550Hessian`).

*Refute note.* For a static row `ℝ^k × N` with `y` the coordinates and identity maps,
`Δ y = 0`. Every chart point lies in `ℛ_{(a,0)} ⊆ ℛ*` by the slice hypothesis, so the
convergence data apply near every `q₀`. Verdict: true. -/
def Thm1550RowSliceLaplacianChartLocalStatement (k : ℕ) : Prop :=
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
      Thm1550Converges D y ξ yinf → Thm1550Hessian R.flow a yinf →
      ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
        (∀ p, c.toSpaceTime (p, ⟨s, hs⟩) ∈ thm1550Reg R.flow a) →
        ∀ (l : Fin k) (q₀ : c.Carrier) (ε : ℝ), 0 < ε →
          ∃ O : Set c.Carrier, IsOpen O ∧ q₀ ∈ O ∧ ∀ᶠ j in atTop, ∀ q ∈ O,
          |sliceLaplacian (Z (φ (ξ j))).S.base.metric ((Z (φ (ξ j))).T + s)
              (y (φ (ξ j)) l ((Z (φ (ξ j))).T + s)) (thm1550SliceMap D (ξ j) c hs q)| ≤ ε

/-! ## The two coefficient children over the chart-local children -/

/-- **`Thm1550RowSliceGradientConvergenceStatement` over its chart-local child**: cover the
compact `supp w` by the neighbourhoods (`exists_open_eventually_of_isCompact`). -/
theorem thm1550RowSliceGradientConvergence_of_children {k : ℕ}
    (hloc : Thm1550RowSliceGradientChartLocalStatement.{u} E k) :
    Thm1550RowSliceGradientConvergenceStatement.{u} E k := by
  intro _ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv c s hs hpts
    l w hw hwc ε hε
  obtain ⟨V, -, hSV, hev⟩ := exists_open_eventually_of_isCompact hwc.isCompact
    fun q₀ hq₀ => hloc Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv c s
      hs hpts l w hw hwc ε hε q₀ hq₀
  filter_upwards [hev] with j hj q hq
  exact hj q (hSV hq) hq

/-- **`Thm1550RowSliceLaplacianConvergenceStatement` over its chart-local child**: cover the
compact `K` by the neighbourhoods (`exists_open_eventually_of_isCompact`). -/
theorem thm1550RowSliceLaplacianConvergence_of_children {k : ℕ}
    (hloc : Thm1550RowSliceLaplacianChartLocalStatement.{u} E k) :
    Thm1550RowSliceLaplacianConvergenceStatement.{u} E k := by
  intro _ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hhess c s hs hpts
    l K hK ε hε
  obtain ⟨V, -, hKV, hev⟩ := exists_open_eventually_of_isCompact hK
    fun q₀ _ => hloc Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hhess c
      s hs hpts l q₀ ε hε
  filter_upwards [hev] with j hj q hq
  exact hj q (hKV hq)

/-- **`Thm1550RowSliceTransferStatement` over the two chart-local children.** -/
theorem thm1550RowSliceTransfer_of_chartLocal {k : ℕ}
    (hG : Thm1550RowSliceGradientChartLocalStatement.{u} E k)
    (hL : Thm1550RowSliceLaplacianChartLocalStatement.{u} E k) :
    Thm1550RowSliceTransferStatement.{u} E k :=
  thm1550RowSliceTransfer_of_children (thm1550RowSliceGradientConvergence_of_children hG)
    (thm1550RowSliceLaplacianConvergence_of_children hL)

end RicciFlow.Bamler.Structure
