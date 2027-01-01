/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionChildren
import RicciFlow.Bamler.Structure.WeakBckwdsDevFinalWindowShiLipschitz

/-! # Child (a) of `Cl_x_pp_no_expansion`: a split over a past slab and a final window

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`,
lines 7240–7290; Perelman, pseudolocality (§10 of arXiv:math/0211159); Shi, JDG 30 (1989).

The frozen target is `WeakBckwdsDevNoExpansionCurvStatement`
(`WeakBckwdsDevNoExpansionChildren.lean`): for `A ≥ A₀` and far points `x'ᵢ`, `|Rm| → 0` on
`B(x'ᵢ, Tᵢ, 10) × [Tᵢ - 100, Tᵢ]` along `L`'s indices.

**Refute verdict.** Not refuted. Static flat rows: `|Rm| = 0`. A static flat cone times
`ℝⁿ⁻²` (as a model of the limit): points at `W₁`-distance `≳ A` from the pole kernel lie at
distance `≳ A` from the axis, where the cone is flat on balls of radius `≳ A sin(α/2)`,
`α = 2π e^{W∞} ≥ 2π e^{-Y}`; so `A₀` depends only on `n` and `Y`, and the sub-subsequence
argument is uniform. A shrinking cylinder is excluded by almost staticity. Rotating the
splitting maps changes neither hypothesis nor conclusion. Endpoint times: the rows are regular
on `[Tᵢ - Dᵢ, Tᵢ]` with `Dᵢ → ∞`, so the window `[Tᵢ - 100, Tᵢ]` is eventually regular and no
junk curvature is read. Two points need more than `L`: the times before the slice `tᵢ` (the
time window of `L.metric_converges` is `[-η, η]` about `tᵢ`) and smallness at fixed `A`
near `Tᵢ` (pseudolocality alone gives only `|Rm| ≤ a/t + (e r)⁻²` at a scale `r ≈ A`).

**The split.**

* (a1) `WeakBckwdsDevNoExpansionCurvPastStatement` (new mathematics, the `𝔽`-limit): for
  every `σ ∈ (0, 1)`, `|Rm| → 0` on `B(x'ᵢ, Tᵢ, 10) × [Tᵢ - 100, Tᵢ - σ]`.
* (a2) `WeakBckwdsDevNoExpansionCurvBallStatement` (pseudolocality adapter): a uniform bound
  `|Rm| ≤ K` on parabolic neighbourhoods `B_{g(σ)}(z, ρ) × [Tᵢ - τ, Tᵢ]`,
  `σ ∈ [Tᵢ - τ, Tᵢ]`, about the points `z` of `B(x'ᵢ, Tᵢ, 10)`.
* proved, reused: `closedRowShiTimeLipschitz` (`WeakBckwdsDevFinalWindowShiLipschitz.lean`),
  Shi's estimate as a time-Lipschitz bound on `|Rm|` under the hypothesis of (a2).

`weakBckwdsDevNoExpansionCurv_of_children` takes `σ = min (τ/2) (η / (2(L+1)))`: (a1) at
level `η/2` on `[Tᵢ - 100, Tᵢ - σ]`, and on `(Tᵢ - σ, Tᵢ]` the Lipschitz bound from the slice
`Tᵢ - σ` adds at most `Lσ ≤ η/2`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

/-- **Child (a1): no curvature on the past slab** (Bamler III, lines 7186–7199 and
7258–7290). For a row-maximal cone limit `L` there is `A₀` such that, for `A ≥ A₀` and far
points `x'ᵢ`, for every `σ ∈ (0, 1)` and `η > 0`, eventually along `L`'s indices
`|Rm|(z, s) ≤ η` for `d_{Tᵢ}(x'ᵢ, z) < 10` and `s ∈ [Tᵢ - 100, Tᵢ - σ]`.

*Why true (route).* Along any subsequence take an `𝔽`-limit of the rows
(`limitRowSubseqSlabLimit`, glued maps `limitRowSpacetimeWholeSequence'`). Its regular part is
flat at negative times (`weakBckwdsDevFlatLimitCharts`, proved) and static. The source's
argument (variance `≤ 2Hₙ`, `∫ y∞² dμ ≤ 4` by Poincaré, `d_{W₁} ≥ A`) puts the limit of
`(x'ᵢ, tᵢ)` at distance `≳ A` from the axis, so for `A ≥ A₀(n, Y)` its ball of radius `20` is
Euclidean and relatively compact in `ℛ_{t*}`; by staticity so are its `∂_t`-translates over
`[-101, -σ]`, a compact set of `ℛ*`. The row region `B(x'ᵢ, Tᵢ, 10) × [Tᵢ - 100, Tᵢ - σ]` is
eventually covered by glued images of that compact set (distances at `Tᵢ` and `Tᵢ - σ` are
comparable by the curvature bound of (a2)), and `limitRowFlatImageCurvatureSmall` (proved)
gives `|Rm| → 0` there. The sub-subsequence principle
(`eventually_of_forall_strictMono_subseq`) gives all indices; `A₀` is uniform. The new
mathematics is the capture of the row region (the source's `x''∞ ∈ ℛ_{t*}` and its flat
ball), in the shape of `WeakBckwdsDevForwardSlabCaptureStatement`; the assembly is the
pattern of `weakBckwdsDevForwardSlab_pastCore`.

*Refute note.* `σ > 0` is needed: the `𝔽`-limit is regular only at negative times, and the
time-`0` slice is the pole. *Estimate.* About 350 lines: 100 for the assembly over the
proved producers, 250 for the capture (split it before proving). -/
def WeakBckwdsDevNoExpansionCurvPastStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ σ : ℝ, σ ∈ Ioo (0 : ℝ) 1 → ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ∀ s ∈ Icc ((X (L.subsequence i)).time - 100) ((X (L.subsequence i)).time - σ),
      ∀ z : (X (L.subsequence i)).data.M,
        weakBckwdsDevDist (X (L.subsequence i)) (X (L.subsequence i)).time
          (x' (L.subsequence i)) z < 10 →
        weakBckwdsDevRmNorm (X (L.subsequence i)) s z ≤ η

/-- **Child (a2): bounded curvature on parabolic neighbourhoods near the final time**
(Bamler III, lines 7280–7288; Perelman's pseudolocality). For a row-maximal cone limit `L`
there is `A₀` such that, for `A ≥ A₀` and far points `x'ᵢ`, there are `τ ∈ (0, 1)`, `ρ > 0`
and `K > 0` with, eventually along `L`'s indices, `|Rm|(q, s) ≤ K` whenever
`d_{Tᵢ}(x'ᵢ, z) < 10`, `σ, s ∈ [Tᵢ - τ, Tᵢ]` and `d_{g(σ)}(z, q) ≤ ρ`.

*Why true (route).* As in (a1), along any subsequence the row balls of radius `r = 20` about
the points of `B(x'ᵢ, Tᵢ, 10)` at a slice `Tᵢ - 2τ` (`τ` small) are eventually
`δ`-almost Euclidean with scalar curvature `≥ -1/r²` (the controlled-chart argument of
`chartsInitialGeometryGen`), and pseudolocality on the rows up to their regular final times
(`ClosedUnitRicciSource.centre_curvature_le_of_initialGeometry_end`, over the proved
`closed_pseudolocality`) bounds `|Rm| ≤ a/t + (e r)⁻²` at every centre on `(Tᵢ - 2τ, Tᵢ]`,
hence by `2a/τ + (e r)⁻²` on `[Tᵢ - τ, Tᵢ]` once `(e r)² ≥ 2τ`. The metrics are then
`e^{CKτ}`-equivalent on `[Tᵢ - τ, Tᵢ]` (`closedRowBallForward`), so `ρ = 1` keeps the
`g(σ)`-balls inside the controlled region. Static flat rows: any `K > 0`.

*Refute note.* `τ, ρ, K` come after `A` and `x'`, before `i`; the bound is not small (that is
the job of (a1) and Shi). *Estimate.* About 250 lines: the initial geometry at the slice
`Tᵢ - 2τ` (the capture of (a1) at one time) and a pseudolocality wrapper. -/
def WeakBckwdsDevNoExpansionCurvBallStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∃ τ ∈ Ioo (0 : ℝ) 1, ∃ ρ : ℝ, 0 < ρ ∧ ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in atTop,
      ∀ z : (X (L.subsequence i)).data.M,
        weakBckwdsDevDist (X (L.subsequence i)) (X (L.subsequence i)).time
          (x' (L.subsequence i)) z < 10 →
        ∀ σ ∈ Icc ((X (L.subsequence i)).time - τ) (X (L.subsequence i)).time,
        ∀ q : (X (L.subsequence i)).data.M,
          riemannianEDistOf ((X (L.subsequence i)).data.S.base.metric σ) z q ≤
            ENNReal.ofReal ρ →
          ∀ s ∈ Icc ((X (L.subsequence i)).time - τ) (X (L.subsequence i)).time,
            weakBckwdsDevRmNorm (X (L.subsequence i)) s q ≤ K

/-! ## The closure -/

/-- **`WeakBckwdsDevNoExpansionCurvStatement` over (a1), (a2) and Shi.** Take `A₀` the larger
threshold, `τ, ρ, K` from (a2), `L` from `closedRowShiTimeLipschitz` and
`σ = min (τ/2) (η / (2(L+1)))`. Before `Tᵢ - σ` use (a1) at level `η/2`; after it, the
Lipschitz bound from the slice `Tᵢ - σ` adds at most `Lσ ≤ η/2`. The window `[Tᵢ - τ, Tᵢ]` is
regular once `Dᵢ ≥ 1`. -/
theorem weakBckwdsDevNoExpansionCurv_of_children
    (hP : WeakBckwdsDevNoExpansionCurvPastStatement.{u} E)
    (hB : WeakBckwdsDevNoExpansionCurvBallStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨A₁, h₁⟩ := hP n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨A₂, h₂⟩ := hB n hdim h2n Y X D ε y U ψ hrows t ht L hL
  refine ⟨max A₁ A₂, fun A hA R x' hx' η hη => ?_⟩
  obtain ⟨τ, hτ, ρ, hρ, K, hK, hball⟩ := h₂ A ((le_max_right _ _).trans hA) R x' hx'
  obtain ⟨Lc, hLc, hlip⟩ :=
    closedRowShiTimeLipschitz (E := E) (by omega) τ ρ K hτ.1 hρ hK
  obtain ⟨σ, hσ0, hστ, hση⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ≤ τ / 2 ∧ σ ≤ η / (2 * (Lc + 1)) :=
    ⟨min (τ / 2) (η / (2 * (Lc + 1))), lt_min (by linarith [hτ.1]) (by positivity),
      min_le_left _ _, min_le_right _ _⟩
  have hσ1 : σ < 1 := lt_of_le_of_lt hστ (by linarith [hτ.2])
  have hpast := h₁ A ((le_max_left _ _).trans hA) R x' hx' σ ⟨hσ0, hσ1⟩ (η / 2)
    (by positivity)
  have hDt : Tendsto (fun i => D (L.subsequence i)) atTop atTop :=
    hrows.window_tendsto.comp L.strictMono.tendsto_atTop
  filter_upwards [hpast, hball, hDt.eventually_ge_atTop 1] with i hpi hbi hDi
  unfold WeakBckwdsDevCurvSmall
  intro s hs z hz
  change weakBckwdsDevRmNorm (X (L.subsequence i)) s z ≤ η
  rcases le_or_gt s ((X (L.subsequence i)).time - σ) with hsσ | hsσ
  · exact (hpi s ⟨hs.1, hsσ⟩ z hz).trans (by linarith)
  · have hreg : Icc ((X (L.subsequence i)).time - τ) (X (L.subsequence i)).time ⊆
        (X (L.subsequence i)).domain.regular := by
      refine (Icc_subset_Icc ?_ le_rfl).trans (hrows.regular (L.subsequence i))
      linarith [hrows.kernel_start (L.subsequence i), hτ.2]
    have h1 := hlip (X (L.subsequence i)) _ hreg z (hbi z hz) s ⟨by linarith, hs.2⟩
      ((X (L.subsequence i)).time - σ) ⟨by linarith, by linarith⟩
    have h2 := hpi ((X (L.subsequence i)).time - σ) ⟨by linarith, le_rfl⟩ z hz
    have h3 : |s - ((X (L.subsequence i)).time - σ)| ≤ σ := by
      rw [abs_le]
      constructor <;> linarith [hs.2]
    have h4 : Lc * |s - ((X (L.subsequence i)).time - σ)| ≤ η / 2 := by
      calc Lc * |s - ((X (L.subsequence i)).time - σ)| ≤ Lc * σ :=
            mul_le_mul_of_nonneg_left h3 hLc
        _ ≤ Lc * (η / (2 * (Lc + 1))) := mul_le_mul_of_nonneg_left hση hLc
        _ = Lc * η / (2 * (Lc + 1)) := by ring
        _ ≤ η / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
    linarith

end RicciFlow.Bamler.Structure
