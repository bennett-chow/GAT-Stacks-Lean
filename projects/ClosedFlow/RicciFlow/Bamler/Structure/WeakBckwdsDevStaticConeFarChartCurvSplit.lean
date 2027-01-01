/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevStaticConeFarFlatSplit

/-! # (SC-a) over a far chart child and a far curvature child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7186–7199 (static split cone limit along `L`, cone angle `θ ≥ 2π e^{-Y}`), 7262–7283
(Claim `Cl_x_pp_no_expansion`, lines 7270–7277 the far limit point); Bamler II
(arXiv:2102.07055) Thm 9.31 (smooth convergence on the regular part, point clause).

`WeakBckwdsDevStaticConeFarChartCurvStatement` (SC-a) is split into

* **(SCa-C)** `WeakBckwdsDevStaticConeFarChartStatement`: (SC)'s part (a) at a general slice
  `s₀ ∈ [T - 131, t]`: far row points carry a chart `B(0, ρ) → M`, `Φ 0 = z`, that is
  `η`-controlled for every `g_s`, `s ∈ [T - 131, t]`;
* **(SCa-K)** `WeakBckwdsDevStaticConeFarImageCurvStatement`: at far row points, every chart
  `B(0, ρ) → M` centred at `z` that is `λ`-controlled for the single metric `g_{s₀}` has
  `|Rm|(g_s) ≤ ε` on its image for every `s ∈ [T - 131, t]`.

The closer `weakBckwdsDevStaticConeFarChartCurv_of_children` takes the chart of (SCa-C) at
`(η, ρ)` and feeds its control at `s₀` into (SCa-K) at `(ε, λ) = (η, η)`.

Both children rest on the same far-point step (J144 fix (2)): `zₖ → z∞ ∈ ℛ_{s₀∞}` through the
conjugate kernels `ν_{zₖ, s₀ₖ}` and the point clause of Thm 9.31, NOT from `W₁` alone, and on the
cone geometry `r(z∞) ≥ A₀ - C - C''(n)`. A fresh agent should prove that step once, as a shared
lemma, and use it for both. Neither child may use `LemWeakBckwdsPseudo` (circular).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Geometry.ModelChange
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The children -/

variable (E) in
/-- **Child (SCa-C): far controlled charts on the slab** (Bamler III, lines 7186–7199,
7262–7277; Bamler II, Thm 9.31). For a row-maximal cone limit `L`, every `C` and `η, ρ > 0`
there is `A₀` such that for every `D'`, eventually along `L`, for every slice
`s₀ ∈ [T - 131, t]` and every row point `z` with `A₀ ≤ ∫ d_{s₀}(z, ·) dν_{x, T; s₀} ≤ D'` and
`|yⱼ(s₀, z)| ≤ C`, there is a chart `Φ : B(0, ρ) → M`, `Φ 0 = z`, `η`-controlled for every
`g_s`, `s ∈ [T - 131, t]`.

*Why true.* Otherwise along a subsequence there are bad `(s₀ₖ, zₖ)`. Pass to a further
subsequence with `𝔽`-convergence on compact time intervals of `(-∞, 0)` to the static split cone
`(C(S¹_θ) × ℝⁿ⁻²) × ℝ₋`, `θ ≥ 2π e^{-Y}` (lines 7186–7199), with `s₀ₖ - Tₖ → s₀∞ ∈ [-131, -1]`.
Far-point step (J144 fix (2), lines 7270–7277): the kernels `ν_{zₖ, s₀ₖ}` have `W₁`-distance
`≤ D' + C(n)` from `ν_x` at earlier times, subconverge, and concentrate near a point
`z∞ ∈ ℛ_{s₀∞}` (variance bound); the point clause of Thm 9.31 gives `zₖ → z∞` in the
correspondence. Then `∫ d(z∞, ·) dν_{x∞; s₀∞} ≥ A₀` and `|y∞(z∞)| ≤ C` give cone radius
`r(z∞) ≥ A₀ - C - C''(n)`, so for `A₀ ≥ A₀(n, Y, C, ρ)` the ball `B(z∞, 2ρ + 1)` is Euclidean
(injectivity radius `≥ r sin(min(θ, π)/2)`) and relatively compact in `ℛ`, at all times (static
worldlines). Smooth convergence on it, uniform over `[-131, -1]` (`t - T ≤ -1`), makes
`ψₖ(exp_{wₖ}(λ ·))`, `ψₖ(wₖ) = zₖ`, `λ ∈ ((1 - η)₊, 1 + η)` (`λ = 1` for `η < 2`), an
`η`-controlled chart at all these times — contradicting badness.

*Existing pieces to adapt.* `WeakBckwdsDevWideSlabFarChartStatement` (WC2) is the same claim at
the fixed slice `T - 125` and times `T - τ`, `τ ∈ [120, 130]`; its docstring route carries over
with `s₀ₖ` varying (the far-point step replaces WC2's "`W₁` bound ⇒ `zₖ → z∞`").

*Refute note.* Static flat rows `ℝⁿ`: `A₀ = 0`, `Φ = z + λ ·`. For `η ≥ 2` the band
`[(η - 1)², (η + 1)²]` misses `1`, so the chart must be rescaled; this is why `λ` appears. -/
def WeakBckwdsDevStaticConeFarChartStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ C η : ℝ, 0 < η → ∀ ρ : ℝ, 0 < ρ → ∃ A₀ : ℝ, ∀ D' : ℝ,
    ∀ᶠ k in atTop,
    ∀ s₀ ∈ Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)),
    ∀ z : (X (L.subsequence k)).data.M,
      A₀ ≤
        (∫ w, weakBckwdsDevDist (X (L.subsequence k)) s₀ z w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint s₀)) →
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) s₀ z w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint s₀)) ≤ D' →
      (∀ j, |y (L.subsequence k) j s₀ z| ≤ C) →
      ∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (ModelChanged E (X (L.subsequence k)).data.M) ∞,
        Φ.source = Metric.ball 0 ρ ∧ Φ 0 = (z : ModelChanged E (X (L.subsequence k)).data.M) ∧
        ∀ s ∈ Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)),
          WideSlabChartControlled (X (L.subsequence k)) s η Φ

variable (E) in
/-- **Child (SCa-K): small curvature on far controlled chart images** (Bamler III, lines
7186–7199, 7262–7277; Bamler II, Thm 9.31). For a row-maximal cone limit `L`, every `C` and
`ε, λ, ρ > 0` there is `A₀` such that for every `D'`, eventually along `L`, for every slice
`s₀ ∈ [T - 131, t]` and every far row point `z` (as in (SCa-C)), every chart
`Φ : B(0, ρ) → M`, `Φ 0 = z`, that is `λ`-controlled for `g_{s₀}` has `|Rm|(g_s) ≤ ε` on
`Φ(B(0, ρ))` for every `s ∈ [T - 131, t]`.

*Why true.* (i) Containment: `Φ` is smooth on the star-shaped ball and
`g_{s₀}(dΦ v, dΦ v) ≤ (1 + λ)² |v|²`, so the curve `τ ↦ Φ(τ v)` has `g_{s₀}`-length
`≤ (1 + λ)|v|` and `Φ(B(0, ρ)) ⊆ B_{s₀}(z, R)`, `R = (1 + λ) ρ`. (ii) Far flatness of
`B_{s₀}(z, R)` at all slab times: by contradiction along a subsequence, the far-point step of
(SCa-C) (J144 fix (2)) gives `zₖ → z∞ ∈ ℛ_{s₀∞}` with cone radius `r(z∞) ≥ A₀ - C - C''(n)`;
for `A₀ ≥ A₀(n, Y, C, R)` the ball `B(z∞, R + 1)` is flat, relatively compact in `ℛ` and static
over `[-131, -1]`; smooth convergence on it (Thm 9.31) is uniform over these times, and since
`ψₖ` is almost isometric the row ball `B_{s₀ₖ}(zₖ, R)` lies in `ψₖ(B(z∞, R + 1/2))` eventually,
so `sup |Rm|(g_s) → 0` there, uniformly in `s ∈ [T - 131, t]`.

*Existing pieces to adapt.* (ii) is the curvature half of
`WeakBckwdsDevNoExpansionCurvPastWideSlabStatement` (PW-S: `|Rm| ≤ K` on `B_T(x', 2ϱ)` over a
time slab, far points) with `K = ε` and the far condition read at `s₀` instead of `T`.

*Refute note.* Static flat rows `ℝⁿ`: `Rm ≡ 0`, `A₀ = 0`. Only times `≤ t ≤ T - 1`, so no
pseudolocality. -/
def WeakBckwdsDevStaticConeFarImageCurvStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ C ε' : ℝ, 0 < ε' → ∀ lam : ℝ, 0 < lam → ∀ ρ : ℝ, 0 < ρ → ∃ A₀ : ℝ, ∀ D' : ℝ,
    ∀ᶠ k in atTop,
    ∀ s₀ ∈ Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)),
    ∀ z : (X (L.subsequence k)).data.M,
      A₀ ≤
        (∫ w, weakBckwdsDevDist (X (L.subsequence k)) s₀ z w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint s₀)) →
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) s₀ z w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint s₀)) ≤ D' →
      (∀ j, |y (L.subsequence k) j s₀ z| ≤ C) →
      ∀ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (ModelChanged E (X (L.subsequence k)).data.M) ∞,
        Φ.source = Metric.ball 0 ρ → Φ 0 = (z : ModelChanged E (X (L.subsequence k)).data.M) →
        WideSlabChartControlled (X (L.subsequence k)) s₀ lam Φ →
        ∀ s ∈ Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)),
          ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ρ,
            Real.sqrt (normSq0S ((X (L.subsequence k)).data.S.base.metric s) (Φ v) 4
              ((X (L.subsequence k)).data.S.base.rm04 s (Φ v))) ≤ ε'

/-! ## The closer -/

/-- **(SC-a) from (SCa-C) and (SCa-K).** The chart is that of (SCa-C) at `(η, ρ)`; its control
at the slice `s₀` (which lies in the slab) feeds (SCa-K) at `(ε, λ) = (η, η)`; `A₀` is the
larger of the two thresholds. -/
theorem weakBckwdsDevStaticConeFarChartCurv_of_children
    (hC : WeakBckwdsDevStaticConeFarChartStatement.{u} E)
    (hK : WeakBckwdsDevStaticConeFarImageCurvStatement.{u} E) :
    WeakBckwdsDevStaticConeFarChartCurvStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL C η hη ρ hρ
  obtain ⟨A₁, h₁⟩ := hC n hdim h2n Y X D ε y U ψ hrows t ht L hL C η hη ρ hρ
  obtain ⟨A₂, h₂⟩ := hK n hdim h2n Y X D ε y U ψ hrows t ht L hL C η hη η hη ρ hρ
  refine ⟨max A₁ A₂, fun D' => ?_⟩
  filter_upwards [h₁ D', h₂ D'] with k hk₁ hk₂ s₀ hs₀ z hlo hup hy
  obtain ⟨Φ, hsrc, h0, hctl⟩ := hk₁ s₀ hs₀ z (le_trans (le_max_left _ _) hlo) hup hy
  exact ⟨Φ, hsrc, h0, fun s hs => ⟨hctl s hs,
    hk₂ s₀ hs₀ z (le_trans (le_max_right _ _) hlo) hup hy Φ hsrc h0 (hctl s₀ hs₀) s hs⟩⟩

end RicciFlow.Bamler.Structure
