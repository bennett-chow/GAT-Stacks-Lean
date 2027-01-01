/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabLimitRegularBallFlatProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevKPloPrimeRewire

/-! # hDevWA slab-limit leaves at the regular-part level (job J576)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7186–7199 and 7262–7277; `Thm_limit_from_almost_cone` (Thm 15.80), lines 5742–5770;
`Thm_SS_dimension_bound_limit`, lines 4986–5000.

J571 found that the slice-level cone product (S-a2) is not reachable at `Δ = 2`. This file
checks the hDevWA leaves near it against the non-circular route, which uses only the regular
part `ℛ` of the slab limit.

**What `Δ = 2` gives at the `ℛ` level, at every `s < 0`.** Thm 15.80 at `k = n - 2`:
`ℛ = (M'∞ × ℝⁿ⁻²) × ℝ₋` is a constant flow. Here `{q∞ > 0} ⊆ M'∞` is a cone over a compact
link `N`, so `N` is a finite union of circles, possibly more than one (l.7196, l.7207), and
`f∞ = W∞ + (q∞ + |y|²)/(4τ)`. With `vol N = 2π e^{W∞}` this gives `ν_{x∞; s}(ℛ_s) = 1`, so
`ν_{x∞; s}(𝒮_s) = 0` at *every* `s < 0`, not only for almost every `s`. J571's
`dense_regularSlice_of_null_singularSlice` then makes `ℛ_s` dense. Two consequences follow:

* **A hypothesis about a `d_s`-ball is harmless.** Bamler II says `d_s` restricted to `ℛ_s` is
  locally the length metric of `g_s`, so `d_s ≤ d_{g_s}` along curves in `ℛ_s`. Suppose
  `B_{d_s}(q, Λ) ⊆ ℛ_s`. A radial geodesic from `q` that ends before length `Λ` is `d_s`-Cauchy.
  It converges in the complete slice to a point at `d_s`-distance `< Λ`, which is regular by the
  hypothesis. Since `ℛ_s` is open, the geodesic then extends. So the cone radius of `q` is
  `≥ Λ`, or `q`'s component is all of `ℝⁿ`. This step needs no `d_s = d_g` (`Δ ≥ 4`).
* **A conclusion about a `d_s`-ball is not available.** Showing `B_{d_s}(q, Λ) ⊆ ℛ_s` needs
  `d_s ≥ d_g` locally at scale `Λ`. That needs `d_t|ℛ_t = d_{g_t}` (`Δ ≥ 4`, l.4997) or the
  `𝒳`-scale regularity `r̃_Rm` (l.4757, `Lem_tdrrm`, which is guarded).
* **Uniformity over limits comes from `L`, not from a connected link.** A link component of
  length `θ₁ < π` limits injective Euclidean balls at cone radius `r` to radius `r sin(θ₁/2)`.
  The constants `Λ` and `A₀` are chosen before the subsequence, so they need a floor on `θ₁` that
  holds for every slab limit. The Nash-entropy argument for a connected link in the (b-2-a)
  docstring needs heat-flow uniqueness at the axis (`Δ ≥ 3`, item (d) of l.4986ff.). The
  non-circular source of the floor is `L` itself: by `IsRowMaximal`, row points at the slices
  `tₖ` are chart images of `L.Limit = C(L.Link) × ℝⁿ⁻²`. The static worldlines carry the
  component of `ℛ` through a far point to the slice `s_L`, and there two smooth limits of the
  same row metrics must agree. So that component is the cone over a component of `L.Link`, and
  `α₀ = min (ℓ_min(L.Link)/2) (π/2)` depends on `L` only. The constants in the cone-radius
  bound that use the mass share `ℓ_j/ℓ` of a component are uniform for the same reason.

**Verdicts.**
* (b-2) `WeakBckwdsDevSlabLimitRegularBallFlatStatement`: (i). Its `d_s` hypothesis is used
  only in the harmless direction. It is proved over (b-2-a)
  `WeakBckwdsDevSlabLimitSectorChartStatement`, which is also (i), with `α₀` taken from `L.Link`
  and not from a connected link.
* (b-1) `WeakBckwdsDevSlabFarLimitRegularBallStatement`: (ii). Its conclusion
  `LimitSliceBallRegular q Λ` is a statement about a `d_s`-ball. The primed sibling
  `WeakBckwdsDevSlabFarLimitRegularBallStatement'` below works at the `ℛ` level: the far-point
  limit carries a developed sector chart with offset `r ≥ Λ` and half-angle `≥ α₀(L)`. It is
  the (b-1) + (b-2-a) content, read per link component and without `d_s`-balls.
* (B3-b) `WeakBckwdsDevSlabFarLimitFlatSliceStatement`: (i). It is proved below over the
  primed leaf alone (`weakBckwdsDevSlabFarLimitFlatSlice_of_regularBall'`), so (b-2) is not
  needed on this route.
* hDevWA: `weakBckwdsFlatDevelopmentWA_of_regularBall'` is the closer
  `weakBckwdsFlatDevelopmentWA_of_frontier'_of_capture''_of_readEq` with `hb1` and `hb2`
  replaced by the primed leaf. It has ten open binders.

No lemma proved through `LemWeakBckwdsPseudo`, (WC1), (WC2), (PW-*), (K′), (D), (D-K), (K1),
(K1-a), (SC) or (FX) is used. The leaves (OA-G) and (FP) are not touched here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Geometry.ModelChange
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## (b-1′) the far-point limit carries a developed sector chart -/

variable (E) in
/-- **(b-1′) Bamler III obligation at the `ℛ` level: limits of far points sit in developed cone
sectors** (Bamler III, `Lem_weak_bckwds_pseudo`, lines 7186–7199 and 7262–7277;
`Thm_limit_from_almost_cone`, lines 5742–5770). This uses the hypotheses of (B3-b). First a
half-angle floor `α₀ > 0` is fixed, depending on `L` only. Then for every `C` and `Λ > 0` there is
`A₀` with the following property, along every `𝔽`-limit `(κ₀, Rl, Cr)` of the slab rows and
every further subsequence `κ`. Suppose the far points (`∫ d_{s₀ₖ}(zₖ, ·) dν ≥ A₀`, `≤ D'`,
`|y(zₖ)| ≤ C`) converge within `Cr` to `q` at `s∞ ∈ [-131, -1]`. Then `q = c(dev 0, s∞)` for a
regular chart `c` and a map `dev` that is smooth, injective and Euclidean for `g'_{s∞}` on the
shifted sector product `{v | |vⱼ| cos α < (vᵢ + r) sin α}` (`i ≠ j`), where `r ≥ Λ` and
`α₀ ≤ α ≤ π/2`.

*Why true.* The ingredients:
* `ℛ` is the constant flow `(M'∞ × ℝⁿ⁻²) × ℝ₋` with `y∞` coordinates (Thm 15.80 at `k = n - 2`).
* The component of `ℛ` through the far points is `C(S¹_{θ₁}) × ℝⁿ⁻²`, minus the axis, where
  `S¹_{θ₁}` is a component of `L.Link`. This comes from `IsRowMaximal` and the agreement of the
  smooth limits at the slice `s_L` (module docstring).
* `α₀ = min (ℓ_min(L.Link)/2) (π/2)`.
* `ν_{x∞; s}(𝒮_s) = 0` at every `s < 0` (mass identity).
* `W₁` continuity within `Cr` gives `∫ d(q, ·) dν_{x∞; s∞} ≥ A₀ - C(n)`.
* The offset `|y∞(q)| ≤ C`.
* `Var ≤ H_n |s∞|` together with the mass share `ℓ_j/ℓ ≥ ℓ_min/ℓ(L.Link)` of `q`'s component
  bounds `∫ d(q, ·) dν` above by `r(q) + C + C(n, L)`.

These give `q ∈ ℛ` (density and openness) and cone radius `r(q) ≥ A₀ - C - C(n, L) ≥ Λ`. The
polar development of the sector of half-angle `α ≤ θ₁/2` about the ray through `q`, times
`y - y(q)`, is then an injective local isometry of the shifted sector product into
`ℛ_{s∞}`, and `c` is the flow-box chart of that region. No slice cone product, no
`d_s = d_g`, and no `d_s`-ball conclusion is needed.

*Refute note.* Flat tori of growing size: the limit is the static `ℝⁿ`; take `dev = q + ·`,
`r = Λ`, `α = π/2`. The statement is not vacuous: `c`, `dev`, `r` and `α` are produced. -/
def WeakBckwdsDevSlabFarLimitRegularBallStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ C Λ : ℝ, 0 < Λ → ∃ A₀ : ℝ, ∀ D' : ℝ,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (s₀ : ℕ → ℝ) (z : ∀ k, (X (L.subsequence (ξ k))).data.M),
    (∀ k, s₀ k ∈ Icc ((X (L.subsequence (ξ k))).time - 131) (t (L.subsequence (ξ k)))) →
    (∀ k, A₀ ≤
        (∫ w, weakBckwdsDevDist (X (L.subsequence (ξ k))) (s₀ k) (z k) w
          ∂(conjugateKernelMeasure (X (L.subsequence (ξ k))).data.S.base.metric
            (X (L.subsequence (ξ k))).kernel (X (L.subsequence (ξ k))).time
            (X (L.subsequence (ξ k))).data.basepoint (s₀ k)))) →
    (∀ k, (∫ w, weakBckwdsDevDist (X (L.subsequence (ξ k))) (s₀ k) (z k) w
          ∂(conjugateKernelMeasure (X (L.subsequence (ξ k))).data.S.base.metric
            (X (L.subsequence (ξ k))).kernel (X (L.subsequence (ξ k))).time
            (X (L.subsequence (ξ k))).data.basepoint (s₀ k))) ≤ D') →
    (∀ k j, |y (L.subsequence (ξ k)) j (s₀ k) (z k)| ≤ C) →
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (slim : ℝ) (q : Rl.flow.SpaceTime),
    slim ∈ Icc (-131 : ℝ) (-1) → (q.time : ℝ) = slim →
    Tendsto (fun k => s₀ (κ₀ (κ k)) - (X (L.subsequence (ξ (κ₀ (κ k))))).time) atTop
      (𝓝 slim) →
    CentredLimitPointsConverge Cr κ
      (fun k => s₀ (κ₀ (κ k)) - (X (L.subsequence (ξ (κ₀ (κ k))))).time)
      (fun k => z (κ₀ (κ k))) q →
    ∃ (c : Rl.flow.RegularChart)
      (dev : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → c.Carrier)
      (hslim : slim ∈ c.times) (i j : Fin (Module.finrank ℝ E)) (r α : ℝ),
      i ≠ j ∧ Λ ≤ r ∧ α₀ ≤ α ∧ α ≤ Real.pi / 2 ∧
      LimitChartFlatSliceOn c dev (weakBckwdsDevSectorProduct i j r α) slim ∧
      c.toSpaceTime (dev 0, ⟨slim, hslim⟩) = q

/-! ## The glue -/

/-- **(B3-b) over (b-1′) alone.** Set `α₁ = min α₀ (π/2)` and `Λ = (4R + 4) / sin α₁`. Then
(b-1′) at `C` and `Λ` gives `A₀`, and at the far-point limit `q` a sector chart with `r ≥ Λ`
and `α ≥ α₀`. Since `r sin α ≥ 4R + 4`, the ball `B(0, 4R + 3)` lies in the sector
(`mem_weakBckwdsDevSectorProduct_of_norm_lt`). -/
theorem weakBckwdsDevSlabFarLimitFlatSlice_of_regularBall'
    (hFS : WeakBckwdsDevSlabFarLimitRegularBallStatement'.{u} E) :
    WeakBckwdsDevSlabFarLimitFlatSliceStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL C R hR
  obtain ⟨α₀, hα₀, hS'⟩ := hFS n hdim h2n Y X D ε y U ψ hrows t ht L hL
  have hpi := Real.pi_pos
  have hα₁ : 0 < min α₀ (Real.pi / 2) := lt_min hα₀ (by positivity)
  have hsin : 0 < Real.sin (min α₀ (Real.pi / 2)) :=
    Real.sin_pos_of_pos_of_lt_pi hα₁ (by linarith [min_le_right α₀ (Real.pi / 2)])
  have hΛ : 0 < (4 * R + 4) / Real.sin (min α₀ (Real.pi / 2)) := by positivity
  obtain ⟨A₀, hA⟩ := hS' C _ hΛ
  refine ⟨A₀, fun D' ξ hξ hD s₀ z hs₀ hlo hup hy κ₀ Rl Cr hlim κ hκ slim q hslI hqt hst
    hconv => ?_⟩
  obtain ⟨c, dev, hslim, i, j, r, α, hij, hr, hα, hαle, ⟨hsm, hinj, hiso⟩, hq⟩ :=
    hA D' ξ hξ hD s₀ z hs₀ hlo hup hy κ₀ Rl Cr hlim κ hκ slim q hslI hqt hst hconv
  have hsinle : Real.sin (min α₀ (Real.pi / 2)) ≤ Real.sin α :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hαle
      ((min_le_left _ _).trans hα)
  have hkey : 4 * R + 4 ≤ r * Real.sin α := by
    have h1 : (4 * R + 4) / Real.sin (min α₀ (Real.pi / 2)) *
        Real.sin (min α₀ (Real.pi / 2)) = 4 * R + 4 := div_mul_cancel₀ _ hsin.ne'
    calc 4 * R + 4 = (4 * R + 4) / Real.sin (min α₀ (Real.pi / 2)) *
          Real.sin (min α₀ (Real.pi / 2)) := h1.symm
      _ ≤ r * Real.sin α := mul_le_mul hr hsinle hsin.le (hΛ.le.trans hr)
  have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (4 * R + 3) ⊆
      weakBckwdsDevSectorProduct i j r α := by
    intro v hv
    rw [Metric.mem_ball, dist_zero_right] at hv
    exact mem_weakBckwdsDevSectorProduct_of_norm_lt hij (by linarith)
  refine ⟨c, dev, 0, hslim, by simp, ⟨hsm.mono hball, hinj.mono hball, ?_⟩, hq⟩
  intro s hs v hv u
  obtain rfl : s = slim := le_antisymm hs.2 hs.1
  exact hiso v (hball hv) u

/-- **hDevWA over (b-1′) in place of (b-1) and (b-2).** This is
`weakBckwdsFlatDevelopmentWA_of_frontier'_of_capture''_of_readEq` with (B3-b) supplied by
`weakBckwdsDevSlabFarLimitFlatSlice_of_regularBall'`. The proof uses the same glue as
`weakBckwdsFlatDevelopmentWA_of_frontier_of_capture''`. It has ten open binders. -/
theorem weakBckwdsFlatDevelopmentWA_of_regularBall'
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hsv : WeakBckwdsDevSlabLimitWorldlineSurvivalStatement.{u} E)
    (hFS : WeakBckwdsDevSlabFarLimitRegularBallStatement'.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E)
    (hKPlo' : WeakBckwdsDevStaticConeBaseMomentLowerStatement'.{u} E)
    (hKPup : WeakBckwdsDevStaticConeFarMomentUpperStatement.{u} E)
    (hFCQ : WeakBckwdsDevStaticConeFarPoleSecondMomentStatement.{u} E)
    (hSC : WeakBckwdsDevNoExpansionCurvBallSliceChartStatement.{u} E)
    (hFarCoord : WeakBckwdsDevNoExpansionFarCoordBoundStatement.{u} E)
    (hpt : LimitRowLaplacianReadEqFormulaStatement.{u} E) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E :=
  let hJ := weakBckwdsDevRowLocalJetBoundC3'_of_readEq hpt
  let hR := limitRowScalarJetOnCompact_of_chartBall limitRowScalarJetChartBall
  let fc := weakBckwdsDevStaticConeFarCoord_of_secondMoment hFCQ
  let sc := weakBckwdsDevStaticConeFarFlat_of_survival hB2 weakBckwdsDevSlabLimitChartRegular
    hsv (weakBckwdsDevSlabFarLimitFlatSlice_of_regularBall' hFS) hB3c
  let fx := weakBckwdsDevStaticConeFarKernel_of_children
    (weakBckwdsDevStaticConeFarKernelPersist_of_children' hKPlo' hKPup fc) fc
  let lip := weakBckwdsDevRowSliceLocalLip'_of_jet
    ⟨weakBckwdsDevRowSliceAtomJetScalar'_of_children hR.1 hR.2, hJ.2.1, hJ.2.2.1, hJ.2.2.2⟩
  weakBckwdsFlatDevelopmentWA_of_sweepSlab_of_capture'
    (weakBckwdsDevWideSlabWorldlineChart_of_children
      (weakBckwdsDevWideSlabWorldlinePoint_of_staticCone fx)
      (weakBckwdsDevWideSlabFarChart_of_staticCone sc))
    (weakBckwdsDevWideSlabCentreDrift_of_children
      (weakBckwdsDevWideSlabCentreCurv_of_staticCone sc fx) weakBckwdsDevWideSlabRowDrift)
    hSC
    (weakBckwdsDevNoExpansionFarKernelConcentration_of_massBall
      (weakBckwdsDevFarKernelMassBall_of_children
        (weakBckwdsDevFarKernelFlatBall_of_staticCone sc fx) weakBckwdsDevFarPStarContainment))
    hFarCoord lip.1 lip.2.1 lip.2.2 limitRowBackwardBallVolumeFloor
    weakBckwdsDevRowRadialKernelDefectTimeShiftSmall'
    weakBckwdsDevRowSplitLapTimeShiftSmallAtRegular'

end RicciFlow.Bamler.Structure
