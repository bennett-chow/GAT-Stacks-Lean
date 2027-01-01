/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastFlatLimitChartsProof
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Norm
import DifferentialGeometry.Geometry.Metric.Distance.Basic

/-! # The past flat developing charts over three children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7101–7144). `CentredPastFlatDevelopingChartsStatement` (child A1a of
`CentredPastFlatLimitChartsProof.lean`) is closed here over three children, split at the
paper's own steps:

* `CentredPastCurvatureDecayStatement` (lines 7101–7144, the Bamler content): along a
  subsequence, `|∇^m Rm| → 0` on the time-`(zᵢ - 1/8)` balls `B(pᵢ, R)`, for every `R` and `m`,
  at every time of the past window `[zᵢ - 1/8, zᵢ - 1/16]`. This is the smooth convergence on
  `ℛ` to the flat constant flow on the complete `ℝ⁴/Γ` (lines 7130–7144), read in the rows;
* `NearlyFlatExpChartsStatement` (generic Riemannian geometry, the normal-coordinate step):
  if `|∇^m Rm| → 0` on the balls `B(pᵢ, R)` of a single slice, the exponential charts
  `χᵢ = exp_{pᵢ} ∘ ιᵢ` (`ιᵢ : ℝ⁴ → T_{pᵢ}M` a linear isometry) are smooth on `ℝ⁴`, centred,
  `1`-Lipschitz from `0`, and the slice metrics converge smoothly to the Euclidean metric;
* `PastWindowOfSliceStatement` (generic Ricci flow, Hamilton's coordinate lemma on a closed
  window): slice convergence at `Tᵢ - 1/8` and `|∇^m Rm| → 0` at chart images over the
  window give `FlatWindowConverges` on `[-1/8, -1/16]`.

The assembly (`centredPastFlatDevelopingCharts_of_children`) takes the domains `Uᵢ = ℝ⁴`.
The distance bound `d(pᵢ, χᵢ x) ≤ ‖x‖` carries the ball decay of the first child to the chart
images of a compact set.

No `hCharts`, Prop 17.3, Cor 17.2, `Unif`, `hOther`, Nash-transfer, all-`Δ`, fixed-time
nullity or `CentredSplitStaticLimit` (E2″) input is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Vocabulary -/

/-- **Curvature decay on growing balls.** For every radius `R`, order `m` and `ε > 0`,
eventually `|∇^m Rm|_{g(s)} ≤ ε` at every point of the time-`t₀ i` ball `B(p i, R)`, for
every time `s ∈ J i`. -/
def BallCurvatureDecay (X : ℕ → ClosedUnitRicciSource.{u} E) (t₀ : ℕ → ℝ)
    (p : ∀ i, (X i).data.M) (J : ℕ → Set ℝ) : Prop :=
  ∀ R : ℝ, ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x : (X i).data.M,
    riemannianEDistOf ((X i).data.S.base.metric (t₀ i)) (p i) x < ENNReal.ofReal R →
    ∀ s ∈ J i, curvDerivNorm m ((X i).data.S.base.metric s) x ≤ ε

/-- For `0 < δ ≤ 1/100` the splitting window starts before `T - 1`. -/
theorem splittingStart_le_sub_one {T δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 100) :
    splittingStart T δ 1 ≤ T - 1 := by
  have h100 : 100 ≤ δ⁻¹ := by
    rw [← one_div, le_div_iff₀ hδ]
    linarith
  simp only [splittingStart, one_pow, mul_one]
  linarith

/-! ## The children -/

/-- **Child 1: past curvature decay** (`Lem_improve_rrm_10`, TeX lines 7101–7144). Same
hypotheses as `CentredPastFlatDevelopingChartsStatement`. Along a subsequence, for every `R`,
`m` and `ε > 0`, eventually `|∇^m Rm| ≤ ε` on the time-`(zᵢ - 1/8)` ball `B(pᵢ, R)` at every
time of the past window `[zᵢ - 1/8, zᵢ - 1/16]`.

*Why true.* (Units `r = 1`; the paper's `r² = 2`, `t₀ = -1`, so the window is the paper's
`[-5/4, -9/8] ⊂ (-3/2, -1)`.) `𝔽`-convergence of the rows (lines 7102–7106), smooth on `ℛ`;
the Claim (lines 7111–7119, `r_Rm(pᵢ, zᵢ) ≥ 1`) gives a regular limit `x∞` of the centres;
the coordinates converge on `ℛ` (lines 7128–7129); `Thm_limit_from_strong_splitting`,
`Prop_eps_reg_codim_2` (with `WA(2)`) and `Thm_limit_from_static` give the splitting off of
`ℝ²` and `Rm ≡ 0` on the past part (lines 7130–7135); the fiber floor `Dᵢ → ∞` makes the flat
fiber through `x∞` complete (lines 7137–7140), so the component of `ℛ_{(-3/2, -1)}` through
`x∞` is the constant flow on a complete flat `ℝ⁴/Γ` (lines 7141–7144). Its closed balls are
compact in `ℛ`, the convergence is smooth there, and a path of length `< R` from `pᵢ` cannot
leave the image of the limit ball of radius `R + 1` (open–closed argument), so the row balls
`B(pᵢ, R)` lie eventually in the image, over the whole window, where `∇^m Rm → 0`.

*Strictly smaller.* No charts and no metric convergence are produced. `WA(2)` alone does not
give this: at `Δ = 2`, `n = 4` its static branch needs a strong `3`-splitting, while the rows
carry a `2`-splitting. -/
def CentredPastCurvatureDecayStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ),
  (∀ i, 0 < δ i) → Tendsto δ atTop (𝓝 0) → (∀ i, δ i ≤ 1 / 100) →
  Tendsto D atTop atTop → (∀ i, (B i).det ≠ 0) →
  (∀ i, Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 100) ⊆ (X i).domain.regular) →
  (∀ i, (X i).kernelStart ≤ splittingStart (z i).time (δ i) 1) →
  (∀ i, (z i).time + 100 ≤ (X i).time) →
  (∀ i j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
    (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1) ×ˢ univ)) →
  (∀ i j, ∀ s ∈ Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1), ∀ x,
    HasDerivWithinAt (fun s => y i j s x)
      (sliceLaplacian (X i).data.S.base.metric s (y i j s) x)
      (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1)) s) →
  (∀ i, -A ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
    (splittingStart (z i).time (δ i) 1) (z i).time (p i)) →
  (∀ i, ENNReal.ofReal 1 ≤ curvatureRadius (X i).data.S (p i) (z i).time) →
  (∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel (z i).time (δ i) 1 (p i)
    (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (z i).time (p i)))) →
  (∀ i, IsScaleNormalizedAlmostStatic (X i).data.S (X i).kernel (z i).time (δ i) 1 (p i)) →
  (∀ i, IntrinsicFiberFloorAt (X i) (e i) (y i) (w i) (T₀ i) (L i) (z i) (p i) (D i)) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      BallCurvatureDecay (fun i => X (φ i)) (fun i => (z (φ i)).time - 1 / 8)
        (fun i => p (φ i)) (fun i => Icc ((z (φ i)).time - 1 / 8) ((z (φ i)).time - 1 / 16))

/-- **Child 2: exponential charts of nearly flat slices** (generic Riemannian geometry). If
`|∇^m Rm|_{g(Tᵢ)} → 0` on the balls `B(pᵢ, R)` for every `R` and `m`, there are smooth maps
`χᵢ : ℝ⁴ → Mᵢ` with `χᵢ 0 = pᵢ` and `d(pᵢ, χᵢ x) ≤ ‖x‖` in which the time-`Tᵢ` metrics converge
smoothly to the Euclidean metric on compact sets.

*Why true.* `Mᵢ` is closed, so `exp_{pᵢ}` is defined and smooth on `T_{pᵢ}Mᵢ`; take
`χᵢ = exp_{pᵢ} ∘ ιᵢ` with `ιᵢ : ℝ⁴ → (T_{pᵢ}Mᵢ, g(Tᵢ))` a linear isometry (`dim = 4`). The
radial geodesic gives `d(pᵢ, χᵢ x) ≤ ‖x‖`, so `χᵢ(B̄(0, R)) ⊆ B(pᵢ, R + 1)`. In normal
coordinates the metric coefficients and all their derivatives on `B̄(0, R)` are smooth
functions of the Jacobi-field data along radial geodesics, which solve linear ODEs whose
coefficients are the components of `∇^m Rm` along the geodesics; as these tend to `0`
uniformly, the solutions converge smoothly to the flat ones, `δ`. No injectivity radius
bound is needed: `χᵢ` need not be injective. -/
def NearlyFlatExpChartsStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (T : ℕ → ℝ) (p : ∀ i, (X i).data.M),
  BallCurvatureDecay X T p (fun i => {T i}) →
    ∃ χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X i).data.M,
      (∀ i, χ i 0 = p i) ∧
      (∀ i, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) ∞ (χ i)) ∧
      (∀ i x, riemannianEDistOf ((X i).data.S.base.metric (T i)) (p i) (χ i x) ≤
        ENNReal.ofReal ‖x‖) ∧
      FlatSliceConverges X T χ

/-- **Child 3: from the slice to the past window** (generic Ricci flow; Hamilton,
Amer. J. Math. 117 (1995), Lemma 2.4, on a closed window). If the flows are regular on
`[Tᵢ - 1, Tᵢ + 1]`, the smooth maps `χᵢ` carry metrics converging smoothly to the Euclidean
metric at the slice `Tᵢ - 1/8`, and `|∇^m Rm| → 0` at the chart images of every compact set
over the window `[Tᵢ - 1/8, Tᵢ - 1/16]`, then `FlatWindowConverges` holds on that window.

*Why true.* The slice convergence makes `dχᵢ` injective and the coefficients uniformly
elliptic on compacta; with the curvature bounds, `hamiltonChartMetric_closedWindow` (base
`σ = -1/8`, forward to `-1/16`) bounds every derivative of the coefficients on
`[-1/8, -1/16] × K × B̄ × B̄`. By `∂_σ h = -2 Ric(dχ ·, dχ ·)` and `|Ric| ≤ 4 |Rm| → 0`
(`rowMetricCoord_refl_hasDerivAt_bound`), `h → ⟨·,·⟩` uniformly on the window; interpolation
on the convex box (`eventually_norm_iteratedFDeriv_le_of_convex`) gives every derivative, as
in `forwardWindowCompactness`. Injectivity of `χᵢ` is never used. -/
def PastWindowOfSliceStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (T : ℕ → ℝ)
    (χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X i).data.M),
  (∀ i, Icc (T i - 1) (T i + 1) ⊆ (X i).domain.regular) →
  (∀ i, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) ∞ (χ i)) →
  FlatSliceConverges X (fun i => T i - 1 / 8) χ →
  (∀ K : Set (EuclideanSpace ℝ (Fin 4)), IsCompact K → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in atTop, ∀ x ∈ K, ∀ s ∈ Icc (T i - 1 / 8) (T i - 1 / 16),
      curvDerivNorm m ((X i).data.S.base.metric s) (χ i x) ≤ ε) →
  FlatWindowConverges X T χ (-1 / 8) (-1 / 16)

/-! ## The assembly -/

/-- **`CentredPastFlatDevelopingChartsStatement` over its three children.** Child 1 gives
the subsequence and the ball decay; its slice at `zᵢ - 1/8` feeds child 2, which gives the
exponential charts on `Uᵢ = ℝ⁴`; the bound `d(pᵢ, χᵢ x) ≤ ‖x‖` puts the chart images of a
compact `K ⊆ B̄(0, R)` in the balls `B(pᵢ, R + 1)`, so child 3 gives the window convergence. -/
theorem centredPastFlatDevelopingCharts_of_children
    (h1 : CentredPastCurvatureDecayStatement.{u} E)
    (h2 : NearlyFlatExpChartsStatement.{u} E)
    (h3 : PastWindowOfSliceStatement.{u} E) :
    CentredPastFlatDevelopingChartsStatement.{u} E := by
  intro hdim hWA A X e y w T₀ L z p B δ D hδ hδ0 hδ' hD hB hreg hks hkt hy hyh hN hrad
    hsplit hstat hfloor
  obtain ⟨φ, hφ, hdec⟩ := h1 hdim hWA A X e y w T₀ L z p B δ D hδ hδ0 hδ' hD hB hreg hks hkt
    hy hyh hN hrad hsplit hstat hfloor
  have hslice : BallCurvatureDecay (fun i => X (φ i)) (fun i => (z (φ i)).time - 1 / 8)
      (fun i => p (φ i)) (fun i => {(z (φ i)).time - 1 / 8}) := by
    intro R m ε hε
    filter_upwards [hdec R m ε hε] with i hi x hx s hs
    rw [mem_singleton_iff] at hs
    exact hi x hx s (hs ▸ ⟨le_rfl, by linarith⟩)
  obtain ⟨χ, hχ0, hχs, hχd, hχc⟩ := h2 hdim (fun i => X (φ i))
    (fun i => (z (φ i)).time - 1 / 8) (fun i => p (φ i)) hslice
  have hreg1 : ∀ i, Icc ((z (φ i)).time - 1) ((z (φ i)).time + 1) ⊆
      (X (φ i)).domain.regular := fun i =>
    (Icc_subset_Icc (splittingStart_le_sub_one (hδ (φ i)) (hδ' (φ i))) (by linarith)).trans
      (hreg (φ i))
  have hcurv : ∀ K : Set (EuclideanSpace ℝ (Fin 4)), IsCompact K → ∀ m : ℕ, ∀ ε : ℝ,
      0 < ε → ∀ᶠ i in atTop, ∀ x ∈ K, ∀ s ∈ Icc ((z (φ i)).time - 1 / 8)
        ((z (φ i)).time - 1 / 16),
        curvDerivNorm m ((X (φ i)).data.S.base.metric s) (χ i x) ≤ ε := by
    intro K hK m ε hε
    obtain ⟨R0, hR0⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 4))
    set R := max R0 0 with hR
    filter_upwards [hdec (R + 1) m ε hε] with i hi x hx s hs
    refine hi (χ i x) ((hχd i x).trans_lt ?_) s hs
    have hxR : ‖x‖ ≤ R := by
      have := hR0 hx
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans (le_max_left _ _)
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [le_max_right R0 0])).2 (by linarith)
  have hwin := h3 hdim (fun i => X (φ i)) (fun i => (z (φ i)).time) χ hreg1 hχs hχc hcurv
  refine ⟨φ, hφ, fun _ => univ, χ, ⟨fun i => ⟨isOpen_univ, mem_univ _, hχ0 i⟩,
    fun K _ => Eventually.of_forall fun _ => subset_univ K,
    fun i => (hχs i).contMDiffOn⟩, hwin⟩

end RicciFlow.Bamler.Structure
