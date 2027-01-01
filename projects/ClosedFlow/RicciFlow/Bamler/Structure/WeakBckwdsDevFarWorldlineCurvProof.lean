/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionFarCoordBoundProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionRowSliceChartProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevFarPoleGradEnergyAgeProof

/-! # (WC-x′) over the early flat chart (SC-E), job J578

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`,
lines 7258–7288; Perelman 2002, 10.3 (pseudolocality).

The frozen target is `WeakBckwdsDevFarWorldlineCurvStatement` (WC-x′,
`WeakBckwdsDevNoExpansionFarCoordBoundProof.lean:81`): `|Rm| ≤ K` on
`B_{Tᵢ}(x'ᵢ, 1) × [tᵢ, Tᵢ]`, `K` fixed before `A`.

**Route (the source's, lines 7262–7288).** The limit-level part of the source's argument (far
limit point `z'∞`, Euclidean ball `B(z'∞, A')` in `ℛ_{t*}`, smooth convergence, and the location
of `x'ᵢ` within a universal distance `C₀` of `z'ᵢ` at time `t*`) is exactly the open child
(SC-E) `WeakBckwdsDevNoExpansionFarEarlyChartStatement`
(`WeakBckwdsDevNoExpansionCurvBallSliceChartProof.lean:81`). The rest is row-level and proved:

1. (SC-P) `weakBckwdsDevPseudolocalFlatBall` (proved, hypothesis-free) at `η = κ`,
   `ρ = 2C + 3`, `C = max C₀ 0`, turns the chart of (SC-E) into `|Rm|(g_s) ≤ κ` on
   `B_{s'}(z'ᵢ, 2C + 3)` for all `s, s' ∈ [Tᵢ - 131, Tᵢ]`;
2. (R-D) `weakBckwdsDevRowBallDistortion` (proved, hypothesis-free; `κ` is its constant) moves
   `d_{tᵢ}(z'ᵢ, x'ᵢ) ≤ C₀ < C + 1` to `d_{Tᵢ}(z'ᵢ, x'ᵢ) < 2C + 2`;
3. so `B_{Tᵢ}(x'ᵢ, 1) ⊆ B_{Tᵢ}(z'ᵢ, 2C + 3)` and `|Rm| ≤ κ` there on `[tᵢ, Tᵢ]`. `K = κ`
   depends on `n` only; the order is `C₀`, then `(r₀, η₀)` from (SC-P), then `A₀` from (SC-E).

**Guard.** Only `weakBckwdsDevPseudolocalFlatBall`, `weakBckwdsDevRowBallDistortion`,
`weakBckwdsDevDist_triangle` (all hypothesis-free) and the open child (SC-E) are used. No SC,
FX, K1(-a), WC1/WC2, PW-*, K′, D(-K), `CurvBall` lemma or `Lem_weak_bckwds_pseudo`; no
`hstar`, no `NashRowOriginalRadius*`, no `hessTensorAt`.

**Slice-level note (J571).** The statement of (SC-E) is row-level (a chart, curvature on its
image, one time-`tᵢ` distance); it asserts nothing about the slices of the slab limit. Only
its proof needs the flat region around `z'∞`, and that is an `ℛ`-level statement (Thm 15.80:
`ℛ` is a static cone over a compact link, one component at a time) together with
`d_{t*} ≤` the `g_{t*}`-length metric on each component of `ℛ_{t*}`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Geometry.ModelChange
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(WC-x′) from (SC-E).** The early flat chart of (SC-E), pseudolocality (SC-P) and the
distance distortion (R-D) give `|Rm| ≤ κ` on `B_{Tᵢ}(x'ᵢ, 1) × [tᵢ, Tᵢ]`, with `κ` the constant
of (R-D). -/
theorem weakBckwdsDevFarWorldlineCurv_of_farEarlyChart
    (hE : WeakBckwdsDevNoExpansionFarEarlyChartStatement.{u} E) :
    WeakBckwdsDevFarWorldlineCurvStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨κ, hκ, hRD⟩ := weakBckwdsDevRowBallDistortion (E := E)
  obtain ⟨C₀, hC₀⟩ := hE n hdim h2n Y X D ε y U ψ hrows t ht L hL
  have hC0 : 0 ≤ max C₀ 0 := le_max_right _ _
  have hCC : C₀ ≤ max C₀ 0 := le_max_left _ _
  obtain ⟨r₀, η₀, hr₀, hη₀, hP⟩ :=
    weakBckwdsDevPseudolocalFlatBall (E := E) κ hκ (2 * max C₀ 0 + 3) (by linarith)
  obtain ⟨A₀, hA₀⟩ := hC₀ η₀ hη₀ r₀ hr₀
  refine ⟨A₀, κ, fun A hA R x' hx' => ?_⟩
  filter_upwards [hA₀ A hA R x' hx',
    L.strictMono.tendsto_atTop.eventually (hrows.window_tendsto.eventually_ge_atTop 131)]
    with i hi hwin σ hσ w hw
  obtain ⟨z', Φ, hsrc, h0, hctl, hdz⟩ := hi
  have hts := ht (L.subsequence i)
  have hks := hrows.kernel_start (L.subsequence i)
  have hreg : Icc ((X (L.subsequence i)).time - 131) (X (L.subsequence i)).time ⊆
      (X (L.subsequence i)).domain.regular := fun s hs =>
    hrows.regular _ ⟨by linarith [hs.1], hs.2⟩
  have ht₀ : t (L.subsequence i) ∈
      Icc ((X (L.subsequence i)).time - 2) ((X (L.subsequence i)).time - 1) :=
    ⟨by linarith [hts.2], by linarith [hts.1]⟩
  have hPk := hP (X (L.subsequence i)) hreg (t (L.subsequence i)) ht₀ z' Φ hsrc h0 hctl
  have hmin : min (t (L.subsequence i)) (X (L.subsequence i)).time = t (L.subsequence i) :=
    min_eq_left (by linarith [hts.1])
  have hmax : max (t (L.subsequence i)) (X (L.subsequence i)).time =
      (X (L.subsequence i)).time := max_eq_right (by linarith [hts.1])
  have hd1 : weakBckwdsDevDist (X (L.subsequence i)) (X (L.subsequence i)).time z'
      (x' (L.subsequence i)) < 2 * (max C₀ 0 + 1) := by
    refine hRD (X (L.subsequence i)) (t (L.subsequence i)) (X (L.subsequence i)).time ?_ ?_
      z' (x' (L.subsequence i)) (max C₀ 0 + 1) ?_ (by linarith)
    · rw [abs_le]; constructor <;> linarith [hts.1, hts.2]
    · rw [hmin, hmax]
      exact fun s hs => hreg ⟨by linarith [hs.1, hts.2], hs.2⟩
    · intro s hs w' hw'
      rw [hmin, hmax] at hs
      exact hPk s ⟨by linarith [hs.1, hts.2], hs.2⟩ (t (L.subsequence i))
        ⟨by linarith [hts.2], by linarith [hts.1]⟩ w' (by linarith)
  have hd2 : weakBckwdsDevDist (X (L.subsequence i)) (X (L.subsequence i)).time z' w <
      2 * max C₀ 0 + 3 := by
    have := weakBckwdsDevDist_triangle (X (L.subsequence i)) (X (L.subsequence i)).time z'
      (x' (L.subsequence i)) w
    linarith
  exact hPk σ ⟨by linarith [hσ.1, hts.2], hσ.2⟩ (X (L.subsequence i)).time
    ⟨by linarith, le_rfl⟩ w hd2

/-- **hFarCoord over (SC-E), (KL) and (lip).** J560's closure with (WC-x′) from (SC-E) and the
proved (Q-E) `weakBckwdsDevFarPoleGradEnergyAge`. -/
theorem weakBckwdsDevNoExpansionFarCoordBound_of_farEarlyChart
    (hE : WeakBckwdsDevNoExpansionFarEarlyChartStatement.{u} E)
    (hloc : WeakBckwdsDevRowWorldlineKernelLocationStatement.{u} E)
    (hlip : WeakBckwdsDevNoExpansionFarCoordLocalLipStatement.{u} E) :
    WeakBckwdsDevNoExpansionFarCoordBoundStatement.{u} E :=
  weakBckwdsDevNoExpansionFarCoordBound_of_worldlineCurv
    (weakBckwdsDevFarWorldlineCurv_of_farEarlyChart hE) hloc weakBckwdsDevFarPoleGradEnergyAge hlip

end RicciFlow.Bamler.Structure
