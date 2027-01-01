/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitTwoSided
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitTwoSidedStaticUniform

/-!
# The two-sided stage of the pointed limit `P′` in the proof of Theorem 9.24

Bamler, *Compactness theory of the space of super Ricci flows*, proof of Theorem 9.24
(TeX l.6240–6242), takes a pointed limit `P′` of incomplete Ricci flows. Scout S-PP planned one
two-sided, full-radius stage of `P′`, packaged as a `LocalFlowLimit` and built from
DifferentialGeometry's local engines, and froze its statement as the probe theorem
`exists_twoSided_localFlowLimit`. This file proves that statement by composing two lead lanes:

* the strong base-time stage `exists_baseTime_stage_uniform` (lane B1S, IC-92), which is Part 1's
  static stage with the uniform two-sided bound `(S)` of the stage metrics on all of `V`;
* `exists_twoSided_localFlowLimit_of_uniformStage` (lane B1B, Part 2b, IC-94), which runs the
  forward and backward extractions from such a stage, with `(S)` as a hypothesis.

The window `[a', b]` uses `a' = (a - Tm) / 2`, and the stage radii are `r < r₁ < R < D` with
`R = (r + D) / 2` and `r₁ = (r + R) / 2`. This is the Hamilton-side `P′` of the proof of
Theorem 9.24, not Hamilton's compactness theorem as printed.

## Main results

* `exists_twoSided_localFlowLimit`: S-PP's probe statement, except that its hypothesis
  `a < b` is dropped, because it follows from `a < 0 < b`.

## Labels

P: proved from the stated hypotheses. No C, no K.
-/

open Set Filter TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace RicciFlow.Geometry.LocalFlowLimitAdapter

universe u

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace E (M i)] [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]

/-- **One two-sided stage of `P′`** (proof of Theorem 9.24, TeX l.6240–6242; scout S-PP's probe
statement). For Ricci flows `g i` on `(-Tm, Tp)` with `|Rm| ≤ C` (`curvDerivNorm 0`) on all of
`(-Tm, Tp)`, total volume at least `c` and every point within distance `D` of `y i` at time `0`,
a subsequence converges on `[a, b]` (written `s = 2a - b`, `t = b`) to a pointed
`LocalFlowLimit`, whose charts capture the closed `r`-balls at time `0` and whose limit balls of
radius `< r` at time `0` have compact closure and are preconnected. Composition of the strong
base-time stage `exists_baseTime_stage_uniform` (IC-92) with
`exists_twoSided_localFlowLimit_of_uniformStage` (IC-94). The probe's hypothesis `a < b` is
dropped, since it follows from `a < 0 < b`. -/
theorem exists_twoSided_localFlowLimit [NeZero (Module.finrank ℝ E)]
    (g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)) (y : ∀ i, M i)
    {Tm Tp D C c r a b : ℝ} (hTm : -Tm < a) (ha0 : a < 0) (hb0 : 0 < b)
    (hTp : b < Tp)
    (hg : ∀ i, IsRicciFlowOn (g i) (Ioo (-Tm) Tp))
    (hball : ∀ i (z : M i), riemannianEDistOf (g i 0) (y i) z < ENNReal.ofReal D)
    (hcpt : ∀ i, ∀ D' < D, IsCompact (closure (riemannianBallOf (g i 0) (y i) D')))
    (hRm : ∀ i, ∀ σ ∈ Ioo (-Tm) Tp, ∀ z, curvDerivNorm 0 (g i σ) z ≤ C)
    (hc : 0 < c)
    (hvol : ∀ i, ENNReal.ofReal c ≤ riemannianVolumeMeasure 𝓘(ℝ, E) (M i) (g i 0) univ)
    (hr : 0 < r) (hrD : r < D) :
    ∃ R : ℝ, ∃ L : LocalFlowLimit g y (show 2 * a - b < b by linarith) 0 R,
      (∀ k, riemannianClosedBallOf (g (L.sub k) 0) (y (L.sub k)) r ⊆
        Subtype.val '' (L.chart k '' (L.domain : Set L.Q))) ∧
      ∀ r' < r,
        IsCompact (closure (riemannianBallOf (L.limit 0) ⟨L.center, L.center_mem⟩ r')) ∧
        IsPreconnected (riemannianBallOf (L.limit 0) ⟨L.center, L.center_mem⟩ r') := by
  -- the window `[a', b]` with `-Tm < a' < a`
  set a' := (a + -Tm) / 2 with ha'
  have ha'a : a' < a := by linarith
  have hTma' : -Tm < a' := by linarith
  have hgW : ∀ i, IsRicciFlowOn (g i) (Icc a' b) := fun i =>
    (hg i).mono (Icc_subset_Ioo hTma' hTp)
  have hRmW : ∀ i, ∀ σ ∈ Icc a' b, ∀ z, curvDerivNorm 0 (g i σ) z ≤ C :=
    fun i σ hσ z => hRm i σ (Icc_subset_Ioo hTma' hTp hσ) z
  -- the radii `r < r₁ < R < D` of the stage
  set R := (r + D) / 2 with hR
  set r₁ := (r + R) / 2 with hr₁
  have hballD : ∀ i, riemannianBallOf (g i 0) (y i) D = univ := fun i =>
    eq_univ_of_forall (hball i)
  obtain ⟨phi, hphi, Q, top, charts, hman, hT2, hsc, gQ, V, q, Φ, G, hVcpt, hqV, hsource,
      hcenter, hcapture, himage, hmetric, hconv, huniform⟩ :=
    exists_baseTime_stage_uniform g y (τ := -a') (r := r₁) (R := R) (by linarith)
      (fun i => (hg i).mono (Icc_subset_Ioo (by linarith) (by linarith))) hcpt
      (fun i σ hσ z _ => hRm i σ (Icc_subset_Ioo (by linarith) (by linarith) hσ) z) hc
      (fun i => by rw [hballD]; exact hvol i) (by linarith) (by linarith) (by linarith)
  let := top
  let := charts
  let := hman
  let := hT2
  let := hsc
  exact exists_twoSided_localFlowLimit_of_uniformStage g y ha'a ha0 hb0 hgW hcpt hRmW
    hr (by linarith) (by linarith) phi hphi gQ V q Φ G hVcpt hqV hsource hcenter hcapture
    himage hmetric hconv huniform

end RicciFlow.Geometry.LocalFlowLimitAdapter

end
