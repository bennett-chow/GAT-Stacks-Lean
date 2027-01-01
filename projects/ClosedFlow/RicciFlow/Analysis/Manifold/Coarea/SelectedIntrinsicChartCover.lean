/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.SelectedIntrinsicOscillationBound

/-! # The chart premise of the intrinsic oscillation bound, named

`IntrinsicCutoffOscillationBound` asks, at a center `q` of a selected regular
two-scalar fiber and a scale `s`, for a fiber chart at every point of the
intrinsic ball of radius `(1/10 + a) s`: centered, defined on the parameter ball
of radius `2as`, covering the intrinsic `as`-ball, with the two metric
comparisons `‖e‖² ≤ Q |dΦ e|²` and `|dΦ e|² ≤ P ‖e‖²` and the original Gram
bound `√det G ≤ Jmax` on its image. This file names that premise and restates
the oscillation conclusion in terms of it.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Integration.Measure
open DifferentialGeometry.Geometry.Measure
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Analysis.Manifold.Coarea
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance {X : Type*} [TopologicalSpace X] (p : X → Prop) :
    MeasurableSpace {x : X // p x} := borel _
private local instance {X : Type*} [TopologicalSpace X] (p : X → Prop) :
    BorelSpace {x : X // p x} := ⟨rfl⟩

/-- The chart premise of `IntrinsicCutoffOscillationBound` at the center `q`
and scale `s`, with hop constant `a`, metric constants `P, Q` and original
Gram bound `Jmax`. -/
def RegularTimeTwoScalarFiber.IntrinsicChartCover
    {g : ℝ → SmoothRiemannianMetric I M} {f h : ℝ → M → ℝ}
    {w : ℝ → M → ℝ≥0∞} {T : ℝ} {L : ℝ≥0∞}
    (z : RegularTimeTwoScalarFiber (n := 2) g f h w T L)
    (q : {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second})
    (a s P Q Jmax : ℝ) : Prop :=
    let _ := regularLevelChartedSpace z.firstSmooth z.first z.firstRegular
    let _ := regularLevelIsManifold z.firstSmooth z.first z.firstRegular
    let _ : CompactSpace {x : M // f z.time x = z.first} :=
      isCompact_iff_compactSpace.mp
        (isClosed_eq z.firstSmooth.continuous continuous_const).isCompact
    let gL := regularLevelMetric (g z.time) z.firstSmooth z.first z.firstRegular
    let hhL : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) ∞
        (fun x : {x : M // f z.time x = z.first} => h z.time x.1) :=
      z.secondSmooth.comp
        (contMDiff_regularLevelInclusion z.firstSmooth z.first z.firstRegular)
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2))
        {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second} :=
      regularLevelChartedSpace hhL z.second z.secondRegular
    let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second} :=
      regularLevelIsManifold hhL z.second z.secondRegular
    let _ : CompactSpace {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second} :=
      isCompact_iff_compactSpace.mp
        (isClosed_eq (z.secondSmooth.continuous.comp continuous_subtype_val)
          continuous_const).isCompact
    let gFiber : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second} :=
      regularLevelMetric gL hhL z.second z.secondRegular
    ∀ x : {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second},
      riemannianEDistOf gFiber q x < ENNReal.ofReal ((1 / 10 + a) * s) →
      ∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
          {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second} ∞,
        Φ 0 = x ∧ Metric.ball 0 (2 * (a * s)) ⊆ Φ.source ∧
        (∀ y : {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second},
          riemannianEDistOf gFiber x y < ENNReal.ofReal (a * s) →
          ∃ v ∈ Metric.ball 0 (a * s), Φ v = y) ∧
        (∀ v ∈ Metric.ball 0 (2 * (a * s)), ∀ e, ‖e‖ ^ 2 ≤ Q * gFiber.inner (Φ v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Φ v e)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Φ v e)) ∧
        (∀ v ∈ Metric.ball 0 (2 * (a * s)), ∀ e, gFiber.inner (Φ v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Φ v e)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Φ v e) ≤ P * ‖e‖ ^ 2) ∧
        (∀ y ∈ Φ '' Metric.ball 0 (2 * (a * s)), Real.sqrt
          (spatialTwoScalarGram (g z.time) (f z.time) (h z.time) y.1.1).det ≤ Jmax)

/-- The intrinsic oscillation bound, with its chart premise in named form. -/
theorem RegularTimeTwoScalarFiber.IntrinsicCutoffOscillationBound.of_chartCover
    {g : ℝ → SmoothRiemannianMetric I M} {f h : ℝ → M → ℝ}
    {w : ℝ → M → ℝ≥0∞} {T : ℝ} {L : ℝ≥0∞}
    {z : RegularTimeTwoScalarFiber (n := 2) g f h w T L} {θ : M → ℝ} {Lenergy : ℝ}
    (hosc : z.IntrinsicCutoffOscillationBound θ Lenergy)
    (q : {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second})
    {a s P Q Jmax : ℝ} (ha : 0 < a) (hs : 0 < s) (hP : 0 ≤ P) (hQ : 0 < Q) (hJ : 0 ≤ Jmax)
    (hcover : z.IntrinsicChartCover q a s P Q Jmax) :
    let _ := regularLevelChartedSpace z.firstSmooth z.first z.firstRegular
    let _ := regularLevelIsManifold z.firstSmooth z.first z.firstRegular
    let gL := regularLevelMetric (g z.time) z.firstSmooth z.first z.firstRegular
    let hhL : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) ∞
        (fun x : {x : M // f z.time x = z.first} => h z.time x.1) :=
      z.secondSmooth.comp
        (contMDiff_regularLevelInclusion z.firstSmooth z.first z.firstRegular)
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2))
        {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second} :=
      regularLevelChartedSpace hhL z.second z.secondRegular
    let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second} :=
      regularLevelIsManifold hhL z.second z.secondRegular
    let gFiber : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second} :=
      regularLevelMetric gL hhL z.second z.secondRegular
    ∀ p : {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second},
      riemannianEDistOf gFiber q p < ENNReal.ofReal (s / 10) →
      |Real.exp (-θ p.1.1 / 4) - Real.exp (-θ q.1.1 / 4)| ≤
        ((Nat.floor (1 / (10 * a)) + 1 : ℕ) : ℝ) *
          RicciFlow.Analysis.Sobolev.twoDimensionalFourthMorreyConstant *
            (a * s) ^ (1 / 2 : ℝ) *
              (P ^ 2 * Q * ((1 / 256 : ℝ) * Jmax * Lenergy)) ^ (1 / 4 : ℝ) :=
  hosc q a s P Q Jmax ha hs hP hQ hJ hcover

end RicciFlow.Analysis.Manifold.Coarea
