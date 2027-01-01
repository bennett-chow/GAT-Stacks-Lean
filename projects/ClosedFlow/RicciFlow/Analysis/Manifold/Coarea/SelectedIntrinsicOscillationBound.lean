/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.SelectedPotentialIntrinsicOscillation

/-! # A named exact intrinsic oscillation proposition

This only names the dependent chart/ball conclusion of the checked analytic
producer. The theorem below proves that conclusion from the actual selected
fiber energy. No oscillation premise is introduced. Naming its full proposition
keeps dependent chart-instance binders out of closed-source specializations.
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

/-- The exact chart-metric and original-Gram premises and intrinsic-ball
oscillation conclusion of `cutoff_oscillation_le_on_intrinsic_ball`. -/
def RegularTimeTwoScalarFiber.IntrinsicCutoffOscillationBound
    {g : ℝ → SmoothRiemannianMetric I M} {f h : ℝ → M → ℝ}
    {w : ℝ → M → ℝ≥0∞} {T : ℝ} {L : ℝ≥0∞}
    (z : RegularTimeTwoScalarFiber (n := 2) g f h w T L) (θ : M → ℝ)
    (Lenergy : ℝ) : Prop :=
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
    ∀ (q : {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second}) (a s P Q Jmax : ℝ),
      0 < a → 0 < s → 0 ≤ P → 0 < Q → 0 ≤ Jmax →
      (∀ x : {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second},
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
            (spatialTwoScalarGram (g z.time) (f z.time) (h z.time) y.1.1).det ≤ Jmax)) →
      ∀ p : {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second},
        riemannianEDistOf gFiber q p < ENNReal.ofReal (s / 10) →
        |Real.exp (-θ p.1.1 / 4) - Real.exp (-θ q.1.1 / 4)| ≤
          ((Nat.floor (1 / (10 * a)) + 1 : ℕ) : ℝ) *
            RicciFlow.Analysis.Sobolev.twoDimensionalFourthMorreyConstant *
              (a * s) ^ (1 / 2 : ℝ) *
                (P ^ 2 * Q * ((1 / 256 : ℝ) * Jmax * Lenergy)) ^ (1 / 4 : ℝ)

/-- The named full conclusion is DERIVED from actual coarea energy through
induced-gradient projection, chart metric/volume transfer, physical Morrey and
the compact-component finite intrinsic chain. -/
theorem RegularTimeTwoScalarFiber.intrinsicCutoffOscillationBound
    {g : ℝ → SmoothRiemannianMetric I M} {f h : ℝ → M → ℝ}
    {w : ℝ → M → ℝ≥0∞} {T : ℝ} {L : ℝ≥0∞}
    (z : RegularTimeTwoScalarFiber (n := 2) g f h w T L) {θ : M → ℝ}
    (hθ : ContMDiff I 𝓘(ℝ, ℝ) ∞ θ)
    (hw : ∀ x, w z.time x = ENNReal.ofReal
      (normGradSqFun (g z.time) θ x ^ 2 * Real.exp (-θ x)))
    {Lenergy : ℝ} (hLenergy : 0 ≤ Lenergy) (hL : L ≤ ENNReal.ofReal Lenergy) :
    z.IntrinsicCutoffOscillationBound θ Lenergy :=
  z.cutoff_oscillation_le_on_intrinsic_ball hθ hw hLenergy hL

end RicciFlow.Analysis.Manifold.Coarea
