/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.CommonTimeTwoScalarFibers
import RicciFlow.Analysis.Manifold.Coarea.TwoScalarFiberEnergy
import RicciFlow.Analysis.Manifold.Coarea.SelectedPotentialEnergy
import RicciFlow.Analysis.Manifold.IntrinsicChartMorrey

/-! # Intrinsic-ball oscillation on the actual selected regular fiber

The actual reciprocal-Gram fiber energy supplies intrinsic cutoff-gradient
energy on each genuine partial chart. Uniform chart metric bounds and
intrinsic-ball coverage remain explicit geometric inputs, together with an
UPPER bound for the original Gram Jacobian. Energy transport, local Morrey,
compact component selection and the finite intrinsic chain are derived.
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

/-- On the SAME actual selected fiber, uniform genuine chart geometry and
an upper original Gram Jacobian bound give oscillation on the WHOLE intrinsic
`s/10` ball. The intrinsic energy, chart derivative energy, local Morrey bound,
compact component and finite intrinsic chain are derived, not supplied. No
connectedness of the complete selected fiber is assumed. -/
theorem RegularTimeTwoScalarFiber.cutoff_oscillation_le_on_intrinsic_ball
    {g : ℝ → SmoothRiemannianMetric I M} {f h : ℝ → M → ℝ}
    {w : ℝ → M → ℝ≥0∞} {T : ℝ} {L : ℝ≥0∞}
    (z : RegularTimeTwoScalarFiber (n := 2) g f h w T L) {θ : M → ℝ}
    (hθ : ContMDiff I 𝓘(ℝ, ℝ) ∞ θ)
    (hw : ∀ x, w z.time x = ENNReal.ofReal
      (normGradSqFun (g z.time) θ x ^ 2 * Real.exp (-θ x)))
    {Lenergy : ℝ} (hLenergy : 0 ≤ Lenergy) (hL : L ≤ ENNReal.ofReal Lenergy) :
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
                (P ^ 2 * Q * ((1 / 256 : ℝ) * Jmax * Lenergy)) ^ (1 / 4 : ℝ) := by
  intro instFirstChart instFirstManifold instFirstCompact gL hhL
    instSecondChart instSecondManifold instSecondCompact gFiber
  let _ := instFirstChart
  let _ := instFirstManifold
  let _ := instFirstCompact
  let _ := instSecondChart
  let _ := instSecondManifold
  let _ := instSecondCompact
  intro q a s P Q Jmax ha hs hP hQ hJmax hchart p hp
  have hi₁ := contMDiff_regularLevelInclusion z.firstSmooth z.first z.firstRegular
  have hi₂ := contMDiff_regularLevelInclusion hhL z.second z.secondRegular
  have hu : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) ∞
      (fun x : {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second} =>
        Real.exp (-θ x.1.1 / 4)) := by
    simpa only [Function.comp_def] using
      Real.contDiff_exp.contMDiff.comp ((hθ.comp (hi₁.comp hi₂)).neg.div_const 4)
  apply RicciFlow.Analysis.Manifold.intrinsic_ball_oscillation_le_of_local_chart_energy
    gFiber hu q ha hs hP hQ
    (mul_nonneg (mul_nonneg (by norm_num) hJmax) hLenergy) ?_ hp
  intro x hx
  obtain ⟨Φ, hzero, hsource, hcover, hlower, hupper, hjac⟩ := hchart x hx
  refine ⟨Φ, hzero, hsource, hcover, hlower, hupper, ?_⟩
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨Metric.ball 0 (2 * (a * s)), Metric.isOpen_ball⟩
  have hA : MeasurableSet (Φ '' Metric.ball 0 (2 * (a * s))) := by
    simpa only [U, TopologicalSpace.Opens.coe_mk] using
      (image_opens_isOpen Φ (U := U) hsource).measurableSet
  have he := z.cutoff_fourth_energy_le hθ hw hA hjac
  calc
    _ ≤ (ENNReal.ofReal (1 / 256 : ℝ) * ENNReal.ofReal Jmax) * L := he
    _ ≤ (ENNReal.ofReal (1 / 256 : ℝ) * ENNReal.ofReal Jmax) *
        ENNReal.ofReal Lenergy := mul_le_mul_right hL _
    _ = _ := by rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num) hJmax),
      ENNReal.ofReal_mul (by norm_num)]

end RicciFlow.Analysis.Manifold.Coarea
