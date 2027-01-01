/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.CommonTimeTwoScalarFibers
import RicciFlow.Analysis.Manifold.Coarea.TwoScalarFiberEnergy
import RicciFlow.Analysis.Manifold.Coarea.SelectedPotentialEnergy
import RicciFlow.Analysis.Manifold.ChartMorrey

/-! # Actual cutoff-gradient energy on the selected regular fiber

Both inclusions and their induced metrics are constructed from the selected
levels. Their composition is proved isometric. Positivity of the original
Gram Jacobian follows from successive regularity. The only geometric bound
required on a patch is an UPPER bound for that Jacobian.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Integration.Measure
open DifferentialGeometry.Geometry.Measure
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Analysis.Manifold.Coarea
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 2))) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance {X : Type*} [TopologicalSpace X] (p : X → Prop) :
    MeasurableSpace {x : X // p x} := borel _
private local instance {X : Type*} [TopologicalSpace X] (p : X → Prop) :
    BorelSpace {x : X // p x} := ⟨rfl⟩

/-- Actual cutoff oscillation on a chart of the SAME selected regular
fiber. Its intrinsic cutoff energy is proved from the selected coarea energy;
only an actual chart and its two metric bounds and upper original Jacobian
bound are geometric inputs. No oscillation or chart-energy premise occurs. -/
theorem RegularTimeTwoScalarFiber.cutoff_oscillation_le_in_partial_chart
    {g : ℝ → SmoothRiemannianMetric I M} {f h : ℝ → M → ℝ}
    {w : ℝ → M → ℝ≥0∞} {T : ℝ} {L : ℝ≥0∞}
    (z : RegularTimeTwoScalarFiber g f h w T L) {θ : M → ℝ}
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
    let hhL : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, ℝ) ∞
        (fun x : {x : M // f z.time x = z.first} => h z.time x.1) :=
      z.secondSmooth.comp
        (contMDiff_regularLevelInclusion z.firstSmooth z.first z.firstRegular)
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin n))
        {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second} :=
      regularLevelChartedSpace hhL z.second z.secondRegular
    let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
        {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second} :=
      regularLevelIsManifold hhL z.second z.secondRegular
    let _ : CompactSpace {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second} :=
      isCompact_iff_compactSpace.mp
        (isClosed_eq (z.secondSmooth.continuous.comp continuous_subtype_val)
          continuous_const).isCompact
    let gFiber : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second} :=
      regularLevelMetric gL hhL z.second z.secondRegular
    ∀ (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin 2))
        {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second} ∞),
    ∀ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r →
    Metric.ball c (2 * r) ⊆ Φ.source →
    ∀ (P Q Jmax : ℝ), 0 ≤ P → 0 < Q → 0 ≤ Jmax →
    (∀ a ∈ Metric.ball c (2 * r), ∀ v, ‖v‖ ^ 2 ≤ Q * gFiber.inner (Φ a)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Φ a v)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Φ a v)) →
    (∀ a ∈ Metric.ball c (2 * r), ∀ v, gFiber.inner (Φ a)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Φ a v)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Φ a v) ≤ P * ‖v‖ ^ 2) →
    (∀ x ∈ Φ '' Metric.ball c (2 * r), Real.sqrt
      (spatialTwoScalarGram (g z.time) (f z.time) (h z.time) x.1.1).det ≤ Jmax) →
    ∀ a b : EuclideanSpace ℝ (Fin 2),
      a ∈ Metric.ball c r → b ∈ Metric.ball c r →
      |Real.exp (-θ (Φ a).1.1 / 4) - Real.exp (-θ (Φ b).1.1 / 4)| ≤
        RicciFlow.Analysis.Sobolev.twoDimensionalFourthMorreyConstant * r ^ (1 / 2 : ℝ) *
          (P ^ 2 * Q * ((1 / 256 : ℝ) * Jmax * Lenergy)) ^ (1 / 4 : ℝ) := by
  intro instFirstChart instFirstManifold instFirstCompact gL hhL
    instSecondChart instSecondManifold instSecondCompact gFiber
  let _ := instFirstChart
  let _ := instFirstManifold
  let _ := instFirstCompact
  let _ := instSecondChart
  let _ := instSecondManifold
  let _ := instSecondCompact
  intro Φ c r hr hsource P Q Jmax hP hQ hJmax hlower hupper hjac a b ha hb
  let A := Φ '' Metric.ball c (2 * r)
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨Metric.ball c (2 * r), Metric.isOpen_ball⟩
  have hA : MeasurableSet A := by
    simpa only [A, U, TopologicalSpace.Opens.coe_mk] using
      (image_opens_isOpen Φ (U := U) hsource).measurableSet
  have hi₁ := contMDiff_regularLevelInclusion z.firstSmooth z.first z.firstRegular
  have hi₂ := contMDiff_regularLevelInclusion hhL z.second z.secondRegular
  have hu : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) ∞
      (fun x : {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second} =>
        Real.exp (-θ x.1.1 / 4)) := by
    simpa only [Function.comp_def] using
      Real.contDiff_exp.contMDiff.comp ((hθ.comp (hi₁.comp hi₂)).neg.div_const 4)
  have he := z.cutoff_fourth_energy_le hθ hw hA hjac
  have he' : (∫⁻ x in A, ENNReal.ofReal
      (normGradSqFun gFiber (fun x => Real.exp (-θ x.1.1 / 4)) x ^ 2)
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
          (M := {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second}) gFiber) ≤
      ENNReal.ofReal ((1 / 256 : ℝ) * Jmax * Lenergy) := by
    calc
      _ ≤ (ENNReal.ofReal (1 / 256 : ℝ) * ENNReal.ofReal Jmax) * L := he
      _ ≤ (ENNReal.ofReal (1 / 256 : ℝ) * ENNReal.ofReal Jmax) *
          ENNReal.ofReal Lenergy := mul_le_mul_right hL _
      _ = _ := by rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num) hJmax),
        ENNReal.ofReal_mul (by norm_num)]
  exact RicciFlow.Analysis.Manifold.oscillation_le_of_partial_chart_metric_bounds
    gFiber Φ hu c hr hsource hP hQ hlower hupper
    (mul_nonneg (mul_nonneg (by norm_num) hJmax) hLenergy) he' ha hb

end RicciFlow.Analysis.Manifold.Coarea
