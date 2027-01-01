/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.Energy
import RicciFlow.Analysis.Manifold.Coarea.SuperlevelDerivative

/-! # One regular-value set for the actual coarea energy and distribution derivative -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology ENNReal
namespace RicciFlow.Analysis.Manifold
open Coarea RicciFlow.Analysis.Integration.Measure
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Smooth compact nonnegative data have one compact null exceptional-value set
for the actual regular-value derivative and finite energy identity. All
geometric quantities are those of the input metric and scalar function. -/
theorem exists_compact_null_coarea_values (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    {A : ℝ} (hlo : ∀ x, 0 ≤ f x) (hhi : ∀ x, f x ≤ A) :
    ∃ N : Set ℝ, IsCompact N ∧ volume N = 0 ∧ 0 ∈ N ∧ A ∈ N ∧
      (∀ s ∉ N, ∀ x, f x = s → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) ∧
      (∀ s ∈ Ioo 0 A \ N,
        HasDerivAt (fun t => (riemannianVolumeMeasure (I := I) (M := M) g).real
          {x | t < f x})
          (-(∫ x in {x | f x = s},
            (Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)))⁻¹
              ∂riemannianHausdorffMeasure g n)) s) ∧
      IntegrableOn (fun s : ℝ => ∫ x in {x | f x = s},
        Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x))
          ∂riemannianHausdorffMeasure g n) (Ioo 0 A \ N) ∧
      (∫ x, g.inner x (gradientFun g f x) (gradientFun g f x)
        ∂riemannianVolumeMeasure (I := I) (M := M) g) =
        ∫ s in Ioo 0 A \ N, ∫ x in {x | f x = s},
          Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x))
            ∂riemannianHausdorffMeasure g n := by
  obtain ⟨N, hNc, hN, h0, hA, hreg, _⟩ := exists_compact_null_regular_values hf hc A
  obtain ⟨hi, he⟩ := integral_gradient_energy_regular_values g hf hc hlo hhi
    hNc.measurableSet hN h0 hA
  exact ⟨N, hNc, hN, h0, hA, hreg,
    fun s hs => hasDerivAt_superlevel_volume g hf hc hs.1.1 (hreg s hs.2), hi, he⟩

end RicciFlow.Analysis.Manifold
