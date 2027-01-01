/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityLocalEnergyBound
import RicciFlow.VolumeDichotomy.ClosedRegularityKernels

/-! # Ordinary local energy from the original normalized pole-zero kernel -/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Finite energy in the specified original kernel, at its exact normalized
time t/q, yields finite ordinary local energy on every compact strict-past
band. No separately chosen kernel or coordinate moment appears. -/
theorem canonical_zero_pole_compact_gradient_energy_lt_top
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (μ : M → ℝ → Measure M)
    (hmin : HasMinimalRescaledPoleKernels hn μ) {q a b : ℝ}
    (hq : 0 < q) (hb : b < 0) (p : M) {C : Set M} (hC : IsCompact C)
    (τ : Measure (Icc a b)) (v : ℝ → M → ℝ) :
    let G := localSignScaledMetric hn q hq
    (∫⁻ t : Icc a b, ∫⁻ y, ENNReal.ofReal (normGradSqFun (G t.val) (v t.val) y)
      ∂μ p (t.val / q) ∂τ) < ⊤ →
    (∫⁻ t : Icc a b, ∫⁻ y in C, ENNReal.ofReal (normGradSqFun (G t.val) (v t.val) y)
      ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G 0) ∂τ) < ⊤ := by
  simpa only [transportedPoleMeasure_zero] using
    canonical_compact_gradient_energy_lt_top hn μ hmin hq hq hb p hC τ v

end RicciFlow.VolumeDichotomy
