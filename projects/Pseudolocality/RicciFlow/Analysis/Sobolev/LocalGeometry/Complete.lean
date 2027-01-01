/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.LocalGeometry.CompleteSmooth
import RicciFlow.Analysis.Sobolev.LocalLipschitzExtension

/-! # Complete local Sobolev for compact locally Lipschitz tests -/
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Sobolev
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The geometric complete-manifold local Sobolev inequality extends to signed
compact chartwise locally Lipschitz tests through one common-support smoothing
sequence, preserving the actual gradient energy and every coefficient. -/
theorem complete_local_sobolev
    (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (2 * r)) (-κ))
    (d : ℕ) (hd : 2 < d) (hnd : Module.finrank ℝ E ≤ d) {f : M → ℝ}
    (hf : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target (f ∘ (extChartAt I α).symm))
    (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ riemannianBallOf g o r) :
    (∫ x, |f x| ^ (2 * (d : ℝ) / (d - 2)) ∂riemannianVolumeMeasure I M g) ^
        (((d : ℝ) - 2) / d) ≤
      (localSobolevConstant (Module.finrank ℝ E) d *
        Real.exp (localSobolevConstant (Module.finrank ℝ E) d * Real.sqrt κ * r) *
        r ^ 2 / ((riemannianVolumeMeasure I M g).real (riemannianBallOf g o r)) ^
          (2 / (d : ℝ))) *
        ((∫ x, normGradSqFun g f x ∂riemannianVolumeMeasure I M g) +
          (r⁻¹) ^ 2 * ∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M g) := by
  have hU : IsOpen (riemannianBallOf g o r) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hd' : (2 : ℝ) < d := by exact_mod_cast hd
  exact local_sobolev_of_smooth_tests g hU hd'
    (fun v hv hvc hvs => complete_local_sobolev_smooth g hc hn hκ hr o hRic d hd hnd
      hv hvc hvs) hf hfc hfs

end RicciFlow.Analysis.Sobolev
