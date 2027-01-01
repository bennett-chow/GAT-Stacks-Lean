/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.LocalCompactPowerEnergy
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.RicciCutoffGap

/-! Geometrically constructed compact power tests on nested Ricci-controlled balls. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor0SBundle Integral.Measure Integral.DivergenceTheorem Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Local Ricci bounds construct an actual smooth compact power test agreeing
with the half power on the inner closed ball, with controlled mass and energy. -/
theorem exists_compact_power_test_of_local_ricci
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {a b p κ : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2) (hp : 2 ≤ p) (hκ : 0 ≤ κ)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (riemannianBallOf g o 2))
    (hpos : ∀ x ∈ riemannianBallOf g o 2, 0 < f x)
    (hsub : ∀ x ∈ riemannianBallOf g o 2, -κ * f x ≤ laplacian (LeviCivita g) g f x) :
    ∃ ψ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ riemannianClosedBallOf g o ((a + b) / 2) ∧ (∀ x, 0 ≤ ψ x) ∧
      EqOn ψ (fun x => f x ^ (p / 2)) (riemannianClosedBallOf g o a) ∧
      IntegrableOn (fun x => f x ^ p) (riemannianClosedBallOf g o ((a + b) / 2))
        (riemannianVolumeMeasure I M g) ∧
      Integrable (normGradSqFun g ψ) (riemannianVolumeMeasure I M g) ∧
      (∫ x, ψ x ^ 2 ∂riemannianVolumeMeasure I M g) ≤
        ∫ x in riemannianClosedBallOf g o ((a + b) / 2), f x ^ p
          ∂riemannianVolumeMeasure I M g ∧
      (∫ x, normGradSqFun g ψ x ∂riemannianVolumeMeasure I M g) ≤
        (Analysis.ricciCutoffGapBound (Module.finrank ℝ E) / (b - a) ^ 2 + p * κ / 2) *
          ∫ x in riemannianClosedBallOf g o ((a + b) / 2), f x ^ p
            ∂riemannianVolumeMeasure I M g := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hK := hg.closedEBall_isCompact o ((a + b) / 2)
  have hKU : riemannianClosedBallOf g o ((a + b) / 2) ⊆ riemannianBallOf g o 2 := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (by norm_num : (0 : ℝ) < 2)).mpr (by linarith))
  obtain ⟨φ, hφ, _, hφs, hφr, hφone, hφg, _⟩ :=
    exists_smooth_ricci_cutoff_between_radii g hg hn o ha hab hb hRic
  obtain ⟨hψ, hψc, hψs, hψ0, hW, hE, hmass, henergy⟩ :=
    local_cutoff_rpow_test_energy g hK
      (isOpen_lt (continuous_riemannianEDist g o) continuous_const) hKU hf hpos hφ hφs
      (fun x => (hφr x).1) (fun x => (hφr x).2) hp hκ hsub (fun x _ => hφg x)
  refine ⟨fun x => φ x * f x ^ (p / 2), hψ, hψc, hψs, hψ0, ?_, hW, hE, hmass, henergy⟩
  intro x hx
  change φ x * f x ^ (p / 2) = _
  rw [hφone hx, one_mul]
end DifferentialGeometry
