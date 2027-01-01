/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.LocalPositivePowerEnergy
import CheegerColdingNaber.Analysis.Elliptic.RicciCutoffGap

/-! Intrinsic power-energy on nested balls using actual Ricci cutoffs. -/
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

/-- Local Ricci control constructs the cutoff for the scalar reverse Poincare
estimate. Both power mass and power-gradient energy are genuinely integrable. -/
theorem integral_closedBall_rpow_gradient_le_of_local_ricci
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {a b p κ : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2) (hp : 2 ≤ p) (hκ : 0 ≤ κ)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (riemannianBallOf g o 2))
    (hpos : ∀ x ∈ riemannianBallOf g o 2, 0 < f x)
    (hsub : ∀ x ∈ riemannianBallOf g o 2, -κ * f x ≤ laplacian (LeviCivita g) g f x) :
    IntegrableOn (fun x => f x ^ p) (riemannianClosedBallOf g o ((a + b) / 2))
      (riemannianVolumeMeasure I M g) ∧
    IntegrableOn (normGradSqFun g (fun y => f y ^ (p / 2))) (riemannianClosedBallOf g o a)
      (riemannianVolumeMeasure I M g) ∧
    (∫ x in riemannianClosedBallOf g o a, normGradSqFun g (fun y => f y ^ (p / 2)) x
      ∂riemannianVolumeMeasure I M g) ≤
      (Analysis.ricciCutoffGapBound (Module.finrank ℝ E) / (b - a) ^ 2 + p * κ) *
        ∫ x in riemannianClosedBallOf g o ((a + b) / 2), f x ^ p
          ∂riemannianVolumeMeasure I M g := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hK : IsCompact (riemannianClosedBallOf g o ((a + b) / 2)) :=
    hg.closedEBall_isCompact o _
  have hKU : riemannianClosedBallOf g o ((a + b) / 2) ⊆ riemannianBallOf g o 2 := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (by norm_num : (0 : ℝ) < 2)).mpr (by linarith))
  obtain ⟨φ, hφ, _, hφs, hφr, hφone, _, hφl⟩ :=
    exists_smooth_ricci_cutoff_between_radii g hg hn o ha hab hb hRic
  exact setIntegral_rpow_gradient_le_of_local_cutoff g
    (hg.closedEBall_isCompact o a).measurableSet hK
    (isOpen_lt (continuous_riemannianEDist g o) continuous_const) hKU hf hpos hφ hφs
    (fun x => (hφr x).1) (fun x => (hφr x).2) hφone hp hκ hsub (fun x _ => by
      have hh := hφl x
      rw [laplacian_levi_eq g hφ x] at hh
      exact hh)
end DifferentialGeometry
