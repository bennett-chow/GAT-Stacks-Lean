/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.SmoothConfigurations
import RicciFlow.Geometry.Comparison.SmoothVolumeRatio

/-! An exact open contract for the positive-tolerance form of Theorem 4.1.
The comparison model has sectional curvature -delta, matching the actual
Ricci bound; the source's inconsistent curvature-sign notation is corrected. -/

noncomputable section
open Manifold
open scoped Manifold ContDiff NNReal
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
universe u

/-- Almost volume cone implies almost metric cone, with the relative pinching
from the source and no noncollapse hypothesis. The ratio uses actual Riemannian
volume. The output is compact closed-ball GH symmetry in the canonical complete
intrinsic metric. This proposition is an open proof obligation. -/
def AlmostVolumeConeTheorem (n : ℕ) : Prop :=
  ∀ hn : 0 < n, ∀ ε : ℝ, 0 < ε →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 n) M)]
      [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g) (p : M),
      letI : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by simp; omega⟩
      RicciBoundedBelow g (-((n : ℝ) - 1) * δ) →
      (1 - δ) * (smoothVolumeRatio g (-δ) p 1).toReal ≤
        (smoothVolumeRatio g (-δ) p 2).toReal →
      IsSmoothQuantitativelySymmetric g hg 0 ε 1 p

end CheegerJiangNaber
