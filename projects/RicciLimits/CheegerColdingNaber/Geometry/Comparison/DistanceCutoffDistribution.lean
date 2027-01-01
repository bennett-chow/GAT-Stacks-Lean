/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.UpperEnergyCutoff
import CheegerColdingNaber.Geometry.Comparison.DistanceCutoffViscosity
import DifferentialGeometry.Geometry.Operator.Laplacian.Minimum
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity

/-! Actual radial cutoffs have a proved distributional Laplacian lower bound. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian Geometry.Riemannian.VolumeComparison Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


variable [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] [T2Space M] [SigmaCompactSpace M]

/-- The actual distance-profile cutoff has a proved lower distributional Laplacian
bound under local Ricci control, including its cut-locus singularities. -/
theorem neg_distance_cutoff_isLaplacianLEDistributionalOn
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {R q : ℝ} (hR : 0 < R) (hq : 0 ≤ q)
    (hRic : Geometry.Riemannian.VolumeComparison.ricciBoundedBelowOn g
      (riemannianBallOf g o (3 * R)) (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) :
    IsLaplacianLEDistributionalOn g
      (fun y => -CutoffProfile.value ((riemannianEDistOf g o y).toReal / R))
      (fun _ => CutoffProfile.derivBound / R *
        (2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / R +
          ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q) + CutoffProfile.derivBound / R ^ 2) univ := by
  have hc := distance_profile_cutoff_compact_lipschitz g hg o hR
  let L : ℝ≥0 := ⟨CutoffProfile.derivBound / R,
    div_nonneg CutoffProfile.derivBound_nonneg hR.le⟩
  have hL : ENNReal.ofReal (CutoffProfile.derivBound / R) = (L : ENNReal) := by
    change ENNReal.ofReal (L : ℝ) = (L : ENNReal)
    exact ENNReal.ofReal_coe_nnreal
  apply neg_isLaplacianLEDistributionalOn_of_upper_tests g
    (L := L) (fun x y => by simpa only [hL] using hc.2.2.2.2 x y) hc.1
  intro x ψ hψ hm
  exact laplacian_upper_test_distance_cutoff_ge_of_local_ricci g hg o hR hq hRic hψ hm

end DifferentialGeometry
