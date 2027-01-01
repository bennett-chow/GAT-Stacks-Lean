/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Entropy.SlicePerelmanV
import DifferentialGeometry.Topology.Manifold.ContMDiffLogarithm
import DifferentialGeometry.Geometry.Curvature.RicciRestriction
import DifferentialGeometry.Geometry.Operator.Restriction
import DifferentialGeometry.Geometry.Operator.Pullback
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalPullback
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross

/-! # Naturality of the actual Perelman potential and Harnack density -/
set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Entropy
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [T2Space N] [SigmaCompactSpace N]

open DifferentialGeometry.PDE.RicciFlow.Entropy

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- The pinned potential of a positive smooth density is a smooth scalar function. -/
theorem contMDiff_perelmanPotential {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hpos : ∀ x, 0 < u x) {τ : ℝ} (hτ : 0 < τ) (d : ℕ) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (perelmanPotential d τ u) := by
  rw [perelmanPotential_eq_neg_log hτ hpos]
  apply contMDiffOn_univ.mp
  exact (hu.contMDiffOn.log (fun x _ => (hpos x).ne')).neg.sub contMDiffOn_const

/-- The actual Harnack density commutes with the same local metric pullback.
The potential is defined from the same pulled scalar density. -/
theorem slicePerelmanV_localPull
    (g : SmoothRiemannianMetric I N) (Φ : M → N)
    (hΦ : IsLocalDiffeomorph I I ∞ Φ) (u : N → ℝ)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hpos : ∀ x, 0 < u x)
    {τ : ℝ} (hτ : 0 < τ) (x : M) :
    slicePerelmanV (localPullMetric g Φ hΦ) (u ∘ Φ) τ x =
      slicePerelmanV g u τ (Φ x) := by
  let f := perelmanPotential (Module.finrank ℝ E) τ u
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := contMDiff_perelmanPotential hu hpos hτ _
  have heq : perelmanPotential (Module.finrank ℝ E) τ (u ∘ Φ) = f ∘ Φ := rfl
  dsimp only [slicePerelmanV]
  rw [heq, laplacian_localPull_of_contMDiffOn g Φ hΦ isOpen_univ
    hf.contMDiffOn x (mem_univ _), metricScalarAt_localPull]
  have hnorm := normGradSqFun_localPull g Φ hΦ f x (hf.mdifferentiableAt (by simp))
  change (localPullMetric g Φ hΦ).inner x
      (gradientFun (localPullMetric g Φ hΦ) (f ∘ Φ) x)
      (gradientFun (localPullMetric g Φ hΦ) (f ∘ Φ) x) =
    g.inner (Φ x) (gradientFun g f (Φ x)) (gradientFun g f (Φ x)) at hnorm
  rw [hnorm]
  rfl

omit [SigmaCompactSpace M] in
/-- Restricting the actual metric and density to an original open domain
preserves the actual Harnack density pointwise. -/
theorem slicePerelmanV_restrictOpen
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) (u : M → ℝ)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hpos : ∀ x, 0 < u x)
    {τ : ℝ} (hτ : 0 < τ) (x : U) :
    slicePerelmanV (g.restrictOpen U) (fun y : U => u y.val) τ x =
      slicePerelmanV g u τ x.val := by
  let f := perelmanPotential (Module.finrank ℝ E) τ u
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := contMDiff_perelmanPotential hu hpos hτ _
  have heq : perelmanPotential (Module.finrank ℝ E) τ (fun y : U => u y.val) =
      fun y : U => f y.val := rfl
  dsimp only [slicePerelmanV]
  rw [heq, laplacian_restrictOpen g U f hf x,
    DifferentialGeometry.CheegerGromovCompactness.metricScalarAt_restrictOpen,
    gradientFun_restrictOpen g U f x (hf.mdifferentiableAt (by simp)),
    SmoothRiemannianMetric.restrictOpen_inner]
  simp only [restrictOpenTangentField_apply]
  rfl

end RicciFlow.Analysis.Entropy
