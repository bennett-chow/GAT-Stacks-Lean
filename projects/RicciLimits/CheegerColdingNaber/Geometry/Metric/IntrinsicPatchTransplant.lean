/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.HausdorffPatchTransplant
import CheegerColdingNaber.Geometry.Metric.IntrinsicRealizationExtension
import CheegerColdingNaber.Geometry.Metric.RealizationPatchGradient

/-! Constructed source functions preserve local target slope bounds. -/
noncomputable section
open Bundle Manifold Set Filter Metric
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
open Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [ConnectedSpace M]

/-- Construct an actual global source function from buffered target slope
bounds on separated regions. The same function is close through the original
realization and has the smaller actual gradient bound inside each region. -/
theorem exists_intrinsic_hausdorff_patch_transplant
    (g : SmoothRiemannianMetric I M) {U : Set M}
    {Z ι : Type*} [MetricSpace Z] (e : U → Z)
    (he : ∀ x y, edist (e x) (e y) = riemannianEDistOf g (x : M) (y : M))
    {F : Z → ℝ} {A d : ℝ≥0} (hF : LipschitzWith A F) (hd : 0 < d)
    {S : Set Z} (hS : IsCompact S) (hne : S.Nonempty)
    (hfin : hausdorffEDist (range e) S ≠ ⊤)
    (z : ι → Z) (r R : ι → ℝ) (K : ι → ℝ≥0) (hKA : ∀ j, K j ≤ A)
    (hmargin : ∀ j, r j + hausdorffDist (range e) S ≤ R j)
    (hlocal : ∀ j, LipschitzOnWith (K j) F (S ∩ closedBall (z j) (R j)))
    (hsep : ∀ j k, j ≠ k → ∀ x ∈ range e ∩ closedBall (z j) (r j),
      ∀ y ∈ range e ∩ closedBall (z k) (r k), (d : ℝ) ≤ dist x y) :
    ∃ u : M → ℝ,
      (∀ x y, edist (u x) (u y) ≤
        ((A + 2 * (2 * A * (hausdorffDist (range e) S).toNNReal) / d : ℝ≥0) : ℝ≥0∞) *
          riemannianEDistOf g x y) ∧
      (∀ x : U, |u x - F (e x)| ≤ 2 * (A : ℝ) * hausdorffDist (range e) S) ∧
      ∀ j (x : U), U ∈ 𝓝 (x : M) → e x ∈ ball (z j) (r j) →
        normGradSqFun g u x ≤ (K j : ℝ) ^ 2 := by
  obtain ⟨G, Gs, hG, hGs, heq, hclose⟩ :=
    hF.exists_hausdorff_patch_transplant hd hS hne hfin z r R K hKA hmargin hlocal hsep
  obtain ⟨u, hu, huG⟩ := exists_intrinsic_lipschitz_extension_of_realization g e he hG
  refine ⟨u, hu, fun x => by rw [huG x]; exact hclose (e x), ?_⟩
  intro j x hx hxr
  apply normGradSqFun_le_of_realization_patch g e he
    (F := Gs j) (N := ball (z j) (r j)) _ x hx
    (isOpen_ball.mem_nhds hxr) (hGs j).1.lipschitzOnWith
  intro y hy
  rw [huG y]
  exact heq j (e y) ⟨mem_range_self y, ball_subset_closedBall hy⟩
end DifferentialGeometry
