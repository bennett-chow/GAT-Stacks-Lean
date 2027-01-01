/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicCutoffPartition

/-! # Actual cutoff charts retained for coframe averaging

This data records the finite inverse charts and literal normalized cutoff
weights, including their total differential bound. Keeping the same witnesses
allows the atlas and its later torsion estimate to use exactly the same data.
-/

noncomputable section
open Bundle Set Function Filter TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- A finite smooth inverse-chart family for the actual exponential cutoff.
Its fields are source geometry, weights and derivative control; no corrected
coframe, overlap compatibility, flatness or torsion conclusion is stored. -/
structure IntrinsicCutoffChart (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) g) (p : M) (R ρ : ℝ) (q : M) where
  /-- Distinct inverse branches remain distinct indices. -/
  branches : Finset (Metric.ball (0 : E) R)
  /-- The neighborhood on which these branches are defined. -/
  domain : Set M
  /-- Actual inverse charts of the exponential map restricted to the ball. -/
  inverseChart : Metric.ball (0 : E) R → OpenPartialHomeomorph (Metric.ball (0 : E) R) M
  /-- The neighborhood is open. -/
  isOpen_domain : IsOpen domain
  /-- It contains the point indexing this local chart. -/
  basepoint_mem : q ∈ domain
  /-- Global forward-map identity, common inverse domain and smooth inverse branch. -/
  branch_data : ∀ x ∈ branches,
    (fun z : Metric.ball (0 : E) R => intrinsicFramedExp g hEnorm p z) = inverseChart x ∧
    domain ⊆ (inverseChart x).target ∧
    ContMDiffOn I 𝓘(ℝ, E) ∞ (fun y => ((inverseChart x).symm y : E)) domain
  /-- Distinct branch neighborhoods are disjoint. -/
  disjoint_sources : (branches : Set (Metric.ball (0 : E) R)).PairwiseDisjoint
    (fun x => (inverseChart x).source)
  /-- Every actual nonzero cutoff contribution is captured. -/
  capture_support : ∀ z : Metric.ball (0 : E) R,
    Real.radialSmoothCutoff ρ (z : E) ≠ 0 → intrinsicFramedExp g hEnorm p z ∈ domain →
      ∃ x ∈ branches, z ∈ (inverseChart x).source
  /-- The literal normalized fiber-sum weights are smooth. -/
  smooth_weight : ∀ i : branches, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y =>
    Real.radialSmoothCutoff ρ ((inverseChart i).symm y : E) /
      fiberSum (intrinsicFramedExp g hEnorm p) (Real.radialSmoothCutoff ρ) y) domain
  /-- Every normalized weight is nonnegative on the neighborhood. -/
  weight_nonneg : ∀ y ∈ domain, ∀ i : branches,
    0 ≤ Real.radialSmoothCutoff ρ ((inverseChart i).symm y : E) /
      fiberSum (intrinsicFramedExp g hEnorm p) (Real.radialSmoothCutoff ρ) y
  /-- The actual normalized weights sum to one. -/
  weight_sum : ∀ y ∈ domain,
    (∑ i : branches, Real.radialSmoothCutoff ρ ((inverseChart i).symm y : E) /
      fiberSum (intrinsicFramedExp g hEnorm p) (Real.radialSmoothCutoff ρ) y) = 1
  /-- The original metric differential bound for these same literal weights. -/
  weight_derivative : ∀ y ∈ domain, ∀ T : E →L[ℝ] TangentSpace I y,
    (∀ v : E, g.inner y (T v) (T v) ≤ ‖v‖^2) →
    (∑ i : branches, ‖(mvfderiv I (fun z =>
      Real.radialSmoothCutoff ρ ((inverseChart i).symm z : E) /
        fiberSum (intrinsicFramedExp g hEnorm p) (Real.radialSmoothCutoff ρ) z) y).comp T‖) ≤
          4 * Real.radialSmoothCutoffDerivativeConstant * (10 : ℝ)^Module.finrank ℝ E / ρ

/-- Actual compactness, diameter and metric comparison construct the retained
cutoff chart. The normalized sum also guarantees that its branch type is nonempty. -/
theorem exists_intrinsicCutoffChart [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (p : M) {ρ L R : ℝ}
    (hL : 0 ≤ L) (hρ : 0 < ρ) (hscale : 4 * L ≤ ρ) (hρR : ρ + L < R)
    (hdiam : ∀ x y : M, Manifold.riemannianEDist I x y ≤ ENNReal.ofReal L)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
    (hmetric : ∀ x ∈ Metric.ball (0 : E) R, ∀ v w : E,
      G.inner x v w = intrinsicFrameMetric g hEnorm p x v w)
    (hcomp : ∀ x ∈ Metric.ball (0 : E) R, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖^2 ≤ G.inner x v v ∧ G.inner x v v ≤ 2 * ‖v‖^2)
    (q : M) : Nonempty (IntrinsicCutoffChart g hEnorm p R ρ q) := by
  obtain ⟨s, W, b, hW, hq, hb, hd, hc, hw, hpart⟩ :=
    exists_intrinsicFramedExp_cutoff_partition (V := E)
      g hEnorm G p hL hρ hscale hρR hdiam hloc hmetric hcomp q
  exact ⟨⟨s, W, b, hW, hq, hb, hd, hc, hw,
    fun y hy => (hpart y hy).1, fun y hy => (hpart y hy).2.1,
    fun y hy => (hpart y hy).2.2⟩⟩

namespace IntrinsicCutoffChart
variable {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm (I := I) g}
  {p q : M} {R ρ : ℝ} (C : IntrinsicCutoffChart g hEnorm p R ρ q)

/-- Each retained chart contains a branch, since its actual weights sum to one. -/
theorem nonempty_branches : Nonempty C.branches := by
  classical
  by_contra h
  have : IsEmpty C.branches := not_nonempty_iff.mp h
  have hs := C.weight_sum q C.basepoint_mem
  simp at hs

/-- The literal normalized cutoff weight for a retained inverse branch. -/
def weight (i : C.branches) (x : M) : ℝ :=
  Real.radialSmoothCutoff ρ ((C.inverseChart i).symm x : E) /
    fiberSum (intrinsicFramedExp g hEnorm p) (Real.radialSmoothCutoff ρ) x

end IntrinsicCutoffChart
end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
