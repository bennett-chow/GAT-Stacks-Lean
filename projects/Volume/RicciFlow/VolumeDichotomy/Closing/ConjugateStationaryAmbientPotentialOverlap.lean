/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryCalibrationTransport
import RicciFlow.Geometry.Operator.Gradient.Affine

/-! # One ambient potential gives the actual common function germ on model overlaps -/

noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff
namespace RicciFlow.VolumeDichotomy.Closing

/-- Pullbacks of the SAME ambient scalar agree on the genuine model overlap.
In particular the scalar may be the literal normalized negative logarithm of
one nonterminal density; neither normalization nor density is reselected. -/
theorem ambient_potential_overlap_germ
    {X M N : Type*} [TopologicalSpace X] [TopologicalSpace M] [TopologicalSpace N] [Nonempty N]
    {j : N → X} (hj : Topology.IsOpenEmbedding j) {e : M → X} (he : Continuous e)
    (F : X → ℝ) {x : M} (hx : e x ∈ range j) :
    (F ∘ e) =ᶠ[𝓝 x]
      ((F ∘ j) ∘ ((hj.toOpenPartialHomeomorph j).symm ∘ e)) := by
  let H := hj.toOpenPartialHomeomorph j
  have target : H.target = range j := hj.toOpenPartialHomeomorph_target j
  have openU : IsOpen (e ⁻¹' range j) := hj.isOpen_range.preimage he
  filter_upwards [openU.mem_nhds hx] with y hy
  have back : j (H.symm (e y)) = e y :=
    by simpa only [H] using hj.toOpenPartialHomeomorph_right_inv j hy
  simp only [Function.comp_apply]
  rw [back]

section Metric
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M N X : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [Nonempty N] [ChartedSpace H' N] [IsManifold J ∞ N] [TopologicalSpace X]

/-- The original ambient potential itself supplies the common germ needed by
metric transport. Its target differentiability and calibration are derived. -/
theorem ambient_potential_calibration_on_model_overlap_of_shifted_gradient
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {j : N → X} (hj : Topology.IsOpenEmbedding j) {e : M → X} (he : Continuous e)
    (F : X → ℝ) {x : M} (hx : e x ∈ range j)
    (localMap : IsLocalDiffeomorphAt I J ∞
      ((hj.toOpenPartialHomeomorph j).symm ∘ e) x)
    (inner : ∀ v w : TangentSpace I x,
      g.inner x v w = h.inner (((hj.toOpenPartialHomeomorph j).symm ∘ e) x)
        (mfderiv I J ((hj.toOpenPartialHomeomorph j).symm ∘ e) x v)
        (mfderiv I J ((hj.toOpenPartialHomeomorph j).symm ∘ e) x w))
    (smooth : MDifferentiableAt I 𝓘(ℝ, ℝ) (F ∘ e) x) {τ W : ℝ}
    (bound : τ * normGradSqFun g (fun y => (F ∘ e) y - W) x ≤ (F ∘ e) x - W) :
    let y := ((hj.toOpenPartialHomeomorph j).symm ∘ e) x
    MDifferentiableAt J 𝓘(ℝ, ℝ) (F ∘ j) y ∧
      τ * normGradSqFun h (F ∘ j) y ≤ (F ∘ j) y - W := by
  dsimp only
  exact calibration_transport_of_local_metric_overlap g h localMap inner
    (ambient_potential_overlap_germ hj he F hx) smooth
    (by simpa only [normGradSqFun_sub_const g smooth W] using bound)

end Metric
end RicciFlow.VolumeDichotomy.Closing
