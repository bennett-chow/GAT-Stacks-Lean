/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Topology.VectorBundle.Riemannian.Scaling
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Rescaling a Riemannian metric, its path lengths, and its distance

Constant positive scaling preserves the metric's regularity. The actual manifold
path length and Riemannian extended distance both scale by the square root. The
extended-distance theorem includes pairs without a connecting path. No unrelated
distance or measure is inserted into a geometric structure.

The definitions of length and distance agree with Chow, *Lectures on Differential
Geometry*, Chapter 7, `chow-lecture07.tex`, labels `eq: Length of path 1st` and
`distance d Riemannian`. Curvature and volume scaling are separate future work.
-/

open Bundle
open scoped Topology ContDiff Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, IsTopologicalAddGroup (E b)] [∀ b, ContinuousConstSMul ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- Positive constant scaling preserves the given regularity of a Riemannian metric. -/
noncomputable def rescale (g : ContMDiffRiemannianMetric IB n F E) (c : ℝ) (hc : 0 < c) :
    ContMDiffRiemannianMetric IB n F E where
  inner := (g.toRiemannianMetric.rescale c hc).inner
  symm := (g.toRiemannianMetric.rescale c hc).symm
  pos := (g.toRiemannianMetric.rescale c hc).pos
  isVonNBounded := (g.toRiemannianMetric.rescale c hc).isVonNBounded
  contMDiff := g.contMDiff.const_smul_section

/-- Forgetting regularity commutes with constant metric scaling. -/
theorem toRiemannianMetric_rescale (g : ContMDiffRiemannianMetric IB n F E)
    (c : ℝ) (hc : 0 < c) :
    (g.rescale c hc).toRiemannianMetric = g.toRiemannianMetric.rescale c hc := rfl

end Bundle.ContMDiffRiemannianMetric

namespace Manifold
open MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Constant positive scaling of the tangent metric scales the actual path length. -/
theorem pathELength_rescale (g : RiemannianMetric (fun x : M => TangentSpace I x))
    (c : ℝ) (hc : 0 < c) (γ : ℝ → M) (a b : ℝ) :
    (letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.rescale c hc⟩
     pathELength I γ a b) = ENNReal.ofReal (Real.sqrt c) *
      (letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g⟩
       pathELength I γ a b) := by
  simp only [pathELength_eq_lintegral_mfderiv_Icc, g.enorm_rescale c hc]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The canonical Riemannian extended distance scales by `√c` when the metric
is multiplied by a positive constant. This also covers different components. -/
theorem riemannianEDist_rescale (g : RiemannianMetric (fun x : M => TangentSpace I x))
    (c : ℝ) (hc : 0 < c) (x y : M) :
    (letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.rescale c hc⟩
     riemannianEDist I x y) = ENNReal.ofReal (Real.sqrt c) *
      (letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g⟩
       riemannianEDist I x y) := by
  simp only [riemannianEDist, g.enorm_rescale c hc,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h0 : ENNReal.ofReal (Real.sqrt c) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hc)).ne'
  simp_rw [ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
end Manifold
