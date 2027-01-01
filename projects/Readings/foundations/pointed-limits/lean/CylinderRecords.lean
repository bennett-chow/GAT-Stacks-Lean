/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Regularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Product
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Stationary
import DifferentialGeometry.Geometry.Curvature.Sphere.ConstCurvature
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import DifferentialGeometry.Geometry.Curvature.ScalarSectional
import Mathlib.Topology.Instances.AddCircle.Defs

/-! # A shrinking sphere times a fixed circle at its scalar records -/

noncomputable section
set_option autoImplicit false

namespace RicciFlow.CylinderRecords

open Set Filter Bundle Manifold Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow
open scoped ContDiff Manifold Topology

abbrev SphereTwo := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
abbrev CircleOne := sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
local notation "I₂" => 𝓡 2
local notation "I₁" => 𝓡 1

private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩

private abbrev g₂ := roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
private abbrev g₁ := roundMetric (E := EuclideanSpace ℝ (Fin 2)) (n := 1)

private def sphereScale (T t : ℝ) : ℝ := if t < T then 2 * (T - t) else 1

private theorem sphereScale_pos (T t : ℝ) : 0 < sphereScale T t := by
  unfold sphereScale
  split_ifs with ht
  · positivity
  · exact one_pos

private def sphereFamily (T t : ℝ) : SmoothRiemannianMetric I₂ SphereTwo :=
  scaleMetric (sphereScale T t) (sphereScale_pos T t) g₂

private theorem shrinkingSphere_solves {T : ℝ} (hT : 0 < T) :
    IsSolutionOn ({base.metric := sphereFamily T} :
      SolutionOn (I := I₂) (M := SphereTwo) (RealTimeInterval.closedOpen 0 T hT)) := by
  apply solutionOn_of_joint hT
  · intro x₀ i j
    let U := (trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace I₂) x₀).baseSet
    have hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I₂) 𝓘(ℝ) ∞
        (fun p : ℝ × SphereTwo => Tensor.Coordinates.chartGramMatrix g₂ x₀ p.2 i j)
        (Ico 0 T ×ˢ U) :=
      (Tensor.Coordinates.chartGramMatrix_entry_contMDiffOn g₂ x₀ i j).comp
        contMDiffOn_snd fun _ hp => hp.2
    have ha : ContMDiffOn (𝓘(ℝ, ℝ).prod I₂) 𝓘(ℝ) ∞
        (fun p : ℝ × SphereTwo => 2 * (T - p.1)) (Ico 0 T ×ˢ U) :=
      contMDiffOn_const.mul (contMDiffOn_const.sub contMDiffOn_fst)
    apply (ha.mul hg).congr
    intro p hp
    simp [Tensor.Coordinates.chartGramMatrix_apply, sphereFamily, scaleMetric_inner,
      sphereScale, hp.1.2]
  · intro t ht x v w
    have hd : HasDerivAt (fun s : ℝ => 2 * (T - s) * g₂.inner x v w)
        ((2 * (0 - 1)) * g₂.inner x v w) t :=
      (((hasDerivAt_const t T).sub (hasDerivAt_id t)).const_mul 2).mul_const _
    have he : (fun s : ℝ => (sphereFamily T s).inner x v w) =ᶠ[𝓝 t]
        fun s => 2 * (T - s) * g₂.inner x v w := by
      filter_upwards [gt_mem_nhds ht.2] with s hs
      simp [sphereFamily, scaleMetric_inner, sphereScale, hs]
    apply HasDerivAt.hasDerivWithinAt
    convert hd.congr_of_eventuallyEq he using 1
    rw [sphereFamily, ricciTensor_scaleMetric, roundMetric_ricciTensor]
    norm_num

/-- The sphere shrinks while the round circle of radius a keeps its metric. -/
def closedProductFlow {T : ℝ} (hT : 0 < T) {a : ℝ} (ha : 0 < a) :
    SolutionOn (I := (𝓡 2).prod (𝓡 1)) (M := SphereTwo × CircleOne)
      (RealTimeInterval.closedOpen 0 T hT) :=
  let S : SolutionOn (I := I₂) (M := SphereTwo) (RealTimeInterval.closedOpen 0 T hT) :=
    {base.metric := sphereFamily T}
  S.prod (SolutionOn.const (scaleMetric (a ^ 2) (sq_pos_of_pos ha) g₁) _)

/-- On the actual closed product the metric solves Ricci flow, including all
the regularity fields in the library's solution predicate. -/
theorem closedProductFlow_isSolution {T a : ℝ} (hT : 0 < T) (ha : 0 < a) :
    IsSolutionOn (closedProductFlow hT ha) := by
  apply isSolutionOn_prod _ (shrinkingSphere_solves hT)
  apply isSolutionOn_const_of_ricciTensor_eq_zero
  intro x v w
  rw [ricciTensor_scaleMetric, roundMetric_ricciTensor]
  norm_num
-- End of closedProductFlow_isSolution

private theorem twoSphere_scalar (x : SphereTwo) : metricScalarAt g₂ x = 2 := by
  have h := metricScalarAt_of_constant_sectional g₂ x 1 (fun u v => by
    rw [roundMetric_sec_value, one_mul]
    ring)
  rw [h, finrank_euclideanSpace_fin]
  norm_num

/-- The scalar is spatially constant and its product with the remaining time
is exactly one. In particular every positive time is a scalar record. -/
theorem closedProduct_scalar {T a : ℝ} (hT : 0 < T) (ha : 0 < a)
    {t : ℝ} (ht : t < T) (x : SphereTwo × CircleOne) :
    (closedProductFlow hT ha).scalar t x = (T - t)⁻¹ := by
  change metricScalarAt ((sphereFamily T t).prod _) x = _
  rw [metricScalarAt_productMetric, sphereFamily, metricScalarAt_scaleMetric,
    twoSphere_scalar, metricScalarAt_eq_zero_of_finrank_le_one _ (by simp) x.2,
    sphereScale, ite_eq_left ht, add_zero]
  field_simp
-- End of closedProduct_scalar

/-- Any rescaling at a scalar record has the same spherical factor on every
backward slice, and circle squared lengths are multiplied by Q. -/
theorem closedProduct_rescaled_pairing {T a t : ℝ} (hT : 0 < T) (ha : 0 < a) (ht : t < T)
    (s : ℝ) (hs : s ≤ 0) (x : SphereTwo) (z : CircleOne)
    (v w : TangentSpace I₂ x) (b c : TangentSpace I₁ z) :
    let Q := (closedProductFlow hT ha).scalar t (x, z)
    Q * ((closedProductFlow hT ha).base.metric (t + s / Q)).inner (x, z) (v, b) (w, c) =
      2 * (1 - s) * g₂.inner x v w + Q * a ^ 2 * g₁.inner z b c := by
  dsimp only
  rw [closedProduct_scalar hT ha ht]
  have hpos : 0 < (T - t)⁻¹ := inv_pos.mpr (sub_pos.mpr ht)
  have hu : t + s / (T - t)⁻¹ < T := by
    linarith [div_nonpos_of_nonpos_of_nonneg hs hpos.le]
  let u := t + s / (T - t)⁻¹
  let k := scaleMetric (a ^ 2) (sq_pos_of_pos ha) g₁
  change (T - t)⁻¹ * (((sphereFamily T u).prod k).inner (x,z) (v,b) (w,c)) = _
  rw [SmoothRiemannianMetric.prod_inner (sphereFamily T u) k (x,z) (v,b) (w,c)]
  change (T - t)⁻¹ * ((sphereFamily T u).inner x v w + k.inner z b c) = _
  rw [show (sphereFamily T u).inner x v w = 2 * (T - u) * g₂.inner x v w by
    rw [sphereFamily, scaleMetric_inner _ _ g₂ x v w, sphereScale, ite_eq_left hu]]
  rw [show k.inner z b c = a ^ 2 * g₁.inner z b c from
    scaleMetric_inner (a ^ 2) (sq_pos_of_pos ha) g₁ z b c]
  dsimp only [u]
  field_simp [sub_ne_zero.mpr ht.ne']
  ring
-- End of closedProduct_rescaled_pairing

/-- On a fixed bounded axial interval, reduction modulo the growing period
is eventually injective. The same interval radius can be used at every time. -/
theorem eventually_injOn_periodic_strip {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) (B : ℝ) :
    ∀ᶠ i in atTop, Set.InjOn (fun z : ℝ => (z : AddCircle (L i))) (Ioo (-B) B) := by
  filter_upwards [hL.eventually_gt_atTop (max 0 (2 * B))] with i hi
  let : Fact (0 < L i) := ⟨lt_of_le_of_lt (le_max_left _ _) hi⟩
  have hlen : 2 * B < L i := lt_of_le_of_lt (le_max_right _ _) hi
  intro x hx y hy hxy
  apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := L i) (a := -B)
    (x := x) (y := y) ⟨hx.1.le, by linarith [hx.2]⟩ ⟨hy.1.le, by linarith [hy.2]⟩).mp hxy
-- End of eventually_injOn_periodic_strip

end RicciFlow.CylinderRecords
