import IndexTheory.Topology.BoundaryModel
import IndexTheory.Tensor.PullbackContraction
import IndexTheory.Tensor.TopFormOrientation
import IndexTheory.Integration.MetricVolumeForm
import IndexTheory.Algebra.NormalContraction
import DifferentialGeometry.Geometry.Boundary.EuclideanHalfSpaceOrientation
import DifferentialGeometry.Geometry.Boundary.SurfaceMeasure

/-!
# Outward-normal boundary volume and orientation

The boundary form is constructed by inserting the actual unit outward normal
into ambient metric volume and restricting the other arguments by the actual
boundary inclusion. Its induced orientation therefore fixes the outward-first
sign before any integral identity is stated.
-/

open Bundle Manifold Set Module
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

noncomputable section

namespace IndexTheory

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]

local notation "J" => 𝓡∂ (n + 1)
local notation "B" => BoundaryManifold J M
local notation "JB" => HasSmoothBoundary.boundaryModel J

/-- The actual outward-first hypersurface volume form, before choosing a
boundary orientation. -/
def boundaryVolumeForm (g : SmoothRiemannianMetric J M)
    (o : ManifoldOrientation J M (n + 1)) : DifferentialForm JB B n :=
  DifferentialForm.pullbackContraction (boundaryInclusion J M) boundaryInclusion_contMDiff
    (outwardNormal g) (outwardNormal_contMDiff g) (metricVolumeForm g o)

@[simp]
theorem boundaryVolumeForm_apply (g : SmoothRiemannianMetric J M)
    (o : ManifoldOrientation J M (n + 1)) (x : B) :
    boundaryVolumeForm g o x =
      ((metricVolumeFormAt g o (x : M)).curryLeft (outwardNormal g x)).compContinuousLinearMap
        (boundaryInclusionMfderiv x) := by
  change ((metricVolumeForm g o (x : M)).curryLeft (outwardNormal g x)).compContinuousLinearMap
    (boundaryInclusionMfderiv x) = _
  rw [metricVolumeForm_apply]

private theorem outwardNormal_not_mem_range (g : SmoothRiemannianMetric J M) (x : B) :
    outwardNormal g x ∉ LinearMap.range (boundaryInclusionMfderiv x).toLinearMap := by
  rintro ⟨w, hw⟩
  have hh := outwardNormal_orthogonal_to_boundary g x w
  change boundaryInclusionMfderiv x w = outwardNormal g x at hw
  rw [hw, outwardNormal_norm_one] at hh
  exact one_ne_zero hh

/-- The constructed boundary top form never vanishes. -/
theorem boundaryVolumeForm_ne_zero (g : SmoothRiemannianMetric J M)
    (o : ManifoldOrientation J M (n + 1)) (x : B) : boundaryVolumeForm g o x ≠ 0 := by
  obtain ⟨b, hb, hbo⟩ := exists_pos_metricOrthonormalBasis g o (x : M) (Nat.succ_pos n)
  have hv : metricVolumeFormAt g o (x : M) ≠ 0 := by
    intro hz
    have hh := metricVolumeFormAt_apply_basis g o (x : M) b hb hbo
    rw [hz] at hh
    exact zero_ne_one hh
  rw [boundaryVolumeForm_apply]
  exact topForm_curryLeft_comp_ne_zero (by
    change finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1
    simp) _ hv _ (dincl_injective x)
    (finBasisOfFinrankEq ℝ (TangentSpace JB x) (by
      change finrank ℝ (EuclideanSpace ℝ (Fin ((n + 1) - 1))) = n
      simp)) _
    (outwardNormal_not_mem_range g x)

/-- The boundary orientation determined by the actual outward unit normal. -/
def boundaryOrientation (g : SmoothRiemannianMetric J M)
    (o : ManifoldOrientation J M (n + 1)) : ManifoldOrientation JB B n :=
  (boundaryVolumeForm g o).orientation (by
    change finrank ℝ (EuclideanSpace ℝ (Fin ((n + 1) - 1))) = n
    simp) (boundaryVolumeForm_ne_zero g o)

/-- The sign of a boundary basis is exactly the sign of the ambient metric
volume evaluated on the outward normal followed by that basis. -/
theorem boundaryOrientation_basis_iff (g : SmoothRiemannianMetric J M)
    (o : ManifoldOrientation J M (n + 1)) (x : B)
    (b : Basis (Fin n) ℝ (TangentSpace JB x)) :
    b.orientation = (boundaryOrientation g o).orientation x ↔
      0 < metricVolumeFormAt g o (x : M)
        (Matrix.vecCons (outwardNormal g x) (fun i => boundaryInclusionMfderiv x (b i))) := by
  have h := (boundaryVolumeForm g o).basis_orientation_eq_iff (by
    change finrank ℝ (EuclideanSpace ℝ (Fin ((n + 1) - 1))) = n
    simp) (boundaryVolumeForm_ne_zero g o) x b
  rw [boundaryVolumeForm_apply] at h
  exact h

/-- The restricted contraction is the actual normal component times the
constructed outward-first boundary form. -/
theorem boundary_contraction_eq_flux (g : SmoothRiemannianMetric J M)
    (o : ManifoldOrientation J M (n + 1)) (x : B) (v : TangentSpace J (x : M)) :
    ((metricVolumeFormAt g o (x : M)).curryLeft v).compContinuousLinearMap
        (boundaryInclusionMfderiv x) =
      g.inner (x : M) (outwardNormal g x) v • boundaryVolumeForm g o x := by
  rw [boundaryVolumeForm_apply]
  exact topForm_curryLeft_comp_eq_normal_coefficient (by
    change finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1
    simp) (by
    change finrank ℝ (EuclideanSpace ℝ (Fin ((n + 1) - 1))) = n
    simp) _ _
    (dincl_injective x) _ (g.inner (x : M) (outwardNormal g x))
    (outwardNormal_norm_one g x) (outwardNormal_orthogonal_to_boundary g x) v

/-- The outward-normal construction is exactly the canonical volume form of
 the induced boundary metric and the constructed boundary orientation. -/
theorem boundaryVolumeForm_eq_metricVolumeForm [NeZero n]
    (g : SmoothRiemannianMetric J M) (o : ManifoldOrientation J M (n + 1)) :
    boundaryVolumeForm g o = metricVolumeForm (inducedMetric g) (boundaryOrientation g o) := by
  classical
  apply ContMDiffSection.ext
  intro x
  obtain ⟨b, hb, hbo⟩ := exists_pos_metricOrthonormalBasis (inducedMetric g)
    (boundaryOrientation g o) x (Nat.pos_of_ne_zero (NeZero.ne n))
  let L := boundaryInclusionMfderiv x
  let ν := outwardNormal g x
  let C := normalFirstBasis (show finrank ℝ (TangentSpace J (x : M)) = n + 1 by
    change finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1
    simp)
    L (dincl_injective x) b ν (outwardNormal_not_mem_range g x)
  have hC : (C : Fin (n + 1) → TangentSpace J (x : M)) =
      Matrix.vecCons ν (fun i => L (b i)) := by
    funext i
    exact normalFirstBasis_apply _ L (dincl_injective x) b ν
      (outwardNormal_not_mem_range g x) i
  have hmetric (i j : Fin (n + 1)) :
      g.inner (x : M) (C i) (C j) = if i = j then 1 else 0 := by
    rw [hC]
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simpa [ν] using outwardNormal_norm_one g x
      | succ j =>
        change g.inner (x : M) (outwardNormal g x) (boundaryInclusionMfderiv x (b j)) =
          if (0 : Fin (n + 1)) = j.succ then 1 else 0
        have hne : (0 : Fin (n + 1)) ≠ j.succ := by
          intro h
          have hh := congrArg Fin.val h
          change 0 = j.val + 1 at hh
          omega
        simpa only [hne, ite_false] using
          outwardNormal_orthogonal_to_boundary g x (b j)
    | succ i =>
      cases j using Fin.cases with
      | zero => simpa [ν, L] using inner_dincl_outwardNormal g x (b i)
      | succ j =>
        simpa only [Matrix.cons_val_succ, Fin.succ_inj, inducedMetric_inner_apply] using hb i j
  have hGram : Matrix.of (fun i j => g.inner (x : M) (C i) (C j)) = 1 := by
    ext i j
    exact hmetric i j
  have heval := metricVolumeFormAt_apply_basis_eq_signed_sqrt_det g o (x : M) C
  rw [hGram, Matrix.det_one, Real.sqrt_one, mul_one] at heval
  have hbpos : 0 < boundaryVolumeForm g o x b :=
    ((boundaryVolumeForm g o).basis_orientation_eq_iff (by
      change finrank ℝ (EuclideanSpace ℝ (Fin ((n + 1) - 1))) = n
      simp)
      (boundaryVolumeForm_ne_zero g o) x b).mp hbo
  have hbeval : boundaryVolumeForm g o x b = 1 := by
    have he : boundaryVolumeForm g o x b = metricVolumeFormAt g o (x : M) C := by
      rw [boundaryVolumeForm_apply, hC]
      rfl
    rw [he] at hbpos ⊢
    split_ifs at heval with hpos
    · exact heval
    · rw [heval] at hbpos
      norm_num at hbpos
  rw [metricVolumeForm_apply]
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  rw [(boundaryVolumeForm g o x).toAlternatingMap.eq_smul_basis_det b,
    (metricVolumeFormAt (inducedMetric g) (boundaryOrientation g o) x).toAlternatingMap.eq_smul_basis_det b]
  change boundaryVolumeForm g o x b • b.det =
    metricVolumeFormAt (inducedMetric g) (boundaryOrientation g o) x b • b.det
  rw [hbeval, metricVolumeFormAt_apply_basis _ _ x b hb hbo]

end IndexTheory
