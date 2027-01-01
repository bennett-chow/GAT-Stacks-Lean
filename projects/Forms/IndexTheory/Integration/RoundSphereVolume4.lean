import IndexTheory.Integration.SphereRadialIntegral
import DifferentialGeometry.Geometry.Metric.Sphere.Round.Metric
import IndexTheory.Algebra.NormalContraction

/-! # Actual round-volume normalization of the unit three-sphere -/
noncomputable section
open Manifold Metric Set Module DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff InnerProductSpace
namespace IndexTheory

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
private instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

/-- The actual outward radial form is the volume form of the induced round metric. -/
theorem metricVolumeForm_roundSphere_three :
    metricVolumeForm (roundMetric (E := E4) (n := 3)) (sphereOrientation 3 (by decide)) =
      DifferentialForm.pullback (Subtype.val : S3 → E4) contMDiff_coe_sphere
        (DifferentialForm.radial (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.continuousDet) := by
  let g := roundMetric (E := E4) (n := 3)
  let o := sphereOrientation 3 (by decide)
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  let oe := ManifoldOrientation.modelSpace e.toBasis.orientation (by simp)
  let α : DifferentialForm (𝓡 3) S3 3 := DifferentialForm.pullback (Subtype.val : S3 → E4) contMDiff_coe_sphere
    (DifferentialForm.radial e.toBasis.continuousDet)
  apply ContMDiffSection.ext
  intro x
  obtain ⟨b, hb, hbo⟩ := exists_pos_metricOrthonormalBasis g o x (by decide)
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] E4 :=
    mvfderiv (𝓡 3) (Subtype.val : S3 → E4) x
  have hL : Function.Injective L := injective_mvfderiv_subtypeVal_sphere (n := 3) x
  have horth (v : EuclideanSpace ℝ (Fin 3)) : ⟪(x : E4), L v⟫_ℝ = 0 := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    rw [← range_mvfderiv_subtypeVal (n := 3) x]
    exact ⟨v, rfl⟩
  have hnorm : ⟪(x : E4), (x : E4)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
    norm_num
  have hnot : (x : E4) ∉ LinearMap.range L.toLinearMap := by
    rintro ⟨v, hv⟩
    have h := horth v
    change L v = (x : E4) at hv
    rw [hv, hnorm] at h
    exact one_ne_zero h
  let C := normalFirstBasis (by simp : finrank ℝ E4 = 3 + 1) L hL b (x : E4) hnot
  have hC : ⇑C = Matrix.vecCons (x : E4) (fun i => L (b i)) := by
    funext i
    exact normalFirstBasis_apply _ L hL b (x : E4) hnot i
  have hCon (i j : Fin 4) : (euclideanMetric (E := E4)).inner (x : E4) (C i) (C j) =
      if i = j then 1 else 0 := by
    change inner ℝ (C i) (C j) = _
    rw [hC]
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simpa only [Matrix.cons_val_zero, ite_true] using hnorm
      | succ j =>
        have hne : (0 : Fin 4) ≠ j.succ := by
          intro h
          have hh := congrArg Fin.val h
          change 0 = j.val + 1 at hh
          omega
        simpa only [Matrix.cons_val_zero, Matrix.cons_val_succ, hne, ite_false] using horth (b j)
    | succ i =>
      cases j using Fin.cases with
      | zero => simpa only [Matrix.cons_val_succ, Matrix.cons_val_zero, real_inner_comm,
          Fin.succ_ne_zero, ite_false] using horth (b i)
      | succ j =>
        simp only [Matrix.cons_val_succ, Fin.succ_inj]
        change g.inner x (b i) (b j) = if i = j then 1 else 0
        exact hb i j
  have hCpos : C.orientation = oe.orientation (x : E4) := by
    apply ((e.toBasis.orientation_eq_iff_det_pos C).mpr ?_).symm
    rw [hC]
    exact (sphereOrientation_characterization 3 (by decide) x b).mp hbo
  have he : metricVolumeFormAt euclideanMetric oe (x : E4) = e.toBasis.continuousDet :=
    (metricVolumeForm_apply _ _ _).symm.trans
      (congrArg (fun α => α (x : E4)) (metricVolumeForm_euclidean e))
  have hdet : e.toBasis.continuousDet (Matrix.vecCons (x : E4) (fun i => L (b i))) = 1 := by
    rw [← hC, ← he]
    exact metricVolumeFormAt_apply_basis _ _ _ C hCon hCpos
  change metricVolumeForm g o x = α x
  rw [metricVolumeForm_apply]
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  rw [(metricVolumeFormAt g o x).toAlternatingMap.eq_smul_basis_det b,
    (α x).toAlternatingMap.eq_smul_basis_det b]
  change metricVolumeFormAt g o x b • b.det = α x b • b.det
  rw [metricVolumeFormAt_apply_basis g o x b hb hbo]
  congr 1
  exact hdet.symm

end IndexTheory
