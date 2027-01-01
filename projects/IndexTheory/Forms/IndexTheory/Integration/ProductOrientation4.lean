import IndexTheory.Topology.ModelOrientation
import IndexTheory.Integration.ProductVolume4
import DifferentialGeometry.Topology.Manifold.ProductOrientationCongruence

/-! # Radial-first products and the canonical time-first cylinder orientation -/

noncomputable section
open Manifold Module DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- Swapping radial-first coordinates to the standard spatial-first cylinder
preserves the canonical dt-before-space orientation. -/
theorem prodComm_preserves_timeFirstOrientation
    (g : SmoothRiemannianMetric (𝓡 3) M) (o : ManifoldOrientation (𝓡 3) M 3) :
    (Diffeomorph.prodComm 𝓘(ℝ, ℝ) (𝓡 3) ℝ M ∞).preservesOrientation
      (productOrientation 𝓘(ℝ, ℝ) (𝓡 3) (by decide) (by decide)
        (ManifoldOrientation.modelSpace (Basis.singleton (Fin 1) ℝ).orientation (by simp)) o)
      (timeFirstOrientation g o) := by
  intro z
  obtain ⟨b₀, hb, hbo⟩ := exists_pos_metricOrthonormalBasis g o z.2 (by decide)
  let b : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := b₀
  let a : Basis (Fin 1) ℝ ℝ := Basis.singleton (Fin 1) ℝ
  let c : Basis (Fin 4) ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) :=
    (a.prod b).reindex finSumFinEquiv
  let D : (ℝ × EuclideanSpace ℝ (Fin 3)) ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin 3) × ℝ) :=
    ((Diffeomorph.prodComm 𝓘(ℝ, ℝ) (𝓡 3) ℝ M ∞).mfderivToContinuousLinearEquiv (by simp) z).toLinearEquiv
  have hc : c.orientation =
      (productOrientation 𝓘(ℝ, ℝ) (𝓡 3) (by decide) (by decide)
        (ManifoldOrientation.modelSpace (Basis.singleton (Fin 1) ℝ).orientation (by simp)) o).orientation z :=
    (productTangentBasis_orientation_eq (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3)
      (x := z.1) (y := z.2) a b).symm.trans
      (productOrientation_characterization 𝓘(ℝ, ℝ) (𝓡 3) (by decide) (by decide) _ _
        z.1 z.2 a b rfl hbo)
  have hD (v : ℝ × EuclideanSpace ℝ (Fin 3)) : D v = (v.2, v.1) := by
    change mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡 3).prod 𝓘(ℝ, ℝ))
      (fun p : ℝ × M => (p.2, p.1)) z v = _
    rw [mfderiv_prodMk mdifferentiableAt_snd mdifferentiableAt_fst,
      mfderiv_snd, mfderiv_fst]
    rfl
  have hc0 : c 0 = (1, 0) := by
    change ((a.prod b).reindex finSumFinEquiv) (Fin.castAdd 3 (0 : Fin 1)) = _
    rw [Basis.reindex_apply, finSumFinEquiv_symm_apply_castAdd, Basis.prod_apply]
    simp [a]
  have hcs (j : Fin 3) : c j.succ = (0, b j) := by
    rw [show j.succ = Fin.natAdd 1 j by ext; simp [Nat.add_comm]]
    change ((a.prod b).reindex finSumFinEquiv) (Fin.natAdd 1 j) = _
    rw [Basis.reindex_apply, finSumFinEquiv_symm_apply_natAdd, Basis.prod_apply]
    rfl
  have hvec : ⇑(c.map D) = Fin.cons (α := fun _ => EuclideanSpace ℝ (Fin 3) × ℝ)
      (0, 1) (fun i => (b i, 0)) := by
    funext i
    rw [Basis.map_apply, hD]
    cases i using Fin.cases with
    | zero => rw [hc0]; rfl
    | succ j => rw [hcs]; rfl
  change Orientation.map (Fin 4) D _ = _
  rw [← hc, ← Basis.orientation_map]
  unfold timeFirstOrientation
  apply ((timeFirstForm (metricVolumeForm g o)).basis_orientation_eq_iff _ _
    (z.2, z.1) (c.map D)).mpr
  erw [hvec, timeFirstForm_apply_time_cons, metricVolumeForm_apply,
    metricVolumeFormAt_apply_basis g o z.2 b hb hbo]
  norm_num

end IndexTheory
