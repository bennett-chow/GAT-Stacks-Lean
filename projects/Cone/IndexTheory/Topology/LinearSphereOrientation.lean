import IndexTheory.Topology.LinearSphereSmooth
import IndexTheory.Algebra.DeterminantRadialFrame
import DifferentialGeometry.Topology.Manifold.SphereOutwardFrameDictionary

/-! # The orientation sign of a normalized linear sphere diffeomorphism -/
noncomputable section
open Set Metric Manifold Module
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.LocalDegree
variable {n : ℕ}
private local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) := ⟨by simp⟩

/-- Normalization preserves the determinant sign of an invertible ambient linear map.
The full positive scaling factor is retained in the identity. -/
theorem sphereOutwardDeterminant_linearSphereDiffeomorph
    (A : EuclideanSpace ℝ (Fin (n+1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n+1)))
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)
    (b : Basis (Fin n) ℝ (TangentSpace (𝓡 n) x)) :
    let F := linearSphereDiffeomorph (n := n) (m := n) A
    let c := b.map (F.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
    sphereOutwardDeterminant n (F x) c =
      (‖A (x : EuclideanSpace ℝ (Fin (n+1)))‖⁻¹) ^ (n+1) *
        LinearMap.det A.toLinearMap * sphereOutwardDeterminant n x b := by
  dsimp only
  let F := linearSphereDiffeomorph (n := n) (m := n) A
  let c := b.map (F.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
  let inc : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 → EuclideanSpace ℝ (Fin (n+1)) := Subtype.val
  let G : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 → EuclideanSpace ℝ (Fin (n+1)) := fun v => A (inc v)
  let σ : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 → ℝ := fun v => ‖G v‖⁻¹
  have hG : ContMDiff (𝓡 n) (𝓡 (n+1)) ∞ G :=
    A.toContinuousLinearMap.contMDiff.comp contMDiff_coe_sphere
  have hn (v : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) : G v ≠ 0 :=
    mt A.map_eq_zero_iff.mp (ne_zero_of_mem_unit_sphere v)
  have hnorm : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ (fun v => ‖G v‖) :=
    fun v => (contDiffAt_norm ℝ (hn v)).contMDiffAt.comp v (hG v)
  have hσ : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ σ := hnorm.inv₀ (fun v => norm_ne_zero_iff.mpr (hn v))
  have hF : inc ∘ F = σ • G := by
    funext v
    exact linearSphereMap_apply A v
  have hGd (v : TangentSpace (𝓡 n) x) : mvfderiv (𝓡 n) G x v =
      A (mfderiv (𝓡 n) (𝓡 (n+1)) inc x v) := by
    have hc := mvfderiv_comp_apply x A.toContinuousLinearMap.mdifferentiableAt
      ((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp) x) v
    have hd : mvfderiv (𝓡 (n+1)) A (inc x) =
        (A : EuclideanSpace ℝ (Fin (n+1)) →L[ℝ] EuclideanSpace ℝ (Fin (n+1))) :=
      A.toContinuousLinearMap.mfderiv_eq
    exact hc.trans (congrArg (fun L => L (mfderiv (𝓡 n) (𝓡 (n+1)) inc x v)) hd)
  have hc (i : Fin n) : mfderiv (𝓡 n) (𝓡 (n+1)) inc (F x) (c i) =
      (mvfderiv (𝓡 n) σ x (b i)) • A (inc x) +
        σ x • A (mfderiv (𝓡 n) (𝓡 (n+1)) inc x (b i)) := by
    have hchain := mvfderiv_comp_apply x
      ((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp) (F x))
      (F.contMDiff.mdifferentiable (by simp) x) (b i)
    have hp := congrArg (fun L => L (b i))
      (mvfderiv_smul (hσ.mdifferentiable (by simp) x) (hG.mdifferentiable (by simp) x))
    simp only [_root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.smulRight_apply] at hp
    have hfder := congrArg (fun f => mvfderiv (𝓡 n) f x (b i)) hF
    have hv : σ x • mvfderiv (𝓡 n) G x (b i) +
        mvfderiv (𝓡 n) σ x (b i) • G x =
        mvfderiv (𝓡 n) σ x (b i) • A (inc x) +
          σ x • A (mfderiv (𝓡 n) (𝓡 (n+1)) inc x (b i)) := by
      rw [hGd]
      exact add_comm _ _
    exact hchain.symm.trans (hfder.trans (hp.trans hv))
  let e := (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis
  have hvec : (Fin.cons (inc (F x)) (fun i => mfderiv (𝓡 n) (𝓡 (n+1)) inc (F x) (c i))) =
      Fin.cons (α := fun _ => EuclideanSpace ℝ (Fin (n+1))) (σ x • A (inc x)) (fun i =>
        (mvfderiv (𝓡 n) σ x (b i)) • A (inc x) +
          σ x • A (mfderiv (𝓡 n) (𝓡 (n+1)) inc x (b i))) := by
    funext i
    refine Fin.cases ?_ (fun j => hc j) i
    exact linearSphereMap_apply A x
  change e.det (Fin.cons (inc (F x)) (fun i => mfderiv (𝓡 n) (𝓡 (n+1)) inc (F x) (c i))) = _
  rw [hvec, e.det_vecCons_smul_add _ _ _ (inv_ne_zero (norm_ne_zero_iff.mpr (hn x)))]
  have hcomp : (Fin.cons (α := fun _ => EuclideanSpace ℝ (Fin (n+1))) (A (inc x))
      (fun i => A (mfderiv (𝓡 n) (𝓡 (n+1)) inc x (b i)))) =
      A ∘ (Fin.cons (α := fun _ => EuclideanSpace ℝ (Fin (n+1))) (inc x)
        (fun i => mfderiv (𝓡 n) (𝓡 (n+1)) inc x (b i))) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  rw [hcomp]
  have hd := e.det_comp A.toLinearMap
    (Fin.cons (α := fun _ => EuclideanSpace ℝ (Fin (n+1))) (inc x)
      (fun i => mfderiv (𝓡 n) (𝓡 (n+1)) inc x (b i)))
  exact (congrArg (fun r : ℝ => (σ x) ^ (n+1) * r) hd).trans (mul_assoc _ _ _).symm

/-- A positive-determinant linear equivalence induces a sphere diffeomorphism
preserving the canonical outward orientation. -/
theorem linearSphereDiffeomorph_preservesOrientation
    (A : EuclideanSpace ℝ (Fin (n+1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n+1)))
    (hn : 1 ≤ n) (hA : 0 < LinearMap.det A.toLinearMap) :
    (linearSphereDiffeomorph (n := n) (m := n) A).preservesOrientation
      (sphereOrientation n hn) (sphereOrientation n hn) := by
  intro x
  let : NeZero n := ⟨by omega⟩
  let F := linearSphereDiffeomorph (n := n) (m := n) A
  let b := ((sphereOrientation n hn).orientation x).someBasis (by
    simpa only [Fintype.card_fin] using
      ((tangentSpaceCastModel (𝓡 n) x).toLinearEquiv.finrank_eq.trans finrank_euclideanSpace_fin).symm)
  have hb : b.orientation = (sphereOrientation n hn).orientation x := Orientation.someBasis_orientation _ _
  let c := b.map (F.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
  have hd := sphereOutwardDeterminant_linearSphereDiffeomorph A x b
  have hnorm : 0 < (‖A (x : EuclideanSpace ℝ (Fin (n+1)))‖⁻¹) ^ (n+1) :=
    pow_pos (inv_pos.mpr (norm_pos_iff.mpr (mt A.map_eq_zero_iff.mp (ne_zero_of_mem_unit_sphere x)))) _
  have hc : c.orientation = (sphereOrientation n hn).orientation (F x) :=
    (sphereOrientation_characterization n hn (F x) c).mpr
      (lt_of_lt_of_eq (mul_pos (mul_pos hnorm hA)
        ((sphereOrientation_characterization n hn x b).mp hb)) hd.symm)
  change Orientation.map (Fin n) (F.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
    ((sphereOrientation n hn).orientation x) = _
  rw [← hb, ← Basis.orientation_map]
  exact hc

/-- A negative-determinant linear equivalence induces a sphere diffeomorphism
reversing the canonical outward orientation. -/
theorem linearSphereDiffeomorph_preservesOrientation_opposite
    (A : EuclideanSpace ℝ (Fin (n+1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n+1)))
    (hn : 1 ≤ n) (hA : LinearMap.det A.toLinearMap < 0) :
    (linearSphereDiffeomorph (n := n) (m := n) A).preservesOrientation
      (sphereOrientation n hn) (sphereOrientation n hn).opposite := by
  intro x
  let : NeZero n := ⟨by omega⟩
  let F := linearSphereDiffeomorph (n := n) (m := n) A
  let b := ((sphereOrientation n hn).orientation x).someBasis (by
    simpa only [Fintype.card_fin] using
      ((tangentSpaceCastModel (𝓡 n) x).toLinearEquiv.finrank_eq.trans finrank_euclideanSpace_fin).symm)
  have hb : b.orientation = (sphereOrientation n hn).orientation x := Orientation.someBasis_orientation _ _
  let c := b.map (F.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
  have hd := sphereOutwardDeterminant_linearSphereDiffeomorph A x b
  have hnorm : 0 < (‖A (x : EuclideanSpace ℝ (Fin (n+1)))‖⁻¹) ^ (n+1) :=
    pow_pos (inv_pos.mpr (norm_pos_iff.mpr (mt A.map_eq_zero_iff.mp (ne_zero_of_mem_unit_sphere x)))) _
  have hneg : sphereOutwardDeterminant n (F x) c < 0 :=
    lt_of_eq_of_lt hd (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hnorm hA)
      ((sphereOrientation_characterization n hn x b).mp hb))
  have hc : c.orientation = -((sphereOrientation n hn).orientation (F x)) := by
    apply (Orientation.ne_iff_eq_neg _ _ (by
      simpa only [Fintype.card_fin] using
        ((tangentSpaceCastModel (𝓡 n) (F x)).toLinearEquiv.finrank_eq.trans finrank_euclideanSpace_fin).symm)).mp
    intro he
    exact (not_lt_of_ge hneg.le) ((sphereOrientation_characterization n hn (F x) c).mp he)
  change Orientation.map (Fin n) (F.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
    ((sphereOrientation n hn).orientation x) = _
  rw [← hb, ← Basis.orientation_map]
  exact hc

end DifferentialGeometry.LocalDegree
