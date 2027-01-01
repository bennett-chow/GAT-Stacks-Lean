import IndexTheory.Topology.OpenDiffeomorphAmbient
import DifferentialGeometry.Topology.Manifold.Orientation

/-! # Derivative and orientation of the ambient open diffeomorphism -/
noncomputable section
open Set Manifold TopologicalSpace
open scoped Manifold ContDiff Topology
open DifferentialGeometry
namespace Diffeomorph
variable {E F H H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  {U : Opens M} {V : Opens N}

/-- The ambient chart has exactly the derivative of the given map on its open domain. -/
theorem mfderiv_toAmbientPartialDiffeomorph (Φ : U ≃ₘ⟮I,J⟯ V) (hU : Nonempty U)
    (x : U) (v : TangentSpace I x) :
    mfderiv I J (Φ.toAmbientPartialDiffeomorph hU) x.val v = mfderiv I J Φ x v := by
  have he : (fun y : U => (Φ.toAmbientPartialDiffeomorph hU) y.val) =
      fun y : U => (Φ y).val := funext (Φ.toAmbientPartialDiffeomorph_apply hU)
  have h := mfderiv_restrict_open (I := I) (J := J) (Φ.toAmbientPartialDiffeomorph hU) U x
  rw [he,mfderiv_subtypeVal_comp] at h
  exact congrArg (fun L => L v) h.symm

/-- Positive orientation is retained by the canonical ambient chart. -/
theorem toAmbientPartialDiffeomorph_preservesOrientation
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold I ∞ M] [IsManifold J ∞ N] {n : ℕ}
    (Φ : U ≃ₘ⟮I,J⟯ V) (hU : Nonempty U)
    (oM : ManifoldOrientation I M n) (oN : ManifoldOrientation J N n)
    (hΦ : Φ.preservesOrientation (oM.restrictOpen U) (oN.restrictOpen V))
    (x : U) :
    Orientation.map (Fin n)
      (((Φ.toAmbientPartialDiffeomorph hU).isLocalDiffeomorphAt I J ∞ (by
        rw [Φ.toAmbientPartialDiffeomorph_source]; exact x.property)).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv (oM.orientation x.val) =
      oN.orientation ((Φ.toAmbientPartialDiffeomorph hU) x.val) := by
  have hmap : (((Φ.toAmbientPartialDiffeomorph hU).isLocalDiffeomorphAt I J ∞ (by
        rw [Φ.toAmbientPartialDiffeomorph_source]; exact x.property)).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv = (Φ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv := by
    ext v
    exact Φ.mfderiv_toAmbientPartialDiffeomorph hU x v
  rw [hmap]
  have h := hΦ x
  change Orientation.map (Fin n) (Φ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
    (oM.orientation x.val) = oN.orientation (Φ x).val at h
  rw [Φ.toAmbientPartialDiffeomorph_apply hU x]
  exact h

end Diffeomorph
