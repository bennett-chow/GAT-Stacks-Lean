import IndexTheory.Topology.ScaledPartialBallChart
import DifferentialGeometry.Topology.Manifold.Orientation

/-! # Positive orientation survives the actual chart dilation -/
noncomputable section
open Set Metric Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry
namespace DifferentialGeometry.Topology.BallChart
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
local notation "En" => EuclideanSpace ℝ (Fin n)

/-- Positive rescaling of the coordinates preserves the original chart's
orientation, with its derivative and point map unchanged except for dilation. -/
theorem ofScaledPartialDiffeomorph_preservesOrientation
    (c : PartialDiffeomorph (𝓡 n) I En M ∞)
    (oE : Orientation ℝ En (Fin n)) (o : ManifoldOrientation I M n)
    (hc : ∀ x (hx : x ∈ c.source), Orientation.map (Fin n)
      ((c.isLocalDiffeomorphAt (𝓡 n) I ∞ hx).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        oE = o.orientation (c x))
    {r : ℝ} (hr : 0 < r) (hB : closedBall (0 : En) (2*r) ⊆ c.source)
    (x : En) (hx : x ∈ (ofScaledPartialDiffeomorph c hr hB).chart.source) :
    Orientation.map (Fin n)
      (((ofScaledPartialDiffeomorph c hr hB).chart.isLocalDiffeomorphAt (𝓡 n) I ∞ hx).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv oE =
      o.orientation ((ofScaledPartialDiffeomorph c hr hB).chart x) := by
  let L := (LinearEquiv.smulOfNeZero ℝ En r hr.ne').toContinuousLinearEquiv
  have hxc : r • x ∈ c.source := hx.2
  let A : En ≃L[ℝ] E := (c.isLocalDiffeomorphAt (𝓡 n) I ∞ hxc).mfderivToContinuousLinearEquiv (by simp)
  have hder : (((ofScaledPartialDiffeomorph c hr hB).chart.isLocalDiffeomorphAt (𝓡 n) I ∞ hx).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv = L.toLinearEquiv.trans A.toLinearEquiv := by
    ext v
    change mfderiv (𝓡 n) I (c ∘ L) x v =
      mfderiv (𝓡 n) I c (L x) (L v)
    erw [mfderiv_comp_apply (f := (L : En → En)) (g := (c : En → M)) x
      (c.mdifferentiableAt (by simp) hxc)
      ((L.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)) v,mfderiv_eq_fderiv]
    change mfderiv (𝓡 n) I c (L x) (fderiv ℝ L x v) = _
    rw [L.hasFDerivAt.fderiv]
    rfl
  have hL : Orientation.map (Fin n) L.toLinearEquiv oE = oE := by
    apply (Orientation.map_eq_iff_det_pos oE L.toLinearEquiv (by simp)).mpr
    change 0 < LinearMap.det (r • (LinearMap.id : En →ₗ[ℝ] En))
    rw [LinearMap.det_smul,LinearMap.det_id,mul_one]
    exact pow_pos hr _
  rw [hder]
  erw [← DifferentialGeometry.VectorBundle.map_orientation_trans_between]
  erw [hL]
  exact hc (r • x) hxc

end DifferentialGeometry.Topology.BallChart
