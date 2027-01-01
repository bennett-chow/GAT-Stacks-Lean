import Continuation.SignatureMetricJets.All
import Continuation.SignatureNormalGramJets.Power

/-! The original radial Jacobi pairing is time squared times the original normal Gram entry. -/
noncomputable section
open Bundle Filter Set Manifold
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open Exponential NormalCoordinates DifferentialGeometry.Tensor.Coordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem radial_scaled_time
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) (t : ℝ)
    (ht : (show TangentSpace I p from t • x) ∈ expDomain g p) :
    (radialJacobiField g p x w t : E) = t • radialJacobiField g p (t • x) w 1 := by
  let D : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) I
    (fun v : E => expMap g p (show TangentSpace I p from v)) (t • x)
  have h₁ : (radialJacobiField g p x w t : E) = D (t • w) :=
    radialJacobiField_eq_mfderiv_expMap g p x w t ht
  have h₂ : (radialJacobiField g p (t • x) w 1 : E) = D w :=
    radialJacobiField_one g p (t • x) w ht
  exact h₁.trans ((D.map_smul t w).trans (congrArg (fun z : E => t • z) h₂.symm))

theorem radialJacobi_inner_eventually_eq_normalGram
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    (i j : Fin (Module.finrank ℝ E)) :
    (fun t => g.inner (radialCurve g p x t)
      (radialJacobiField g p x (chartModelBasis E i) t)
      (radialJacobiField g p x (chartModelBasis E j) t)) =ᶠ[𝓝 0]
      fun t => t ^ 2 * normalGramMatrix g p (t • x) i j := by
  have htx : ∀ᶠ t : ℝ in 𝓝 0, ‖t • x‖ < expMapC2Radius g p :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by
      simpa using expMapC2Radius_pos g p)
  filter_upwards [htx] with t ht
  have hd := mem_expDomain_of_norm_lt_radius g p ht
  let B : E →L[ℝ] E →L[ℝ] ℝ := g.inner (radialCurve g p x t)
  let v : E := radialJacobiField g p (t • x) (chartModelBasis E i) 1
  let w : E := radialJacobiField g p (t • x) (chartModelBasis E j) 1
  have hleft := congrArg₂ (fun a b : E => B a b)
    (radial_scaled_time g p x (chartModelBasis E i) t hd)
    (radial_scaled_time g p x (chartModelBasis E j) t hd)
  have hsmul : B (t • v) (t • w) = t ^ 2 * B v w := by
    rw [B.map_smul, smul_apply, (B v).map_smul]
    simp only [smul_eq_mul, pow_two, mul_assoc]
  have hbase : radialCurve g p x t = radialCurve g p (t • x) 1 := by
    rw [radialCurve_apply, radialCurve_one]
  have hgram : B v w = normalGramMatrix g p (t • x) i j :=
    (congrArg (fun q : M => g.inner q v w) hbase).trans
      (normalGram_radial g p ht i j).symm
  exact hleft.trans (hsmul.trans (congrArg (fun a : ℝ => t ^ 2 * a) hgram))

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
