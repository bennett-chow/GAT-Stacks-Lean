import Continuation.SignatureNormalGramJets.GramIdentity

/-! First and second derivatives of actual normal Gram entries along arbitrary rays. -/
noncomputable section

open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

open NormalCoordinates
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

private theorem contDiffAt_normalGram_radial_zero
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    (i j : Fin (Module.finrank ℝ E)) :
    ContDiffAt ℝ ∞ (fun t : ℝ => normalGramMatrix g p (t • x) i j) 0 := by
  have hG := contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_normalGramMatrix_zero g p) i) j
  have hline : ContDiffAt ℝ ∞ (fun t : ℝ => t • x) 0 :=
    contDiffAt_id.smul contDiffAt_const
  have hG' : ContDiffAt ℝ ∞ (fun y : E => normalGramMatrix g p y i j) ((0 : ℝ) • x) := by
    simpa only [zero_smul] using hG
  exact hG'.comp 0 hline


theorem deriv_normalGram_radial_zero
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    (i j : Fin (Module.finrank ℝ E)) :
    deriv (fun t : ℝ => normalGramMatrix g p (t • x) i j) 0 = 0 := by
  have hG := (contDiffAt_normalGram_radial_zero g p x i j).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 3)
  have hprod := iteratedDeriv_pow_mul_zero hG 2
  norm_num only [Nat.choose, Nat.factorial, Nat.cast_ofNat,
    iteratedDeriv_one, Nat.reduceSub] at hprod
  have hzero := (radialJacobi_inner_eventually_eq_normalGram g p x i j).iteratedDeriv_eq 3
  rw [radialJacobi_inner_third_derivative] at hzero
  have h := hzero.trans hprod
  linarith

theorem second_derivative_normalGram_radial_zero
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    (i j : Fin (Module.finrank ℝ E)) :
    iteratedDeriv 2 (fun t : ℝ => normalGramMatrix g p (t • x) i j) 0 =
      -(2 / 3 : ℝ) * g.inner p
        (Curvature.riemannOp (Connection.LeviCivita g) p (chartModelBasis E i) x x)
        (chartModelBasis E j) := by
  have hG := (contDiffAt_normalGram_radial_zero g p x i j).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 4)
  have hprod := iteratedDeriv_pow_mul_zero hG 2
  norm_num only [Nat.choose, Nat.factorial, Nat.cast_ofNat,
    iteratedDeriv_one, Nat.reduceSub] at hprod
  have hzero := (radialJacobi_inner_eventually_eq_normalGram g p x i j).iteratedDeriv_eq 4
  rw [radialJacobi_inner_fourth_derivative] at hzero
  have h := hzero.trans hprod
  linarith


end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
