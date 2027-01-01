/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedTopProjectionBoundEigen
import RicciFlow.VolumeDichotomy.SignedTopFieldCoercivity
import RicciFlow.VolumeDichotomy.SignedRotationRadial

/-! # A fixed spectral gap bounds the actual top-field derivative -/
noncomputable section
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology BigOperators Matrix Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Every genuine normalized local principal representative satisfies the
same physical derivative estimate. No field is reselected by this theorem. -/
theorem horizontal_unit_top_field_derivative_bound
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hdim : Module.finrank ℝ E = 4) (x : M)
    (b : Fin 3 → TangentSpace I x) (G : PotentialSynchronousFrameAt g f x b)
    (μ : Fin 3 → ℝ) (k : Fin 3) {δ C N : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C) (hN : 0 ≤ N)
    (hdiag : horizontalHodgeSectionalMatrix g G.horizontal x = Matrix.diagonal μ)
    (hgap : ∀ j, j ≠ k → δ ≤ μ k - μ j)
    (hdom : horizontalHodgeSectionalMatrix g G.horizontal x ∈ simpleTopProjectionDomain)
    (hcoeff : ∀ V : TangentSpace I x, g.inner x V V = 1 → ∀ i j : Fin 3,
      |mvfderiv I (fun y => horizontalHodgeSectionalMatrix g G.horizontal y i j) x V| ≤ C)
    (hnormal : ∀ V : TangentSpace I x, g.inner x V V = 1 →
      tangentMetricNorm g x (metricCov g (fun y => G.normal y) x V) ≤ N)
    (u : Fin 3 → C^∞⟮I, M; ℝ⟯) (hu0 : ∀ j, u j x = if j = k then 1 else 0)
    (hue : ∀ᶠ y in 𝓝 x,
      g.inner y (topCoefficientsField G.horizontal u y)
        (topCoefficientsField G.horizontal u y) = 1 ∧
      g.inner y (topCoefficientsField G.horizontal u y) (G.normal y) = 0 ∧
      horizontalHodgeSectionalMatrix g G.horizontal y *ᵥ (fun j => u j y) =
        Matrix.trace (horizontalHodgeSectionalMatrix g G.horizontal y *
          topLineProjection (horizontalHodgeSectionalMatrix g G.horizontal y)) •
            (fun j => u j y)) :
    (∀ V : TangentSpace I x, g.inner x V V = 1 →
      tangentMetricNorm g x (metricCov g (fun y => topCoefficientsField G.horizontal u y) x V) ≤
        2*C/δ+N) ∧
    Real.sqrt (normSq0S g x 3 (metricNabla0S g
      (bianchiLowerPlaneTensor g G.normal (topCoefficientsField G.horizontal u)) x)) ≤
        16*(2*C/δ+2*N) := by
  classical
  have he : ∀ᶠ y in 𝓝 x, (∑ j, (u j y)^2) = 1 ∧
      horizontalHodgeSectionalMatrix g G.horizontal y *ᵥ (fun j => u j y) =
        Matrix.trace (horizontalHodgeSectionalMatrix g G.horizontal y *
          topLineProjection (horizontalHodgeSectionalMatrix g G.horizontal y)) •
            (fun j => u j y) := by
    filter_upwards [hue,G.orthonormal_germ] with y hy hON
    exact ⟨(topCoefficientsField_normSq g G.horizontal u y hON.2.2).symm.trans hy.1,
      hy.2.2⟩
  have hcoer := horizontal_unit_top_field_directional_coercive g f hdim x b G μ k hδ
    hdiag hgap hdom u hu0 he
  have hunit := hue.self_of_nhds.1
  have hνunit := G.orthonormal_germ.self_of_nhds.1
  have hnD (V : TangentSpace I x) (hV : g.inner x V V = 1) :
      tangentMetricNorm g x (metricCov g (fun y => topCoefficientsField G.horizontal u y) x V) ≤
        2*C/δ+N := by
    have hsum : (∑ j ∈ Finset.univ.erase k,
        (mvfderiv I (fun y => horizontalHodgeSectionalMatrix g G.horizontal y j k) x V)^2 /
          (μ k-μ j)) ≤ 2*C ^ 2/δ := by
      calc
        _ ≤ ∑ _j ∈ Finset.univ.erase k, (C ^ 2/δ : ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjk := (Finset.mem_erase.mp hj).1
          have hg : 0 < μ k-μ j := lt_of_lt_of_le hδ (hgap j hjk)
          have hs := (sq_le_sq₀ (abs_nonneg _) hC).mpr (hcoeff V hV j k)
          rw [sq_abs] at hs
          exact (div_le_div_of_nonneg_right hs hg.le).trans
            (div_le_div_of_nonneg_left (sq_nonneg C) hδ (hgap j hjk))
        _ = _ := by simp; ring
    have hf := horizontal_rotation_coercive_with_radial_bound g G.normal
      (topCoefficientsField G.horizontal u) x V hδ.le hνunit hunit
      (hue.mono fun _ h => h.2.1) (hnormal V hV) (hcoer V)
    let R := C/δ
    have hR : 0 ≤ R := div_nonneg hC hδ.le
    have he : 2*C ^ 2/δ = δ*(2*R^2) := by dsimp [R]; field_simp [hδ.ne']
    rw [he] at hsum
    have hq : g.inner x (metricCov g (fun y => topCoefficientsField G.horizontal u y) x V)
        (metricCov g (fun y => topCoefficientsField G.horizontal u y) x V) ≤ N^2+2*R^2 := by
      apply (mul_le_mul_iff_right₀ hδ).mp
      nlinarith only [hf,hsum]
    change Real.sqrt _ ≤ _
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · have hL : 2*C/δ+N = 2*R+N := by dsimp [R]; ring
      rw [hL]
      nlinarith
  refine ⟨hnD,?_⟩
  have hp := lower_plane_covariant_norm_bound g hdim G.normal
    (topCoefficientsField G.horizontal u) x hνunit hunit hN (by positivity) hnormal hnD
  nlinarith only [hp]


end RicciFlow.VolumeDichotomy
