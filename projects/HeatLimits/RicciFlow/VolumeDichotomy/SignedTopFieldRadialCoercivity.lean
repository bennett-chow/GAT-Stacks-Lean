/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedTopFieldCoercivity

/-! # Ambient coercivity for the actual local top eigenfield

The field is produced before the derivative direction is selected. The
normal loss comes from the genuine soliton potential-normal estimate.
-/
noncomputable section
open Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- At a bounded-curvature exterior scalar-band point the actual top spectral
line admits one local unit field with ambient derivative coercivity, with an
explicit quadratic radial error O((1+f)⁻¹). -/
theorem exists_horizontal_unit_top_field_ambient_coercive
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (x : M) (hF : 11 ≤ f x) (hS : metricScalarAt g x ≤ 5)
    (b : Fin 3 → TangentSpace I x) (G : PotentialSynchronousFrameAt g f x b)
    (frame : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (frame i) (frame j) = if i = j then 1 else 0)
    (hnrm : frame 0 = potentialUnitNormal g f x)
    (μ : Fin 3 → ℝ) (k : Fin 3) {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R)
    (hdiag : horizontalHodgeSectionalMatrix g G.horizontal x = Matrix.diagonal μ)
    (hgap : ∀ j, j ≠ k → δ ≤ μ k - μ j)
    (hdom : horizontalHodgeSectionalMatrix g G.horizontal x ∈ simpleTopProjectionDomain)
    (hRm : Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤ R) :
    ∃ u : Fin 3 → C^∞⟮I, M; ℝ⟯,
      topCoefficientsField G.horizontal u x = b k ∧
      (∀ᶠ y in 𝓝 x,
        g.inner y (topCoefficientsField G.horizontal u y)
          (topCoefficientsField G.horizontal u y) = 1 ∧
        g.inner y (topCoefficientsField G.horizontal u y) (G.normal y) = 0 ∧
        horizontalHodgeSectionalMatrix g G.horizontal y *ᵥ (fun j => u j y) =
          Matrix.trace (horizontalHodgeSectionalMatrix g G.horizontal y *
            topLineProjection (horizontalHodgeSectionalMatrix g G.horizontal y)) •
              (fun j => u j y)) ∧
      ∀ V : TangentSpace I x, g.inner x V V = 1 →
        δ * g.inner x
          (metricCov g (fun y => topCoefficientsField G.horizontal u y) x V)
          (metricCov g (fun y => topCoefficientsField G.horizontal u y) x V) -
        δ * (4*(1/2+4*R)*signedBandError (f x)) ^ 2 ≤
        ∑ j ∈ Finset.univ.erase k,
          (mvfderiv I (fun y => horizontalHodgeSectionalMatrix g G.horizontal y j k) x V) ^ 2 /
            (μ k - μ j) := by
  obtain ⟨u, hn0, _, hue, hcoer⟩ :=
    exists_horizontal_unit_top_field_coercive g f hdim x b G μ k hδ hdiag hgap hdom
  refine ⟨u, hn0, hue, ?_⟩
  intro V hV
  have hreg : metricScalarAt g x < f x := by linarith
  have hp : 0 < normGradSqFun g f x := by have hh := hn.2.2 x; linarith
  have hi : (Real.sqrt (normGradSqFun g f x))⁻¹ ≤ 2*signedBandError (f x) := by
    have hh := hn.2.2 x
    rw [show normGradSqFun g f x = f x - metricScalarAt g x by linarith]
    have hp' : 0 < f x - metricScalarAt g x := by linarith
    have hq : 0 < 1 + f x := by linarith
    have hh' : (1 + f x)/4 ≤ f x - metricScalarAt g x := by linarith
    have hs := Real.sqrt_le_sqrt hh'
    rw [Real.sqrt_div hq.le, show Real.sqrt (4 : ℝ) = 2 by norm_num] at hs
    have hi := (inv_le_inv₀ (Real.sqrt_pos.mpr hp')
      (div_pos (Real.sqrt_pos.mpr hq) (by norm_num : (0:ℝ)<2))).mpr hs
    simpa [signedBandError, div_eq_mul_inv] using hi
  have hb := potential_normal_derivative_norm_le_curvature hn hdim x hreg
    frame hON hnrm V hV hR hRm
  have hcov := congrArg (fun L => L V) (G.normal_covDerivative hp)
  have hbound : Real.sqrt (g.inner x
      (metricCov g (fun y => G.normal y) x V)
      (metricCov g (fun y => G.normal y) x V)) ≤
      4*(1/2+4*R)*signedBandError (f x) := by
    rw [hcov]
    apply hb.trans
    have hh := mul_le_mul_of_nonneg_right hi (show 0 ≤ 1/2+4*R by positivity)
    nlinarith
  exact horizontal_rotation_coercive_with_radial_bound g G.normal
    (topCoefficientsField G.horizontal u) x V hδ.le G.orthonormal_germ.self_of_nhds.1
    hue.self_of_nhds.1 (hue.mono fun _ h => h.2.1) hbound (hcoer V)

end RicciFlow.VolumeDichotomy
