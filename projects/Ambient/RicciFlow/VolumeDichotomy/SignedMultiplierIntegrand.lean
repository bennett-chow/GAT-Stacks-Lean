/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedRampGradient
import RicciFlow.VolumeDichotomy.SignedRampScalarCost
import RicciFlow.VolumeDichotomy.SignedBianchiPrincipalTest

/-! # The differentiated multiplier in the signed Gaussian integral -/
noncomputable section
open Set Filter Bundle DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
/-- In the integrand obtained after the signed dissipation estimate, the actual
derivative of λJ'(q) is paid by the scalar and gradient terms of the joined maximum.
A fixed scalar floor allows the ramp to be chosen before the scale, the point,
the multiplier and the temperature. The unabsorbed derivative is only that of λ. -/
theorem signed_multiplier_integrand_after_dissipation
    (g : SmoothRiemannianMetric I M) {m C d α β B W D : ℝ} (hm : 0 < m)
    (hC : 0 ≤ C) (hd : 0 < d) (hα : 0 < α) (hβ : 0 < β) (hD : 0 ≤ D) :
    ∃ c₂ c₃ : ℝ, 0 < c₂ ∧ 0 < c₃ ∧
      ∀ (u q : C^∞⟮I, M; ℝ⟯) (x : M) (N δ ρ a X c v Qa : ℝ),
      m ≤ a → 0 ≤ u x → 0 ≤ N → 0 < δ → 0 < ρ → ρ ≤ 1/2 →
      0 ≤ X → X ≤ B → 0 ≤ c → c ≤ 1 → N*c ≤ D → 0 ≤ v → v ≤ W →
      (q x ≤ ρ/4 → β*δ ≤ -Qa) →
      ∀ J : ℝ → ℝ, ∀ hJ : SignedJoiningProfile ρ J,
      let θ : C^∞⟮I, M; ℝ⟯ := ⟨fun y => deriv J (q y),
        (contDiff_infty_iff_deriv.mp hJ.smooth).2.contMDiff.comp q.contMDiff⟩
      let J₂ := deriv (deriv J) (q x)
      J₂ ≤ c₂*N*θ x+c₃*δ*(1-θ x) →
      u x*(((1-ρ)*(1-θ x)+J (q x)-q x*θ x)*Qa-a*J₂*normGradSqFun g q x) +
        C*Real.sqrt (normGradSqFun g (u*θ) x)*(X+c*v)-d*(u x)*θ x*(N*X^2+α*c) ≤
        C*θ x*Real.sqrt (normGradSqFun g u x)*(X+c*v) +
        (u x)*(((1-ρ)/2)*(1-θ x)*min Qa 0 - (d/2)*θ x*(N*X^2+α*c)) := by
  let L := C ^ 2 / m
  have hL : 0 ≤ L := div_nonneg (sq_nonneg _) hm.le
  obtain ⟨c₂,c₃,h₂,h₃,hpay⟩ := signed_ramp_cost_with_scalar_reaction (B := B) (W := W)
    hL hd hα hβ hD
  refine ⟨c₂,c₃,h₂,h₃,?_⟩
  intro u q x N δ ρ a X c v Qa hma hu hN hδ hρ hρ' hX hXB hc hc₁ hNc hv hvW hreact J hJ θ J₂ hJ₂
  have hθ := (signed_ramp_bounds (show 0 < ρ/4 by positivity) hJ.convex
    (hJ.smooth.differentiable (by simp)) hJ.left_zero hJ.right_id (q x)).1
  have hJ₀ := (hJ.second_derivative (q x)).1
  have hder := signed_ramp_multiplier_gradient_paid g u q J hJ.smooth x
    (a := m) (C := C) (X := X) (Y := c*v) hm hC (add_nonneg hX (mul_nonneg hc hv))
    hu hθ hJ₀
  have hres := hpay N δ ρ (q x) X c v Qa hN hδ hρ hρ' hX hXB hc hc₁ hNc
    ((abs_of_nonneg hv).trans_le hvW) hreact J hJ hJ₂
  change C*Real.sqrt (normGradSqFun g (u*θ) x)*(X+c*v) ≤
    C*θ x*Real.sqrt (normGradSqFun g u x)*(X+c*v) +
      u x*J₂*(m/2*normGradSqFun g q x+L*(X^2+(c*v)^2)) at hder
  change L*J₂*(X^2+c^2*v^2)+((1-ρ)*(1-θ x)+J (q x)-q x*θ x)*Qa ≤
    (d/2)*θ x*(N*X^2+α*c)+((1-ρ)/2)*(1-θ x)*min Qa 0 at hres
  have hJ0 : 0 ≤ J₂ := hJ₀
  have hrem := mul_le_mul_of_nonneg_right (show m/2 ≤ a by linarith only [hm,hma])
    (mul_nonneg (mul_nonneg hu hJ0) (normGradSqFun_nonneg g q x))
  linarith only [hder,mul_le_mul_of_nonneg_left hres hu,hrem]

end RicciFlow.VolumeDichotomy
