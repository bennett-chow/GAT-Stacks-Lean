import TwoRadius.RoundGaussian

open Set Filter Topology
open scoped ContDiff
noncomputable section
namespace TwoRadius.Orbit

/-- The radial Ricci equation and the scalar normalization give smooth
representatives for both sectional curvatures even at a point orbit. -/
def radialK (f : ℝ → ℝ) (s : ℝ) := (1/2-deriv (deriv f) s)/3
def scalarSixth (f : ℝ → ℝ) (s : ℝ) := (f s-(deriv f s)^2)/6
def angularK (f : ℝ → ℝ) (s : ℝ) := scalarSixth f s-radialK f s

theorem round_curvature_values {a f : ℝ → ℝ} {s : ℝ} (sa : ContDiff ℝ ∞ a)
    (pa : 0<a s) (sol : SolitonOnRay a a a f s) :
    deriv (deriv a) s= -(a s*radialK f s) ∧ angularK f s=(1-(deriv a s)^2)/(a s)^2 ∧
    logRate a s*deriv f s+radialK f s+2*angularK f s=1/2 := by
  obtain ⟨tan,rad⟩ := round_soliton_rates sa pa sol
  have tr := sol.trace
  dsimp only [orbitRates,logRate] at tr
  have rk : deriv (deriv a) s= -(a s*radialK f s) := by
    dsimp [radialK]; rw [rad]; field_simp [pa.ne']; ring
  have t : logRate a s*deriv f s+radialK f s+2*((1-(deriv a s)^2)/(a s)^2)=1/2 := by
    rw [rk] at tan
    unfold logRate
    field_simp [pa.ne'] at tan ⊢
    linear_combination (norm := ring_nf) -tan
  have sum : logRate a s*deriv f s+radialK f s+2*angularK f s=1/2 := by
    dsimp [logRate,angularK,scalarSixth,radialK]; linarith only [tr]
  exact ⟨rk,by linarith only [sum,t],sum⟩

/-- The weighted scalar equation and an equation for the difference of
the two sectional curvatures. All functions here are on the open regular ray. -/
structure RoundCurvatureRates (k l F z w : ℝ → ℝ) (s : ℝ) : Prop where
  radial : HasDerivAt k (F s*k s-2*z s*(k s-l s)) s
  angular : HasDerivAt l (2*z s*(k s-l s)) s
  potential : HasDerivAt F (1/2-3*k s) s
  shape : HasDerivAt z (-k s-(z s)^2) s
  weight : HasDerivAt w (w s*(3*z s-F s)) s
  tangent : z s*F s+k s+2*l s=1/2

theorem round_curvature_rates {a f : ℝ → ℝ} {s : ℝ} (sa : ContDiff ℝ ∞ a) (sf : ContDiff ℝ ∞ f)
    (data : ∀ᶠ t in 𝓝 s, 0<a t ∧ SolitonOnRay a a a f t) :
    RoundCurvatureRates (radialK f) (angularK f) (deriv f) (logRate a) (orbitWeight a a a f) s := by
  have ha := (sa.differentiable (by simp) s).hasDerivAt
  have hx := ((contDiff_infty_iff_deriv.mp sa).2.differentiable (by simp) s).hasDerivAt
  have hf := (sf.differentiable (by simp) s).hasDerivAt
  have hF := ((contDiff_infty_iff_deriv.mp sf).2.differentiable (by simp) s).hasDerivAt
  obtain ⟨pa,sol⟩ := data.self_of_nhds
  obtain ⟨rk,ak,tan⟩ := round_curvature_values sa pa sol
  have dS : HasDerivAt (scalarSixth f) (deriv f s*radialK f s) s := by
    convert (hf.sub (hF.pow 2)).div_const 6 using 1 <;> try rfl
    dsimp [radialK]; ring
  have eq : angularK f =ᶠ[𝓝 s] fun t => (1-(deriv a t)^2)/(a t)^2 :=
    data.mono fun _ h => (round_curvature_values sa h.1 h.2).2.1
  have dL : HasDerivAt (angularK f) (2*logRate a s*(radialK f s-angularK f s)) s := by
    apply HasDerivAt.congr_of_eventuallyEq _ eq
    convert ((hasDerivAt_const s (1:ℝ)).sub (hx.pow 2)).div (ha.pow 2) (pow_ne_zero _ pa.ne') using 1
    dsimp [logRate]; rw [rk,ak]; field_simp [pa.ne']; ring
  refine ⟨?_,dL,?_,?_,?_,tan⟩
  · exact (dS.sub dL).congr_of_eventuallyEq (Eventually.of_forall fun t => by
      change radialK f t=scalarSixth f t-(scalarSixth f t-radialK f t); ring)
  · convert hF using 1
    dsimp [radialK]; ring
  · convert hx.div ha pa.ne' using 1 <;> try rfl
    unfold logRate; rw [rk]; field_simp [pa.ne']
  · convert weight_rate ha.differentiableAt ha.differentiableAt ha.differentiableAt hf.differentiableAt pa pa pa using 1
    ring

def scalarFlux (k F w : ℝ → ℝ) (s : ℝ) := w s*(F s*k s)
def pinchingFlux (k l F z w : ℝ → ℝ) (s : ℝ) :=
  w s*(2*F s*k s*l s-4*z s*(k s-l s)*(k s+l s))

namespace RoundCurvatureRates
variable {k l F z w : ℝ → ℝ} {s : ℝ} (h : RoundCurvatureRates k l F z w s)
include h

/-- Here k+l is scalar curvature divided by six. -/
theorem scalar_flux_rate : HasDerivAt (scalarFlux k F w)
    (w s*((k s+l s)-3*(k s)^2-(k s+2*l s)^2)) s := by
  convert h.weight.mul (h.potential.mul h.radial) using 1 <;> try rfl
  simp only [Pi.mul_apply]
  linear_combination (norm := ring_nf) -(w s*(k s+2*l s))*h.tangent

/-- The flux equals w times the Wronskian of k+l and k-l. Differentiating
produces a nonnegative potential as soon as scalar curvature is nonnegative. -/
theorem pinching_flux_rate : HasDerivAt (pinchingFlux k l F z w)
    (w s*(k s-l s)*((2*k s)^2+8*(z s)^2*(k s+l s))) s := by
  convert h.weight.mul ((((h.potential.const_mul 2).mul h.radial).mul h.angular).sub
    ((((h.shape.const_mul 4).mul (h.radial.sub h.angular)).mul (h.radial.add h.angular)))) using 1 <;> try rfl
  simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply]
  linear_combination (norm := ring_nf) (2*w s*k s*l s)*h.tangent

end RoundCurvatureRates
end TwoRadius.Orbit
