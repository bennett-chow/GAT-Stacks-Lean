import TwoRadius.OrbitFrame
import TwoRadius.ConeEstimates

/-! From lengths and a radial potential to the orbit ODE. The inputs to the
curvature calculation are the Koszul coefficients of the orthonormal orbit
frame; none of the logarithmic-rate evolution equations are assumed. -/

noncomputable section
open Filter Set Topology
open scoped ContDiff
namespace TwoRadius.Orbit

def logRate (a : ℝ → ℝ) (s : ℝ) := deriv a s/a s

/-- Arclength gauge with radial density a² b exp(-f). -/
def ofLengths (a b f : ℝ → ℝ) : Profile where
  a := a
  b := b
  α := logRate a
  β := logRate b
  F := deriv f
  P := fun s => deriv f s-2*logRate a s-logRate b s
  e := fun s => f s-2
  w := fun s => a s^2*b s*Real.exp (-f s)

def orbitRates (a b c : ℝ → ℝ) (s : ℝ) : Frame.Rates :=
  ⟨logRate a s,logRate b s,logRate c s,
   2*a s/(b s*c s),2*b s/(c s*a s),2*c s/(a s*b s)⟩

def radialJet (v : ℝ → Frame.Rates) (s : ℝ) : Frame.Rates :=
  ⟨deriv (fun s => (v s).x) s,deriv (fun s => (v s).y) s,deriv (fun s => (v s).z) s,
   deriv (fun s => (v s).p) s,deriv (fun s => (v s).q) s,deriv (fun s => (v s).t) s⟩

/-- The geometric normalizations evaluated in the orthonormal frame along
a geodesic of principal orbits, allowing three independent orbit radii. -/
def SolitonOnRay (a b c f : ℝ → ℝ) (s : ℝ) : Prop :=
  Frame.NormalizedSoliton (orbitRates a b c s) (radialJet (orbitRates a b c) s)
    (f s) (deriv f s) (deriv (deriv f) s)

theorem orbitRates_congr {a b c A B C : ℝ → ℝ} {s : ℝ}
    (ha : a =ᶠ[𝓝 s] A) (hb : b =ᶠ[𝓝 s] B) (hc : c =ᶠ[𝓝 s] C) :
    orbitRates a b c =ᶠ[𝓝 s] orbitRates A B C := by
  filter_upwards [ha,hb,hc,ha.deriv,hb.deriv,hc.deriv] with t h₁ h₂ h₃ d₁ d₂ d₃
  simp only [orbitRates,logRate,h₁,h₂,h₃,d₁,d₂,d₃]

theorem radialJet_congr {v V : ℝ → Frame.Rates} {s : ℝ} (h : v =ᶠ[𝓝 s] V) :
    radialJet v s = radialJet V s := by
  have d (g : Frame.Rates → ℝ) := (h.fun_comp g).deriv_eq
  unfold radialJet
  congr 1 <;> first | exact d (·.x) | exact d (·.y) | exact d (·.z) | exact d (·.p) | exact d (·.q) | exact d (·.t)

theorem SolitonOnRay.congr_germs {a b c f A B C F : ℝ → ℝ} {s : ℝ}
    (sol : SolitonOnRay a b c f s) (ha : a =ᶠ[𝓝 s] A) (hb : b =ᶠ[𝓝 s] B)
    (hc : c =ᶠ[𝓝 s] C) (hf : f =ᶠ[𝓝 s] F) : SolitonOnRay A B C F s := by
  have h := orbitRates_congr ha hb hc
  unfold SolitonOnRay at sol ⊢
  rwa [h.eq_of_nhds,radialJet_congr h,hf.eq_of_nhds,hf.deriv_eq,hf.deriv.deriv_eq] at sol

theorem logRate_diff {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {s : ℝ} (hs : a s≠0) :
    DifferentiableAt ℝ (logRate a) s :=
  ((contDiff_infty_iff_deriv.mp ha).2.differentiable (by simp) s).div
    (ha.differentiable (by simp) s) hs

/-- For two equal radii the Koszul curvature contraction and the two
tensor normalizations imply every field of the ODE used in Section 5. -/
theorem equations_of_biaxial_frame {a b f : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hf : ContDiff ℝ ∞ f)
    (pa : ∀ s, 0<s → 0<a s) (pb : ∀ s, 0<s → 0<b s)
    (sol : ∀ s, 0<s → SolitonOnRay a a b f s) : Equations (ofLengths a b f) := by
  have da (s : ℝ) := (ha.differentiable (by simp) s).hasDerivAt
  have db (s : ℝ) := (hb.differentiable (by simp) s).hasDerivAt
  have df (s : ℝ) := (hf.differentiable (by simp) s).hasDerivAt
  have dF (s : ℝ) := ((contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp) s).hasDerivAt
  refine ⟨pa,pb,fun s hs => mul_pos (mul_pos (sq_pos_of_pos (pa s hs)) (pb s hs)) (Real.exp_pos _),
    fun _ _ => rfl,?_,?_,?_,?_,?_,fun s _ => (df s).sub_const 2,?_,?_⟩
  · intro s hs; convert da s using 1 <;> try rfl
    change a s * (deriv a s / a s)=deriv a s; field_simp [(pa s hs).ne']
  · intro s hs; convert db s using 1 <;> try rfl
    change b s * (deriv b s / b s)=deriv b s; field_simp [(pb s hs).ne']
  · intro s hs
    have h := (sol s hs).tensor .i .i
    rw [Frame.first_ricci,(Frame.hess_diag ..).2.1,ite_eq_left rfl] at h
    have ii : Frame.intrinsic (2*a s/(a s*b s)) (2*a s/(b s*a s)) (2*b s/(a s*a s)) =
        4/a s^2-2*(b s/a s^2)^2 := by
      unfold Frame.intrinsic; field_simp [(pa s hs).ne',(pb s hs).ne']; ring
    change Frame.intrinsic (2*a s/(a s*b s)) (2*a s/(b s*a s)) (2*b s/(a s*a s)) -
      deriv (logRate a) s-(logRate a s+logRate a s+logRate b s)*logRate a s+deriv f s*logRate a s=1/2 at h
    rw [ii] at h
    convert (logRate_diff ha (pa s hs).ne').hasDerivAt using 1 <;> try rfl
    orbit_simp; dsimp only [ofLengths]
    linear_combination (norm := ring_nf) h
  · intro s hs
    have h := (sol s hs).tensor .k .k
    rw [Frame.third_ricci,(Frame.hess_diag ..).2.2.2,ite_eq_left rfl] at h
    change Frame.intrinsic (2*b s/(a s*a s)) (2*a s/(a s*b s)) (2*a s/(b s*a s)) -
      deriv (logRate b) s-(logRate a s+logRate a s+logRate b s)*logRate b s+deriv f s*logRate b s=1/2 at h
    have ii : Frame.intrinsic (2*b s/(a s*a s)) (2*a s/(a s*b s)) (2*a s/(b s*a s))=
        2*(b s/a s^2)^2 := by
      unfold Frame.intrinsic; field_simp [(pa s hs).ne',(pb s hs).ne']; ring
    rw [ii] at h
    convert (logRate_diff hb (pb s hs).ne').hasDerivAt using 1 <;> try rfl
    orbit_simp; dsimp only [ofLengths]
    linear_combination (norm := ring_nf) h
  · intro s hs
    have h := (sol s hs).tensor .r .r
    rw [Frame.radial_ricci,(Frame.hess_diag ..).1,ite_eq_left rfl] at h
    change -(deriv (logRate a) s+deriv (logRate a) s+deriv (logRate b) s)-
      (logRate a s^2+logRate a s^2+logRate b s^2)+deriv (deriv f) s=1/2 at h
    convert ((dF s).sub ((logRate_diff ha (pa s hs).ne').hasDerivAt.const_mul 2)).sub
      (logRate_diff hb (pb s hs).ne').hasDerivAt using 1 <;> try rfl
    orbit_simp; dsimp only [ofLengths]; linarith only [h]
  · intro s hs
    convert dF s using 1 <;> try rfl
    have h := (sol s hs).trace
    change (deriv f s-2*logRate a s-logRate b s)*deriv f s-(f s-2)=deriv (deriv f) s
    change deriv (deriv f) s=(deriv f s-logRate a s-logRate a s-logRate b s)*deriv f s-(f s-2) at h
    rw [h]; ring
  · intro s hs
    convert (((da s).pow 2).mul (db s)).mul (df s).neg.exp using 1 <;> try rfl
    dsimp [ofLengths,logRate]; field_simp [(pa s hs).ne',(pb s hs).ne']; ring

end TwoRadius.Orbit
