import TwoRadius.MetricRay
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Recover signed lengths from the metric on a weight-n normal plane.
The infinitesimal orbit vector in the Cartesian slice is n i z. -/

open scoped ContDiff
noncomputable section
namespace TwoRadius.Orbit

/-- Smooth positive metric and potential components on the normal plane,
with its Euclidean normalization at the center. -/
structure PlaneMetric where
  h : ℂ → ℝ
  m : ℂ → LinearMap.BilinForm ℝ ℂ
  f : ℂ → ℝ
  h_smooth : ContDiff ℝ ∞ h
  m_smooth : ∀ u v, ContDiff ℝ ∞ (fun z => m z u v)
  f_smooth : ContDiff ℝ ∞ f
  h_pos : ∀ z, 0<h z
  m_pos : ∀ z u, u≠0 → 0<m z u u
  origin_unit : m 0 Complex.I Complex.I=1

/-- The normal metric and potential are invariant under the half-turn.
The horizontal squared length h is common to the two horizontal axes. -/
structure SphereSlice extends PlaneMetric where
  h_reflect : ∀ z, h (-z)=h z
  m_reflect : ∀ z u v, m (-z) (-u) (-v)=m z u v
  f_reflect : ∀ z, f (-z)=f z

namespace SphereSlice
variable (D : SphereSlice)

def a (s : ℝ) := Real.sqrt (D.h (s:ℂ))
def b (n : ℕ) (s : ℝ) := (n:ℝ)*s*Real.sqrt (D.m (s:ℂ) Complex.I Complex.I)
def potential (s : ℝ) := D.f (s:ℂ)
def profile (n : ℕ) := ofLengths D.a (D.b n) D.potential

/-- Infinitesimal generator of the actual weight-n circle action on the
real ray of the complex normal slice (the angle has period 2π). -/
theorem circle_generator (n : ℕ) (s : ℝ) :
    HasDerivAt (fun θ : ℝ => Complex.exp ((θ:ℂ)*((n:ℂ)*Complex.I))*(s:ℂ))
      (((n:ℝ)*s) • Complex.I) 0 := by
  have h := ((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const ((n:ℂ)*Complex.I)).cexp.mul_const (s:ℂ)
  convert h using 1 <;> try rfl
  rw [Complex.real_smul,Complex.ofReal_mul]; simp [Complex.ofRealCLM_apply]; ring

theorem orbit_length_sq (n : ℕ) (s : ℝ) :
    (D.b n s)^2=D.m (s:ℂ) (((n:ℝ)*s) • Complex.I) (((n:ℝ)*s) • Complex.I) := by
  simp only [b,map_smul,LinearMap.smul_apply,smul_eq_mul,mul_pow,
    Real.sq_sqrt (D.m_pos _ _ Complex.I_ne_zero).le]; ring

theorem a_smooth : ContDiff ℝ ∞ D.a :=
  (D.h_smooth.comp Complex.ofRealCLM.contDiff).sqrt fun _ => (D.h_pos _).ne'

theorem normal_smooth : ContDiff ℝ ∞ (fun s : ℝ => Real.sqrt (D.m (s:ℂ) Complex.I Complex.I)) :=
  ((D.m_smooth ..).comp Complex.ofRealCLM.contDiff).sqrt fun _ => (D.m_pos _ _ Complex.I_ne_zero).ne'

theorem b_smooth (n : ℕ) : ContDiff ℝ ∞ (D.b n) :=
  (contDiff_const.mul contDiff_id).mul D.normal_smooth

theorem potential_smooth : ContDiff ℝ ∞ D.potential := D.f_smooth.comp Complex.ofRealCLM.contDiff

theorem b_positive {n : ℕ} (hn : 0<n) {s : ℝ} (hs : 0<s) : 0<D.b n s :=
  mul_pos (mul_pos (Nat.cast_pos.mpr hn) hs) (Real.sqrt_pos.mpr (D.m_pos _ _ Complex.I_ne_zero))

/-- Unit metric in the normal tangent plane and the slice representation
give the collapse speed; reflection supplies all three signed parities. -/
theorem signed_bolt {n : ℕ} (hn : 0<n) : SignedBolt (D.profile n) n := by
  have sm := D.potential_smooth
  refine ⟨D.a_smooth,D.b_smooth n,sm.sub contDiff_const,?_,?_,?_,Real.sqrt_pos.mpr (D.h_pos _),hn,?_,?_,?_⟩
  · intro s; simp [profile,ofLengths,a,D.h_reflect]
  · intro s
    have h := D.m_reflect (s:ℂ) Complex.I Complex.I
    simp only [map_neg,LinearMap.neg_apply,neg_neg] at h
    simp [profile,ofLengths,b,h]
  · intro s; simp [profile,ofLengths,potential,D.f_reflect]
  · have der := (((hasDerivAt_id (0:ℝ)).const_mul (n:ℝ)).mul
      ((D.normal_smooth.differentiable (by simp) 0).hasDerivAt)).deriv
    change deriv (D.b n) 0=(n:ℝ)
    unfold b; simpa [Pi.mul_def,D.origin_unit] using der
  · funext s
    exact ((sm.differentiable (by simp) s).hasDerivAt.sub_const 2).deriv.symm
  · refine ⟨Real.exp (-2),Real.exp_pos _,fun s => ?_⟩
    change _*Real.exp (-D.potential s)=Real.exp (-2)*_*_*Real.exp (-(D.potential s-2))
    rw [show -(D.potential s-2) = -D.potential s+2 by ring,Real.exp_add,Real.exp_neg 2]
    field_simp [(Real.exp_pos 2).ne']; rfl

theorem equations {n : ℕ} (hn : 0<n)
    (sol : ∀ s, 0<s → SolitonOnRay D.a D.a (D.b n) D.potential s) :
    Equations (D.profile n) := equations_of_biaxial_frame D.a_smooth (D.b_smooth n) D.potential_smooth
      (fun _ _ => Real.sqrt_pos.mpr (D.h_pos _)) (fun _ hs => D.b_positive hn hs) sol

end SphereSlice
end TwoRadius.Orbit
