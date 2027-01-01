import TwoRadius.OrbitFrame
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Analytic.Uniqueness

/-! Scalar tests in the homogeneous-link alternatives and continuation of
the orbit metric symmetry from the collar along an analytic normal ray. -/
noncomputable section
open Filter Set Topology
namespace TwoRadius.Frame
open Axis

/-- Apply the shrinker scalar lower bound in the canonical cone chart at
one link point. The lower bound is multiplied by f before taking limits. -/
theorem link_scalar_gap {f R : ℝ → ℝ} {S c : ℝ}
    (potential : Tendsto (fun t => f t/t^2) atTop (𝓝 (1/4)))
    (scalar : Tendsto (fun t => t^2*R t) atTop (𝓝 (S-6)))
    (bound : ∀ᶠ t in atTop, c≤f t*R t) : 6+4*c≤S := by
  have hh := potential.mul scalar
  have bnd : ∀ᶠ t in atTop, c≤(f t/t^2)*(t^2*R t) := by
    filter_upwards [bound,eventually_gt_atTop (0:ℝ)] with t h ht
    rwa [show f t/t^2*(t^2*R t)=f t*R t by field_simp [ht.ne']]
  linarith only [ge_of_tendsto hh bnd]

/-- Scalar trace for a unimodular cyclic bracket in a Milnor frame. -/
def milnorScalar (p q t : ℝ) := intrinsic p q t+intrinsic q t p+intrinsic t p q

theorem milnor_scalar_is_trace (p q t : ℝ) :
    contract (fun a => ricci ⟨0,0,0,p,q,t⟩ ⟨0,0,0,0,0,0⟩ a a)=milnorScalar p q t := by
  simp only [contract,milnorScalar]
  rw [radial_ricci, first_ricci, second_ricci, third_ricci]
  dsimp; ring

/-- Positive scalar curvature forces all the cyclic brackets to have the
same strict sign, including the exclusion of zero structure constants. -/
theorem milnor_same_sign {p q t : ℝ} (pos : 0<milnorScalar p q t) :
    (0<p ∧ 0<q ∧ 0<t) ∨ (p<0 ∧ q<0 ∧ t<0) := by
  have pq : 0<p*q := by
    unfold milnorScalar intrinsic at pos
    nlinarith only [pos,sq_nonneg (p+q-t)]
  have pt : 0<p*t := by
    unfold milnorScalar intrinsic at pos
    nlinarith only [pos,sq_nonneg (p+t-q)]
  rcases mul_pos_iff.mp pq with h|h
  · exact Or.inl ⟨h.1,h.2,(mul_pos_iff_of_pos_left h.1).mp pt⟩
  · exact Or.inr ⟨h.1,h.2,neg_of_mul_pos_right pt h.1.le⟩

/-- A round unit tangent sphere at a fixed orbit has equal unit lengths
in a bracket-normalized SU(2) basis. These equations say that all three
Ricci eigenvalues of its diagonal homogeneous metric are two. -/
theorem unit_tangent_axes {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (eqn : let p := 2*a/(b*c); let q := 2*b/(c*a); let t := 2*c/(a*b)
           intrinsic p q t=2 ∧ intrinsic q t p=2 ∧ intrinsic t p q=2) :
    a=1 ∧ b=1 ∧ c=1 := by
  let p := 2*a/(b*c); let q := 2*b/(c*a); let t := 2*c/(a*b)
  change intrinsic p q t=2 ∧ intrinsic q t p=2 ∧ intrinsic t p q=2 at eqn
  have pp : 0<p := by dsimp [p]; positivity
  have pq : 0<q := by dsimp [q]; positivity
  have pt : 0<t := by dsimp [t]; positivity
  obtain ⟨one,two,three⟩ := eqn
  unfold intrinsic at one two three
  have d₁ : (p-q)*(p+q-t)=0 := by linear_combination one-two
  have d₂ : (q-t)*(q+t-p)=0 := by linear_combination two-three
  have eq : p=q := by
    rcases mul_eq_zero.mp d₁ with h|h
    · exact sub_eq_zero.mp h
    · rcases mul_eq_zero.mp d₂ with h'|h' <;> linarith
  have eq' : q=t := by rcases mul_eq_zero.mp d₂ with h|h <;> linarith
  rw [eq,eq'] at one
  have ht : t=2 := by nlinarith only [one,pt,mul_self_nonneg (t-2)]
  have ha' : a=b*c := by
    have hp := eq.trans (eq'.trans ht); dsimp [p] at hp
    field_simp [hb.ne',hc.ne'] at hp; linarith
  have hb' : b=c*a := by
    have hq := eq'.trans ht; dsimp [q] at hq
    field_simp [ha.ne',hc.ne'] at hq; linarith
  have hc' : c=a*b := by
    dsimp [t] at ht; field_simp [ha.ne',hb.ne'] at ht; linarith
  have aone : a^2=1 := by
    apply mul_right_cancel₀ hb.ne'
    rw [one_mul,pow_two,mul_assoc,← hc',mul_comm a c,← hb']
  have av : a=1 := by nlinarith
  rw [av,one_mul] at hc'
  rw [av,hc'] at ha'
  have bv : b=1 := by nlinarith
  exact ⟨av,bv,hc'.trans bv⟩

/-- The commuting ideal is spanned by i,j, with k normal to it. An extra
commuting r direction does not contribute to this three-dimensional trace. -/
def idealBracket (a b c d : ℝ) : Coeff
  | k,i,i => a | i,k,i => -a | k,i,j => b | i,k,j => -b
  | k,j,i => c | j,k,i => -c | k,j,j => d | j,k,j => -d
  | _,_,_ => 0

theorem abelian_ideal_trace (a b c d : ℝ) :
    contract (fun u => contract (fun v => curvature (idealBracket a b c d) (fun _ _ _ => 0) v u u v))=
      -((a+d)^2+a^2+d^2+(b+c)^2/2) := by
  simp [contract,curvature,koszul,idealBracket]; ring

/-- Equality of analytic metric coefficients on a collar extends over
the whole positive principal interval. -/
theorem continue_from_collar {u v : ℝ → ℝ} {U : Set ℝ} (hu : AnalyticOnNhd ℝ u U)
    (hv : AnalyticOnNhd ℝ v U) (connected : IsPreconnected U) (tail : ∀ᶠ t in atTop, t∈U)
    (collar : u =ᶠ[atTop] v) : EqOn u v U := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (collar.and tail)
  have ht : T<T+1 := by linarith
  exact hu.eqOn_of_preconnected_of_eventuallyEq hv connected (hT _ ht.le).2
    ((lt_mem_nhds ht).mono fun _ hy => (hT _ hy.le).1)

end TwoRadius.Frame
