import TwoRadius.TriaxialRay
import Mathlib.Analysis.Calculus.Deriv.Slope

open Set Filter Topology
open scoped ContDiff
noncomputable section
namespace TwoRadius.Orbit

/-- First-order isotropy alternatives at a finite SU(2) endpoint: at a
point the tangent unit sphere is round; at a sphere a single circle collapses
and the two horizontal lengths coincide. The order of the axes is arbitrary. -/
inductive FiniteOrbitEndpoint (a b c : ℝ → ℝ) : Prop
  | point (zero : a 0=0 ∧ b 0=0 ∧ c 0=0)
      (round : 0<deriv a 0 ∧ deriv a 0=deriv b 0 ∧ deriv a 0=deriv c 0)
  | sphereA (vertical : a 0=0) (horizontal : 0<b 0 ∧ b 0=c 0)
  | sphereB (vertical : b 0=0) (horizontal : 0<a 0 ∧ a 0=c 0)
  | sphereC (vertical : c 0=0) (horizontal : 0<a 0 ∧ a 0=b 0)

/-- A smooth fixed point or sphere orbit excludes a unique longest limiting
axis. The two fluxes and their endpoint limits follow from the triaxial
geometric soliton equation and the conical growth. -/
theorem no_unique_longest_at_finite_endpoint {a b c f : ℝ → ℝ} {A B C : ℝ}
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (sc : ContDiff ℝ ∞ c) (sf : ContDiff ℝ ∞ f)
    (pa : ∀ s, 0<s → 0<a s) (pb : ∀ s, 0<s → 0<b s) (pc : ∀ s, 0<s → 0<c s)
    (sol : ∀ s, 0<s → SolitonOnRay a b c f s)
    (ea : AxisEnd a A) (eb : AxisEnd b B) (ec : AxisEnd c C)
    (ef : Tendsto (fun s => f s/s^2) atTop (𝓝 (1/4)))
    (ep : FiniteOrbitEndpoint a b c) : A≤max B C := by
  by_contra! uni
  obtain ⟨ba,ca⟩ := max_lt_iff.mp uni
  have bounds (s : ℝ) (hs : 0<s) := longest_axis_bounds sa sb sc sf
    (fun t ht => pa t (hs.trans_le ht)) (fun t ht => pb t (hs.trans_le ht))
    (fun t ht => pc t (hs.trans_le ht)) (fun t ht => sol t (hs.trans_le ht)) ea eb ec ef ba ca
  have AB : 1<A/B := (one_lt_div eb.pos).mpr ba
  have AC : 1<A/C := (one_lt_div ec.pos).mpr ca
  have bnd {s : ℝ} (hs : 0<s) : A/B*b s≤a s ∧ A/C*c s≤a s :=
    ⟨(le_div_iff₀ (pb s hs)).mp (bounds s hs).1,(le_div_iff₀ (pc s hs)).mp (bounds s hs).2⟩
  have right {u : ℝ → ℝ} (smooth : ContDiff ℝ ∞ u) :
      Tendsto u (𝓝[>] 0) (𝓝 (u 0)) := smooth.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have posNear : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  have at0b : A/B*b 0≤a 0 := le_of_tendsto_of_tendsto ((right sb).const_mul _) (right sa)
    (posNear.mono fun _ hs => (bnd hs).1)
  have at0c : A/C*c 0≤a 0 := le_of_tendsto_of_tendsto ((right sc).const_mul _) (right sa)
    (posNear.mono fun _ hs => (bnd hs).2)
  cases ep with
  | point hz hd =>
    have slope {u : ℝ → ℝ} (smooth : ContDiff ℝ ∞ u) (z : u 0=0) :
        Tendsto (fun t => u t/t) (𝓝[>] 0) (𝓝 (deriv u 0)) := by
      simpa [z,div_eq_inv_mul,smul_eq_mul] using
        (smooth.differentiable (by simp) 0).hasDerivAt.tendsto_slope_zero_right
    have lim := (slope sa hz.1).div (slope sb hz.2.1) (hd.2.1 ▸ hd.1.ne')
    have endRatio : Tendsto (fun t => a t/b t) (𝓝[>] 0) (𝓝 1) := by
      rw [← hd.2.1,div_self hd.1.ne'] at lim
      exact lim.congr' (posNear.mono fun t (h : 0<t) => div_div_div_cancel_right₀ h.ne' _ _)
    exact AB.not_ge (ge_of_tendsto endRatio (posNear.mono fun _ hs => (bounds _ hs).1))
  | sphereA v h => rw [v] at at0b; linarith [mul_pos (zero_lt_one.trans AB) h.1]
  | sphereB _ h => rw [← h.2] at at0c; linarith [mul_lt_mul_of_pos_right AC h.1]
  | sphereC _ h => rw [← h.2] at at0b; linarith [mul_lt_mul_of_pos_right AB h.1]

end TwoRadius.Orbit
