import TwoRadius.EqualAxes
import TwoRadius.LinkCurvature
import TwoRadius.BiaxialEndpoint
import Mathlib.Analysis.InnerProductSpace.LinearMap

open Filter Set Topology
open scoped ContDiff
noncomputable section
namespace TwoRadius.Frame
open Axis

/-- Coordinate half turns about the three bracket-normalized orbit axes
fix the normal and the rotation axis and negate the other two axes. -/
def halfSign (axis slot : Axis) : ℝ := if slot=r ∨ slot=axis then 1 else -1

/-- At a point fixed by the coordinate half turns, the actual isometric
linear actions on the tangent space force every mixed inner product to vanish. -/
theorem diagonal_of_half_turns {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    (X : Axis → T) (turn : ∀ ax : Axis, ax≠r → ∃ L : T →ₗᵢ[ℝ] T,
      ∀ u, L (X u)=halfSign ax u • X u) {u v : Axis} (hne : u≠v) :
    inner ℝ (X u) (X v)=0 := by
  have sep : ∃ ax : Axis, ax≠r ∧ halfSign ax u*halfSign ax v= -1 := by
    cases u <;> cases v <;> first | contradiction |
      (refine ⟨i,by decide,?_⟩; norm_num [halfSign]; done) |
      (refine ⟨j,by decide,?_⟩; norm_num [halfSign])
  obtain ⟨ax,ha,sign⟩ := sep
  obtain ⟨L,hL⟩ := turn ax ha
  have h := L.inner_map_map (X u) (X v)
  rw [hL,hL,real_inner_smul_left,real_inner_smul_right,← mul_assoc,sign] at h
  linarith

end TwoRadius.Frame
namespace TwoRadius.Orbit

private theorem ray_congr {a b c f : ℝ → ℝ} {t : ℝ} (eq : b =ᶠ[𝓝 t] a)
    (sol : SolitonOnRay a b c f t) : SolitonOnRay a a c f t := sol.congr_germs .rfl eq .rfl .rfl

/-- The orbit interval alternatives supplied by cohomogeneity-one geometry.
All normal and tangential differential equations are on the regular part.
The finite-endpoint constructors record only first-order isotropy data. -/
inductive CompletePrincipalInterval (a b c f : ℝ → ℝ) : Prop
  | line (pos : ∀ t, 0<a t ∧ 0<b t ∧ 0<c t)
      (sol : ∀ t, SolitonOnRay a b c f t) (an : AnalyticOnNhd ℝ a univ ∧ AnalyticOnNhd ℝ b univ)
  | ray (pos : ∀ t, 0<t → 0<a t ∧ 0<b t ∧ 0<c t)
      (sol : ∀ t, 0<t → SolitonOnRay a b c f t)
      (an : AnalyticOnNhd ℝ a (Ioi 0) ∧ AnalyticOnNhd ℝ b (Ioi 0))
      (endpoint : FiniteOrbitEndpoint a b c)

/-- Line and finite-endpoint alternatives in the smooth category. -/
inductive PrincipalDomain (a b c f : ℝ → ℝ) : Prop
  | line (pos : ∀ t, 0<a t ∧ 0<b t ∧ 0<c t) (sol : ∀ t, SolitonOnRay a b c f t)
  | ray (pos : ∀ t, 0<t → 0<a t ∧ 0<b t ∧ 0<c t)
      (sol : ∀ t, 0<t → SolitonOnRay a b c f t) (endpoint : FiniteOrbitEndpoint a b c)

/-- Smooth biaxial reduction. The soliton equations propagate equal AC
slopes throughout the whole regular interval. -/
theorem smooth_group_branch_reduction {a b c f : ℝ → ℝ} {A B C : ℝ}
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (sc : ContDiff ℝ ∞ c) (sf : ContDiff ℝ ∞ f)
    (ea : AxisEnd a A) (eb : AxisEnd b B) (ec : AxisEnd c C)
    (ef : Tendsto (fun t => f t/t^2) atTop (𝓝 (1/4)))
    (ord : C≤B ∧ B≤A) (nonround : C<A)
    (interval : PrincipalDomain a b c f) :
    A=B ∧ C<A ∧ EqOn a b (Ioi 0) ∧ 0<a 0 ∧ c 0=0 ∧ ∀ t, 0<t → SolitonOnRay a a c f t := by
  cases interval with
  | line pos sol =>
    have hh := no_unique_longest_on_line sa sb sc sf (fun t => (pos t).1)
      (fun t => (pos t).2.1) (fun t => (pos t).2.2) sol ea eb ec ef
    rw [max_eq_left ord.1] at hh
    have e : a=b := funext fun s => (equal_axes_of_equal_slopes (s := s) sa sb sc sf ea eb ec ef
      (fun t _ => ⟨(pos t).1,(pos t).2.1,(pos t).2.2,sol t⟩)).1 (le_antisymm hh ord.2)
    subst b
    exact False.elim (no_biaxial_line sa sc sf (fun t => (pos t).1) (fun t => (pos t).2.2) sol ea ec ef nonround)
  | ray pos sol ep =>
    have hh := no_unique_longest_at_finite_endpoint sa sb sc sf (fun t h => (pos t h).1)
      (fun t h => (pos t h).2.1) (fun t h => (pos t h).2.2) sol ea eb ec ef ep
    rw [max_eq_left ord.1] at hh
    have ab := le_antisymm hh ord.2
    have eq : EqOn a b (Ioi 0) := fun s hs =>
      (equal_axes_of_equal_slopes (s := s) sa sb sc sf ea eb ec ef (fun t ht => by
        have pt : 0<t := lt_of_lt_of_le hs ht
        exact ⟨(pos t pt).1,(pos t pt).2.1,(pos t pt).2.2,sol t pt⟩)).1 ab
    have ode (t : ℝ) (ht : 0<t) := ray_congr
      (Filter.eventuallyEq_of_mem (lt_mem_nhds ht) (fun _ h => (eq h).symm)) (sol t ht)
    have same : a 0=b 0 := tendsto_nhds_unique_of_eventuallyEq
      (sa.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (sb.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventuallyEq_of_mem (self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] 0) (fun _ ht => eq ht))
    have ep' : FiniteOrbitEndpoint a a c := by
      cases ep with
      | point z h => exact .point ⟨z.1,z.1,z.2.2⟩ ⟨h.1,rfl,h.2.2⟩
      | sphereA z h => exact .sphereA z (same ▸ h)
      | sphereB z h => exact .sphereB (same.trans z) h
      | sphereC z h => exact .sphereC z ⟨h.1,rfl⟩
    have bolt := short_axis_collapses sa sc sf (fun t h => (pos t h).1) (fun t h => (pos t h).2.2)
      ode ea ec ef nonround ep'
    exact ⟨ab,nonround,eq,bolt.1,bolt.2,ode⟩

/-- Geometric conclusion on the diagonal SU(2) branch, with the axes put
in descending order at infinity. Under nonroundness and a lifted rotation
whenever the two leading slopes coincide, the two long radii agree on
the whole principal ray and exactly the short axis collapses. -/
theorem group_branch_reduction {a b c f : ℝ → ℝ} {A B C : ℝ}
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (sc : ContDiff ℝ ∞ c) (sf : ContDiff ℝ ∞ f)
    (ea : AxisEnd a A) (eb : AxisEnd b B) (ec : AxisEnd c C)
    (ef : Tendsto (fun t => f t/t^2) atTop (𝓝 (1/4)))
    (ord : C≤B ∧ B≤A) (nonround : C<A) (rot : A=B → a =ᶠ[atTop] b)
    (interval : CompletePrincipalInterval a b c f) :
    A=B ∧ C<A ∧ EqOn a b (Ioi 0) ∧ 0<a 0 ∧ c 0=0 ∧ ∀ t, 0<t → SolitonOnRay a a c f t := by
  cases interval with
  | line pos sol an =>
    have hh := no_unique_longest_on_line sa sb sc sf (fun t => (pos t).1)
      (fun t => (pos t).2.1) (fun t => (pos t).2.2) sol ea eb ec ef
    rw [max_eq_left ord.1] at hh
    have eq := Frame.continue_from_collar an.1 an.2 isPreconnected_univ
      (Eventually.of_forall fun _ => mem_univ _) (rot (le_antisymm hh ord.2))
    have e : a=b := funext fun t => eq (mem_univ t)
    subst b
    exact False.elim (no_biaxial_line sa sc sf (fun t => (pos t).1) (fun t => (pos t).2.2) sol ea ec ef nonround)
  | ray pos sol an ep =>
    have hh := no_unique_longest_at_finite_endpoint sa sb sc sf (fun t h => (pos t h).1)
      (fun t h => (pos t h).2.1) (fun t h => (pos t h).2.2) sol ea eb ec ef ep
    rw [max_eq_left ord.1] at hh
    have ab := le_antisymm hh ord.2
    have eq := Frame.continue_from_collar an.1 an.2 (convex_Ioi (0:ℝ)).isPreconnected (eventually_gt_atTop 0) (rot ab)
    have ode (t : ℝ) (ht : 0<t) := ray_congr
      (Filter.eventuallyEq_of_mem (lt_mem_nhds ht) (fun _ h => (eq h).symm)) (sol t ht)
    have same : a 0=b 0 := tendsto_nhds_unique_of_eventuallyEq
      (sa.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (sb.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventuallyEq_of_mem (self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] 0) (fun _ ht => eq ht))
    have ep' : FiniteOrbitEndpoint a a c := by
      cases ep with
      | point z h => exact .point ⟨z.1,z.1,z.2.2⟩ ⟨h.1,rfl,h.2.2⟩
      | sphereA z h => exact .sphereA z (same ▸ h)
      | sphereB z h => exact .sphereB (same.trans z) h
      | sphereC z h => exact .sphereC z ⟨h.1,rfl⟩
    have bolt := short_axis_collapses sa sc sf (fun t h => (pos t h).1) (fun t h => (pos t h).2.2)
      ode ea ec ef nonround ep'
    exact ⟨ab,nonround,eq,bolt.1,bolt.2,ode⟩

end TwoRadius.Orbit
