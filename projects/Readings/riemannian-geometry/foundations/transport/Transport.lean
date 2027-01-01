import DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction.Endpoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Restarting parallel transport at any time in a closed interval

Ziyang Qin's DifferentialGeometry 10ddf1ae376ca4679fbeca5631e37de9f1a32342
and Mathlib c55e6e786f49471c72fbddbec5415808896aec1e.
Transport in either time direction, with the starting value allowed at
an interior time. The last section checks the rotating frame calculation.
-/

noncomputable section
open Set Manifold DifferentialGeometry DifferentialGeometry.Geometry
open scoped Topology Manifold ContDiff
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

namespace RestartTransport

section Curve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ)
  {s t u L : ℝ}

/-- A differentiable parallel field, with the equations imposed on the closed interval. -/
def OnInterval (L : ℝ) (V : ∀ r, TangentSpace I (γ r)) : Prop :=
  (∀ r ∈ Icc 0 L, DifferentiableAt ℝ (chartRepAt (I := I) γ V r) r) ∧
  (∀ r ∈ Icc 0 L, covDerivAlong (I := I) g γ V r = 0)

include hγ in
theorem unique {V W : ∀ r, TangentSpace I (γ r)}
    (hv : OnInterval g γ L V) (hw : OnInterval g γ L W)
    (hs : s ∈ Icc 0 L) (he : V s = W s) :
    ∀ r ∈ Icc 0 L, V r = W r :=
  parallel_transport_unique_of_eq_at_point g γ le_rfl hγ V W hv.1 hw.1 hv.2 hw.2 hs he

theorem solution (hL : 0 < L) (v : TangentSpace I (γ 0)) :
    OnInterval g γ L (parallelTransportSectionOnIcc g γ hγ hL v) :=
  ⟨fun _ hr => parallelTransportSectionOnIcc_differentiableAt g γ hγ hL v hr,
   fun _ hr => parallelTransportSectionOnIcc_covDerivAlong g γ hγ hL v hr⟩

/-- Identify the initial tangent space with the tangent space at any nonnegative time. -/
def reach (ht : 0 ≤ t) : TangentSpace I (γ 0) ≃ₗ[ℝ] TangentSpace I (γ t) :=
  if h : 0 < t then parallelTransportLinearEquivOnIcc g γ hγ h
  else by
    have e := le_antisymm (le_of_not_gt h) ht
    subst t
    exact LinearEquiv.refl ℝ _

theorem reach_zero (v : TangentSpace I (γ 0)) :
    reach g γ hγ (le_refl 0) v = v := by
  simp [reach]

theorem reach_section (hL : 0 < L) (ht : t ∈ Icc 0 L) (v : TangentSpace I (γ 0)) :
    reach g γ hγ ht.1 v = parallelTransportSectionOnIcc g γ hγ hL v t := by
  rcases ht.1.eq_or_lt with h | h
  · subst t
    rw [reach_zero, parallelTransportSectionOnIcc_initial]
  · rw [reach, dite_eq_left h, parallelTransportLinearEquivOnIcc_apply]
    exact parallelTransportSectionOnIcc_eq_of_mem g γ hγ h hL v ⟨ht.1, le_rfl⟩ ht

theorem reach_inner (ht : 0 ≤ t) (v w : TangentSpace I (γ 0)) :
    g.inner (γ t) (reach g γ hγ ht v) (reach g γ hγ ht w) = g.inner (γ 0) v w := by
  rcases ht.eq_or_lt with h | h
  · subst t
    rw [reach_zero, reach_zero]
  · rw [reach, dite_eq_left h]
    exact parallelTransportLinearEquivOnIcc_inner g γ hγ h v w

/-- Move from time s back to the initial fiber and out again to time t. -/
def move (hs : 0 ≤ s) (ht : 0 ≤ t) : TangentSpace I (γ s) ≃ₗ[ℝ] TangentSpace I (γ t) :=
  (reach g γ hγ hs).symm.trans (reach g γ hγ ht)

theorem same (hs : 0 ≤ s) (v : TangentSpace I (γ s)) :
    move g γ hγ hs hs v = v :=
  (reach g γ hγ hs).apply_symm_apply v

theorem compose (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) (v : TangentSpace I (γ s)) :
    move g γ hγ ht hu (move g γ hγ hs ht v) = move g γ hγ hs hu v := by
  simp only [move, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

theorem back (hs : 0 ≤ s) (ht : 0 ≤ t) (v : TangentSpace I (γ s)) :
    move g γ hγ ht hs (move g γ hγ hs ht v) = v := by
  rw [compose, same]

theorem metric (hs : 0 ≤ s) (ht : 0 ≤ t) (v w : TangentSpace I (γ s)) :
    g.inner (γ t) (move g γ hγ hs ht v) (move g γ hγ hs ht w) =
      g.inner (γ s) v w := by
  let P := reach g γ hγ hs
  have h := reach_inner g γ hγ hs (P.symm v) (P.symm w)
  rw [show reach g γ hγ hs = P from rfl, P.apply_symm_apply, P.apply_symm_apply] at h
  simp only [move, LinearEquiv.trans_apply, reach_inner]
  exact h.symm

theorem restart (hL : 0 < L) (hs : s ∈ Icc 0 L) (v : TangentSpace I (γ s)) :
    ∃ V : ∀ r, TangentSpace I (γ r), OnInterval g γ L V ∧ V s = v ∧
      ∀ t, ∀ ht : t ∈ Icc 0 L, V t = move g γ hγ hs.1 ht.1 v := by
  let x := (reach g γ hγ hs.1).symm v
  refine ⟨_, solution g γ hγ hL x, ?_, ?_⟩
  · rw [← reach_section g γ hγ hL hs]
    exact (reach g γ hγ hs.1).apply_symm_apply v
  · exact fun _ ht => (reach_section g γ hγ hL ht x).symm

theorem carries (hL : 0 < L) (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L)
    {V : ∀ r, TangentSpace I (γ r)} (hv : OnInterval g γ L V) :
    move g γ hγ hs.1 ht.1 (V s) = V t := by
  obtain ⟨W, hw, he, hm⟩ := restart g γ hγ hL hs (V s)
  exact (hm t ht).symm.trans (unique g γ hγ hw hv hs he t ht)

theorem independent_of_start (hL : 0 < L) (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L)
    {V : ∀ r, TangentSpace I (γ r)} (hv : OnInterval g γ L V) :
    (reach g γ hγ hs.1).symm (V s) = (reach g γ hγ ht.1).symm (V t) := by
  apply (reach g γ hγ ht.1).injective
  rw [LinearEquiv.apply_symm_apply]
  exact carries g γ hγ hL hs ht hv

end Curve

section Turning

open Real

theorem components (a k t : ℝ) :
    HasDerivAt (fun u => cos (a - u*k)) (k*sin (a - t*k)) t ∧
    HasDerivAt (fun u => sin (a - u*k)) (-k*cos (a - t*k)) t := by
  have h : HasDerivAt (fun u : ℝ => a - u*k) (-k) t := by
    simpa using (hasDerivAt_id' t).mul_const k |>.const_sub a
  constructor
  · convert h.cos using 1
    ring
  · convert h.sin using 1
    ring

theorem oriented_area (s : ℝ) :
    2*π*(1-s) - (-2*π*s) = 2*π := by
  ring

end Turning

end RestartTransport
