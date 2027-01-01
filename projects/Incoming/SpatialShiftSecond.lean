/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialShiftJetInputs

/-! # Absorb the shifted source on the given atlas -/

noncomputable section

open Filter Set DifferentialGeometry ComplexManifold
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "Frame" => Module.Basis (Fin (Module.finrank ℝ E)) ℝ E
local notation "Bilin" => (E →L[ℝ] E →L[ℝ] ℝ)


open ComplexManifold.PotentialCurrent
open private chart_twist from OriginalKahlerConnectionSources

local notation "Form₂" => DifferentialForm I G 2
local notation "J" => canonicalRealTangentJ (E := E) (M := G)
local notation "Sc" => C^∞⟮I, G; ℝ⟯

open Metric

open private jet_mono from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition
open private jet_plus from RicciFlow.Geometry.Flow.RicciFlow.NativePoissonCharts

private theorem shift_cost (L A C a D : ℝ) (hL : 0 < L) :
    L * ((1 + ‖a‖) * (A * C + (2 * L * (1 + ‖a‖))⁻¹ * D) + C) =
    L * ((1 + ‖a‖) * (A * C) + C) + D / 2 := by
  have h : 0 < 1 + ‖a‖ := by positivity
  field_simp
  ring

/-- Interpolate the unknown scalar on the doubled balls with
coefficient chosen after the unshifted Schauder constant. This
spends only half the provisional bound for the second derivatives. -/
theorem spatial_shift_second [Nontrivial E] (a : ℝ) :
    SpatialShiftSecond (E := E) (G := G) a := by
  intro N x r s c U V O p hr cov hs R C hR hC
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  have hk (i) : IsCompact (closure (O i)) :=
    (isCompact_closedBall _ (s i)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  have hv (i) : closure (O i) ⊆ V i :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (hs i).2)
  obtain ⟨L,hL,sch⟩ := native_atlas_schauder x r s hr cov hs R hR
  have lp := zero_lt_one.trans_le hL
  have cp := zero_lt_one.trans_le hC
  let ε := (2 * L * (1 + ‖a‖))⁻¹
  have ep : 0 < ε := by unfold ε; positivity
  obtain ⟨A,hA,interp⟩ := native_atlas_interpolation x r hr cov ε ep
  have ap := zero_lt_one.trans_le hA
  let H := L * ((1 + ‖a‖) * (A * C) + C)
  have hp : 0 < H := by unfold H; positivity
  refine ⟨max 1 (3 * H),le_max_left _ _,?_⟩
  intro u hu eq
  suffices h : ∀ i, nativeJetBound (O i) (3 * H) 2 (u ∘ p i) from
    fun i => jet_mono (h i) (le_max_right _ _)
  refine native_jet_absorption E O (fun i => u ∘ p i) H (fun _ => isOpen_ball) hk
    (fun i z hz => (eq i).1 z (hv i hz)) hp ?_
  intro D hd hj
  let B := A * C + ε * D
  have hb : 0 < B := by unfold B; positivity
  let F := (1 + ‖a‖) * B + C
  have cf : C ≤ F := le_add_of_nonneg_left (by positivity)
  have bf : ‖a‖ * B + C ≤ F := by
    unfold F
    exact add_le_add_left (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hb.le) _
  have cost : L * F = H + D / 2 := shift_cost L A C a D lp
  rw [← cost]
  refine sch u F (cp.trans_le cf) (fun y => (hu y).trans cf) ?_
  intro i
  have h₁ := interp u C D cp.le hd hu
    (fun j => native_jet_restrict (ball_subset_ball (hs j).1) (hj j)) i
  obtain ⟨smooth,g,f,pos,frame,order,src,law⟩ := eq i
  have bound := jet_mono (jet_plus isOpen_ball (native_jet_smul a h₁.1) src) bf
  exact ⟨smooth,g,fun z => a * u (p i z) + f z,pos,frame,order,bound.2,law⟩


end MMPCheck.Projective
end
