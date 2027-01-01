/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialAffineBounds
import SpatialInteriorJets

/-! # Uniform gain for the preferred centered charts -/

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

local notation "Sc" => C^∞⟮I, G; ℝ⟯

open Metric

local notation "κ" => Fin (Module.finrank ℂ E)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ G] in
/-- Transfer the whole family on a single neighborhood. The restriction
of the inverse chart to the open agrees there for every member. -/
theorem spatial_centered_gain (Ω : TopologicalSpace.Opens G) (x : Ω)
    (e : Module.Basis κ ℂ E) (T : (κ → ℂ) → Ω) (u : ℕ → Sc) (r : ℝ) :
    SpatialCenteredGain Ω x e T u r := by
  unfold SpatialCenteredGain
  intro c hr chart jets
  let L := e.equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  let a := fun z => c x.val + L z
  have ha : Tendsto a (𝓝 0) (𝓝 (c x.val)) := by
    simpa only [a, map_zero, add_zero] using
      (show Continuous a from continuous_const.add L.continuous).tendsto 0
  have germ : (chartAt E x.val).symm =ᶠ[𝓝 (c x.val)]
      Subtype.val ∘ (chartAt E x).symm := Ω.chartAt_subtype_val_symm_eventuallyEq
  have near : ∀ᶠ z in 𝓝 0, a z ∈ ball (c x.val) r ∧ (T z).val = c.symm (a z) := by
    filter_upwards [ha.eventually (ball_mem_nhds _ hr), ha.eventually germ] with z hz eq
    rw [chart z]
    exact ⟨hz, eq.symm⟩
  obtain ⟨U, sub, op, hz⟩ := _root_.mem_nhds_iff.mp near
  let w := fun j z => u j (T z).val
  have all (k : ℕ) : Real.BoundsThrough U k w :=
    spatial_affine_bounds (ball (c x.val) r) U (c x.val) L k
      (fun j z => u j (c.symm z)) w isOpen_ball op (fun _ h => (sub h).1)
      (fun j _ h => congrArg (u j) (sub h).2) (jets (k + 1))
  refine ⟨U, op, hz, fun K _ inc => (all 1).reindex inc id, ?_⟩
  intro k K _ inc _ Z _ small
  exact (all (k + 2)).reindex (small.trans (interior_subset.trans inc)) id

/-- Only the finite-order data and the fixed chart enter. The
auxiliary constants can be chosen anew for each requested order. -/
theorem spatial_family_gain [Nontrivial E] (Ω : TopologicalSpace.Opens G) (x : Ω)
    (e : Module.Basis κ ℂ E) (T : (κ → ℂ) → Ω) (r l : ℝ) (u : ℕ → Sc) :
    SpatialFamilyGain Ω x e T r l u := by
  unfold SpatialFamilyGain
  intro c hr sub hl chart data
  apply spatial_centered_gain Ω x e T u r hr chart
  intro k
  obtain ⟨b, R, C, hR, hb, hc, hdata⟩ := data k
  obtain ⟨D, hd, bound⟩ := spatial_interior_jets x.val b r l R C k hr sub hl hR hb hc
  refine ⟨D, zero_le_one.trans hd, fun j => ?_⟩
  obtain ⟨h, θ, Ξ, f, eq⟩ := hdata j
  exact bound h θ Ξ (u j) f eq


end MMPCheck.Projective
end
