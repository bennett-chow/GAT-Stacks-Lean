/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialShiftJetInputs
import OriginalNestedSchauderSources

/-! # Higher interior estimates with a constant linear shift -/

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

/-- The larger ball supplies k + 2 derivatives of u. Its first
k + 1 derivatives suffice for the shifted right hand side on that
ball, so no extra derivative of the given source is needed. -/
theorem spatial_shift_higher [Nontrivial E] (p : E) (r s a : ℝ) (k : ℕ) :
    SpatialShiftHigher p r s a k := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  unfold SpatialShiftHigher
  dsimp only
  intro hr hrs
  induction k generalizing r with
  | zero =>
    intro R C _ hc
    refine ⟨C, hc, ?_⟩
    intro U g _ _ _ _ Q u f _ _ hu _ _
    exact native_jet_restrict (ball_subset_ball hrs.le) hu
  | succ k ih =>
    intro R C hR hC
    let t := (r + s) / 2
    have hrt : r < t := by unfold t; linarith
    have hts : t < s := by unfold t; linarith
    have hv : ball p t ⊆ ball p s := ball_subset_ball hts.le
    have hk : IsCompact (closure (ball p r)) :=
      (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
        closure_ball_subset_closedBall
    obtain ⟨B,_,hb⟩ := ih t (hr.trans hrt) hts R C hR hC
    let D := max (max C B) (‖a‖ * B + C)
    have cd : C ≤ D := (le_max_left _ _).trans (le_max_left _ _)
    have bd : B ≤ D := (le_max_right _ _).trans (le_max_left _ _)
    obtain ⟨L,hL,hl⟩ := native_higher_schauder E (ball p t) (ball p r) isOpen_ball
      (convex_ball _ _) hk (closure_ball_subset_closedBall.trans
        (closedBall_subset_ball hrt)) (k + 1) R D hR (hC.trans cd)
    refine ⟨L,hL,?_⟩
    intro U g hg hd hs hG Q u f he hq hu hf hp
    have hj := hb U g hg hd hs hG Q u f he hq.1 hu hf.1 hp
    have source := jet_plus isOpen_ball (native_jet_smul a hj.1) (native_jet_restrict hv hf)
    exact hl U g hg hd (hv.trans hs) (fun z hz => hG z (hv hz)) Q u
      (fun z => a * u z + f z) (fun z hz => he z (hv hz))
      (jet_mono (native_jet_restrict hv hq) cd) (jet_mono hj bd)
      (jet_mono source (le_max_right _ _)) (fun z hz => hp z (hv hz))


end MMPCheck.Projective
end
