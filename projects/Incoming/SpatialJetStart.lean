/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialInitialJet
import SpatialBallFirst

/-! # Uniform estimates before differentiating the equation -/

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

open private jet_lower from OriginalPotentialJetSourceSources

private theorem start_jets (x : G) (b : Frame) (r l R C : ℝ) (k : ℕ)
    (hr : 0 < r) (sub : ball (chartAt E x x) (3 * r) ⊆ (chartAt E x).target)
    (hl : 0 ≤ l) (hR : 1 ≤ R) (hb : ∀ i, ‖b i‖ ≤ R) (hC : 1 ≤ C) :
    let c := chartAt E x
    ∃ T B : ℝ, 1 ≤ T ∧ 1 ≤ B ∧ ∀ (h θ Ω : Form₂) (u : Sc) (f : E → ℝ),
      SpatialJetData x b r l R C (k + 3) h θ Ω u f →
      SpatialMetricFirst (ball (c x) (2 * r)) (spatialTensor x Ω) T ∧
        nativeJetBound (ball (c x) (3 * r / 2)) B 1 (fun z => u (c.symm z)) := by
  intro c
  obtain ⟨D, _, der⟩ := spatial_ball_first x b r l R C hr sub hl hR hb (zero_le_one.trans hC)
  let T := max R D
  have ht : 1 ≤ T := hR.trans (le_max_left _ _)
  obtain ⟨B, hp, init⟩ := spatial_initial_jet (c x) r T C hr ht hC
  refine ⟨T, B, ht, hp, ?_⟩
  intro h θ Ω u f data
  obtain ⟨hh, ph, hθ, cl, ho, po, form, ratio, hj, ha, order, size⟩ := data
  have A := jet_lower (by omega : 1 ≤ k + 3) ha
  have bound := der h θ Ω u f hh ph hθ cl ho po form ratio
    (jet_lower (by omega : 3 ≤ k + 3) hj) A order
  let V := ball (c x) (2 * r)
  have inside : V ⊆ ball (c x) (3 * r) := ball_subset_ball (by linarith)
  have first : SpatialMetricFirst V (spatialTensor x Ω) T := by
    intro z hz
    refine ⟨?_, fun a d v h₁ h₂ h₃ => (bound z (ball_subset_closedBall hz)
      a d v h₁ h₂ h₃).trans (le_max_right _ _)⟩
    intro a
    obtain ⟨lo, hi⟩ := order z (inside hz) a
    have pos := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans lo) (zero_lt_one.trans_le hR)
    exact ⟨lo.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) pos),
      hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩
  refine ⟨first, init _ _ _ first (native_jet_restrict inside A) ?_⟩
  intro z hz
  have law := spatial_chart_law x b _ h θ Ω u l f sub hh ph hθ cl ho po form ratio z (inside hz)
  exact ⟨law.1, size z (inside hz), law.2.2.2.2⟩


end MMPCheck.Projective
end
