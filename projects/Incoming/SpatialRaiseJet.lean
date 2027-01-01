/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialJetInputs

/-! # Higher local estimates for the actual potential -/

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

open private jet_zero jet_mono from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition

/-- Apply the direction equation with no centering shift. The chart,
volume basis, varying orthonormal basis and trace all use one form. -/
theorem spatial_raise_jet [Nontrivial E] (x : G) (b : Frame)
    (V O : Set E) (k : ℕ) (R C : ℝ) : SpatialRaiseJet x b V O k R C := by
  unfold SpatialRaiseJet
  intro c op cv sub co inside hr hc
  obtain ⟨B, hb, source⟩ := native_potential_jet_source E k R C hr hc
  obtain ⟨D, hd, gain⟩ := native_higher_schauder E V O op cv co inside k R B hr (hc.trans hb)
  refine ⟨max C D, hc.trans (le_max_left _ _), ?_⟩
  intro θ Ω u ht cl ho po eq order hA hL hu
  have closed : DifferentialForm.exteriorDerivative Ω = 0 := by
    rw [eq]
    unfold manifoldDdc
    rw [DifferentialForm.exteriorDerivative_add, cl, DifferentialForm.exteriorDerivative_sq,
      zero_add]
  let g := spatialTensor x Ω
  let A := spatialTensor x θ
  let w := fun z => u (c.symm z)
  have pos : nativePositiveChart c.target g := by
    obtain ⟨g', he, hp, _⟩ := native_chart_connection Ω ho po closed x
    have same : g' = g := by
      ext z a d
      exact he z a d
    exact same ▸ hp
  have frame := (native_chart_trace Ω ho po closed x g (fun _ _ _ => rfl)).1
  have line (z : E) (hz : z ∈ V) (a : E) :
      g z a a = A z a a + spatialPlaneTrace w z a / 2 := by
    unfold g
    rw [eq]
    exact congrArg (fun r : ℝ => A z a a + r) ((native_chart_ddc x u z (sub hz)).2 a)
  obtain ⟨Q, hQ, hframe, rhs⟩ := source V g A w (spatialLogVolume x b Ω) op
    (fun z hz => (pos.2 z (sub hz)).1) (fun z hz v => ((order z hz).1 v).1)
    (fun z hz => pos.1.2.2.1 z (sub hz))
    (fun z hz => (native_chart_swap θ ht cl x).1.2.2.1 z (sub hz)) line hu hA hL
  refine ⟨jet_mono (native_jet_restrict (subset_closure.trans inside) hu) (le_max_left _ _), ?_⟩
  intro v hv
  refine jet_mono (gain c.target g pos frame sub order Q _ _ hframe hQ
    (jet_mono (hu.2 v hv) hb) (rhs v hv) ?_) (le_max_right _ _)
  intro z hz
  obtain ⟨d, hm⟩ := frame z (sub hz)
  have diff := ((jet_zero hA).1 z hz).differentiableAt (by simp)
  have hdir := native_chart_potential_direction θ u (eq ▸ ho) (eq ▸ po) cl x A
    (fun _ _ _ => rfl) z (sub hz) diff b d (by rw [← eq]; exact hm) 0 v
  rw [hframe z hz d hm]
  rw [← eq] at hdir
  simpa [nativeFrozenTraceMap, nativeMetricTrace] using! hdir


end MMPCheck.Projective
end
