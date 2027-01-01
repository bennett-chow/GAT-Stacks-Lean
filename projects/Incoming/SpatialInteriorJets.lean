/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialJetStart
import SpatialSecondJet
import SpatialRaiseJet

/-! # Every finite order on a fixed inner ball -/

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

open private start_jets from SpatialJetStart
open private jet_lower from OriginalPotentialJetSourceSources
open private jet_mono jet_congr from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition
open private jet_plus from RicciFlow.Geometry.Flow.RicciFlow.NativePoissonCharts

/-- Induct on the requested order with an arbitrary intermediate
radius. At a successor the log volume needs only the preceding
potential bound. The final radius stays fixed. -/
theorem spatial_interior_jets [Nontrivial E] (x : G) (b : Frame)
    (r l R C : ℝ) (k : ℕ) : SpatialInteriorJets x b r l R C k := by
  unfold SpatialInteriorJets
  intro c hr sub hl hR hb hC
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let p := c x
  let U := ball p (3 * r)
  let V := ball p (2 * r)
  let t := 3 * r / 2
  let W := ball p t
  have hv : W ⊆ V := ball_subset_ball (by unfold t; linarith)
  have hw : W ⊆ U := hv.trans (ball_subset_ball (by linarith))
  have comp (s : ℝ) : IsCompact (closure (ball p s)) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have room {s a : ℝ} (lt : s < a) : closure (ball p s) ⊆ ball p a :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball lt)
  obtain ⟨T, B, hT, hB, base⟩ := start_jets x b r l R C k hr sub hl hR hb hC
  let goal := fun (m : ℕ) (s : ℝ) =>
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (h θ Ω : Form₂) (u : Sc) (f : E → ℝ),
      SpatialJetData x b r l R C (k + 3) h θ Ω u f →
      nativeJetBound (ball p s) D (m + 2) (fun z => u (c.symm z))
  have step (m : ℕ) (hm : m ≤ k) (s : ℝ) (hs : s < t) : goal m s := by
    induction m generalizing s with
    | zero =>
      obtain ⟨D, hd, second⟩ := spatial_second_jet W (ball p s) T (max C B)
        isOpen_ball (convex_ball _ _) (comp s) (room hs) hT (hC.trans (le_max_left _ _))
      refine ⟨D, hd, ?_⟩
      intro h θ Ω u f data
      obtain ⟨order, first⟩ := base h θ Ω u f data
      obtain ⟨hh, ph, ht, cl, ho, po, eq, ratio, _, bg, _, _⟩ := data
      have closed : DifferentialForm.exteriorDerivative Ω = 0 := by
        rw [eq]
        unfold manifoldDdc
        rw [DifferentialForm.exteriorDerivative_add, cl,
          DifferentialForm.exteriorDerivative_sq, zero_add]
      let g := spatialTensor x Ω
      have pos : nativePositiveChart c.target g := by
        obtain ⟨g', he, hp, _⟩ := native_chart_connection Ω ho po closed x
        have same : g' = g := by
          ext z a d
          exact he z a d
        exact same ▸ hp
      have frame := (native_chart_trace Ω ho po closed x g (fun _ _ _ => rfl)).1
      have law := spatial_chart_law x b U h θ Ω u l f sub hh ph ht cl ho po eq ratio
      exact second c.target g (spatialTensor x θ) _ pos frame (hw.trans sub)
        (fun z hz => order z (hv hz))
        (jet_mono (native_jet_restrict hw (jet_lower (Nat.zero_le _) bg)) (le_max_left _ _))
        (jet_mono first (le_max_right _ _)) (fun z hz => (law z (hw hz)).2.2.2.2)
    | succ m ih =>
      let a := (s + t) / 2
      have ha : a < t := by unfold a; linarith
      have inner : ball p a ⊆ W := ball_subset_ball ha.le
      have inc := inner.trans hw
      obtain ⟨D, hd, prev⟩ := ih (by omega) a ha
      let J₀ := max (max D C) (C + ‖l‖ * D)
      have hd' : D ≤ J₀ := (le_max_left D C).trans (le_max_left _ _)
      have hc' : C ≤ J₀ := (le_max_right D C).trans (le_max_left _ _)
      obtain ⟨F, hf, raise⟩ := spatial_raise_jet x b (ball p a) (ball p s) m T J₀
        isOpen_ball (convex_ball _ _) (inc.trans sub) (comp s)
        (room (by unfold a; linarith)) hT (hd.trans hd')
      refine ⟨F, hf, ?_⟩
      intro h θ Ω u f data
      have jet := prev h θ Ω u f data
      have order := (base h θ Ω u f data).1
      obtain ⟨hh, ph, ht, cl, ho, po, eq, ratio, reg, bg, _, _⟩ := data
      have law := spatial_chart_law x b U h θ Ω u l f sub hh ph ht cl ho po eq ratio
      have index : m + 1 ≤ k + 3 := by omega
      have sum := jet_plus isOpen_ball (native_jet_restrict inc (jet_lower index reg))
        (native_jet_smul l jet.1)
      have log : nativeJetBound (ball p a) J₀ (m + 1) (spatialLogVolume x b Ω) :=
        jet_mono (jet_congr isOpen_ball sum fun z hz => (law z (inc hz)).2.1.symm)
          (le_max_right _ _)
      exact raise θ Ω u ht cl ho po eq (fun z hz => order z (hv (inner hz)))
        (jet_mono (native_jet_restrict inc (jet_lower index bg)) hc') log (jet_mono jet hd')
  obtain ⟨D, hd, result⟩ := step k le_rfl r (by unfold t; linarith)
  exact ⟨D, hd, fun h θ Ω u f data => jet_lower (by omega) (result h θ Ω u f data)⟩


end MMPCheck.Projective
end
