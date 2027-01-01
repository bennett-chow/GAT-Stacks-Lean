/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialFixedInputs
import SpatialCoverEnlarge
import SpatialBackgroundJets

/-! # The fixed chart data in the positive exponential problem -/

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

open scoped Matrix.Norms.Elementwise
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

local notation "Met" => SmoothRiemannianMetric I G

open IsManifold Manifold
open private tensor_smooth from SpatialBackgroundJets
open private jet_mono jet_congr jet_zero from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition
open private jet_plus from RicciFlow.Geometry.Flow.RicciFlow.NativePoissonCharts

/-- Add the prescribed linear path on the larger balls before
adding the logarithm of the fixed reference volume. -/
theorem spatial_fixed_atlas {N : ℕ} (x : Fin N → G) (r : Fin N → ℝ)
    (b : Frame) (m : ℕ) (θ : Form₂) (z : Sc) : SpatialFixedAtlas x r b m θ z := by
  unfold SpatialFixedAtlas
  intro c U V p hr cov ht pt
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  have op (i) : IsOpen (V i) := isOpen_ball
  have hk (i) : IsCompact (closure (V i)) :=
    (isCompact_closedBall _ (3 * r i)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  have hs (i) : closure (V i) ⊆ (c i).target :=
    closure_ball_subset_closedBall.trans (hr i).2
  have inc (i) : U i ⊆ V i := ball_subset_ball (by linarith [(hr i).1])
  have hz (i) (y) (hy : y ∈ closure (V i)) : ContDiffAt ℝ ∞ (z ∘ p i) y := by
    have hi : c i ∈ maximalAtlas I ∞ G := chart_mem_maximalAtlas (x i)
    exact contMDiffAt_iff_contDiffAt.mp
      (z.contMDiff.contMDiffAt.comp y (contMDiffAt_symm_of_mem_maximalAtlas hi (hs i hy)))
  obtain ⟨B,hB,source,form,volume⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((native_compact_jets m V (fun i => z ∘ p i) op hk hz).and
    ((native_compact_jets m V (fun i => spatialTensor (x i) θ) op hk
      (fun i y hy => tensor_smooth _ _ _ (hs i hy))).and
    (native_compact_jets m V (fun i => spatialLogVolume (x i) b θ) op hk
      (fun i y hy => spatial_reference_jet _ _ _ ht pt _ (hs i hy)))))).exists
  obtain ⟨L,hL,enlarge⟩ := spatial_cover_enlarge m x r hr cov 1 zero_le_one
  have hC : B ≤ L + B + B := by linarith
  refine ⟨L + B + B, hB.trans hC, ?_, ?_, fun i => jet_mono (form i) hC, ?_⟩
  · intro y
    obtain ⟨i,v,hv,rfl⟩ := cov y
    exact ((jet_zero (source i)).2.1 v (inc i hv)).trans hC
  · intro i
    exact jet_mono (native_jet_smul (-2) (source i)) (by
      rw [Real.norm_eq_abs]
      norm_num
      linarith)
  intro t ht' f e he err
  have big := enlarge _ (fun i => jet_mono (err i) he)
  have cap (i) : nativeJetBound (V i) (L + B) m (f ∘ p i) := by
    have lim : ‖t‖ * B ≤ B := by
      rw [Real.norm_eq_abs,abs_of_nonneg ht'.1]
      exact mul_le_of_le_one_left (zero_le_one.trans hB) ht'.2
    refine jet_congr (op i) (jet_plus (op i) (big i)
      (jet_mono (native_jet_smul t (source i)) lim)) ?_
    intro y _
    exact sub_add_cancel (f (p i y)) (t * z (p i y))
  have le : L + B ≤ L + B + B := by linarith
  refine ⟨fun i => jet_mono (native_jet_restrict (inc i) (cap i)) le, ?_,
    fun i => jet_plus (op i) (cap i) (volume i)⟩
  intro y
  obtain ⟨i,v,hv,rfl⟩ := cov y
  rw [← Real.norm_eq_abs]
  exact ((jet_zero (cap i)).2.1 v (inc i hv)).trans le


end MMPCheck.Projective
end
