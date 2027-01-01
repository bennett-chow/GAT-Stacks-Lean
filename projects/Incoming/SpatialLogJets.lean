/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialLogDeterminant

/-! # Logarithmic error at a fixed derivative order -/

noncomputable section
open scoped Matrix.Norms.Elementwise Topology ContDiff
open Filter Set Matrix DifferentialGeometry.PDE.RicciFlow

namespace MMPCheck.Projective

open private jet_scale from OriginalJetCompositionSources
open private jet_congr from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition

/-- Bound the normalized smooth coefficient on the full compact
range first. Scaling by s² comes after differentiation in space. -/
theorem spatial_log_jets : SpatialLogJets := by
  intro E _ _ m k Mat D K L hK hp hL
  obtain ⟨R,h⟩ := spatial_log_determinant m
  have hR (z : D) (hz : z ∈ K) : ContDiffAt ℝ ∞ R z := by
    obtain ⟨⟨A,B⟩,s⟩ := z
    exact (h A B s (hp _ hz).1 (hp _ hz).2).1
  obtain ⟨C,hc,hC⟩ := native_jet_composition E D k K R L hK hR hL
  refine ⟨C,hc,?_⟩
  intro U hu A B s f hm hf
  refine jet_congr hu (jet_scale hu (sq_nonneg s) (hC U hu f hm hf)) ?_
  intro x hx
  obtain ⟨ha,hb⟩ := hp _ (hm hx)
  exact (h (A x) (B x) s ha hb).2.symm


end MMPCheck.Projective
end
