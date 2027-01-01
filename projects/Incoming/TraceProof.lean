/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
-- Private adaptation retaining smoothing for the same incoming rows.
import TraceContract
import CompactProof
import LinesProof
import TraceUse12

/-! # Recover the incoming application from compact linear tests -/

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DifferentialGeometry.PDE.RicciFlow

universe uChart uDivisor

/-- On the same complex points use the compact linear charts throughout.
Only the higher-dimensional argument invokes the exceptional hypothesis. -/
theorem native_disc_point_linear_trace :
    nativeDiscPointLinearTraceContract.{uChart, uDivisor} := by
  intro τ h
  obtain ⟨hs, he⟩ := (native_disc_point_compact_reduction τ).2 h
  constructor
  · intro hf
    exact (LinearUse.native_disc_iso_marking_pointcommonlimit_trace.{uChart, uDivisor}).1
      τ (he.mpr hf) hs
  intro n t ℬ 𝒞 w v₁ hw h₁ X X' _ _ π j _ i' _ s' hi hj hd hn hπ hn'
  obtain ⟨hiπ, hc⟩ := native_disc_point_curve_lines.{uChart} n t π j i' s' hi hj hd hn hπ hn'
  refine ⟨hiπ, ?_⟩
  intro Y N
  let := τ (π ≫ s')
  let := τ s'
  intro m ε q
  obtain ⟨ty, cy, hy⟩ := hs (π ≫ s') n j hj
  obtain ⟨tn, cn, hx⟩ := hs s' t i' hi
  exact ⟨cy, ty, tn, cn, hc hy hx⟩

end DifferentialGeometry.PDE.RicciFlow
end
