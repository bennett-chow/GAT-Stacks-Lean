/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FlowIsometryRescaling
/-! # Composition of equal-time slice identifications
This law is independent of soliton data. The existing sliceCongr_rfl is the
identity law used alongside it.
-/
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Relabelling along two equal-time identities composes. -/
@[simp] theorem sliceCongr_sliceCongr (F : MetricFlow.{u} I) {r s t : I} (h₁ : r = s) (h₂ : s = t)
    (x : F.Slice r) : F.sliceCongr h₂ (F.sliceCongr h₁ x) = F.sliceCongr (h₁.trans h₂) x := by
  subst h₁ h₂
  rfl
end Bamler.MetricFlow
