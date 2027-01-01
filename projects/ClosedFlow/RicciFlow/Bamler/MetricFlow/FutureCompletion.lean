/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.Order.RightLimitClosure
import RicciFlow.Bamler.MetricFlow.FlowIsometry
import RicciFlow.Bamler.MetricFlow.TimeContinuity
import RicciFlow.Bamler.MetricFlow.Support
/-! # The data of a future completion
This implements the completion definition using our recorded intersection
convention for intrinsic support. The source support characterization does not
determine a set when no later conjugate probability flow exists. Existence and
uniqueness are separate theorems; neither is supplied by the structure.
-/
open Set
open scoped NNReal
namespace Bamler.MetricFlow
universe u
/-- Journal Definition 4.15: an extension to all right-limit times, with future
continuity and full intrinsic support at the new times, and a finite global
concentration constant. The embedding is onto each old slice. -/
structure FutureCompletion {I : Set ℝ} (F : MetricFlow.{u} I) where
  /-- The actual extended metric flow. -/
  flow : MetricFlow.{u} (rightLimitClosure I)
  /-- The original flow identifies isometrically with the old-time restriction. -/
  embedding : FlowIsometricEmbedding F flow (subset_rightLimitClosure I)
  /-- Future continuity at each newly added time. -/
  futureContinuous : ∀ t : rightLimitClosure I, (t : ℝ) ∉ I → flow.IsFutureContinuousAt t
  /-- A finite nonnegative concentration constant for the extension. -/
  concentrationConstant : ℝ≥0
  /-- The extension satisfies concentration with this constant. -/
  concentrated : flow.IsHConcentrated concentrationConstant
  /-- Every new slice equals its intrinsic support. -/
  fullSupport : ∀ t : rightLimitClosure I, (t : ℝ) ∉ I → flow.sliceSupport t = univ


end Bamler.MetricFlow
