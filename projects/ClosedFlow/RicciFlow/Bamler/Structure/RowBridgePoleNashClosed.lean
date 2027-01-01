/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowBridgePoleNashProof
import RicciFlow.Bamler.Structure.RowBridgeClosed

/-! # Child (a) of the row bridge, closed (Bamler III, Lemma 19.1 and l.7393)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Lemma 19.1 (`Lem_slight_timeshift`,
l.7380–7391) with the diagonal argument of l.7393.

* `rowBridgeTimeShift_closed`: the frozen child (a) `RowBridgeTimeShiftStatement`, with no
  remaining children (`rowBridgeTimeShift rowBridgePoleNash`).
* `rowBridgeTimeShiftLimit_of_rowBridgeLimit`: the frozen child (b) implies the add-only
  sibling `RowBridgeTimeShiftLimitStatement`.
* `noncollapsedRFLimitRowBridge_of_rowBridgeLimit`: the bridge over child (b) alone.

The bridge itself still rests on child (b) or on its sibling
`RowBridgeTimeShiftLimitStatement` (`noncollapsedRFLimitRowBridge_of_timeShiftLimit`).
-/

set_option autoImplicit false

namespace RicciFlow.Bamler.Structure

/-- **Child (a) of the row bridge, with no remaining children** (Bamler III, Lem 19.1 with the
diagonal argument of l.7393). -/
theorem rowBridgeTimeShift_closed {n : ℕ} [NeZero n] : RowBridgeTimeShiftStatement n :=
  rowBridgeTimeShift rowBridgePoleNash

/-- The frozen child (b) gives the add-only sibling, child (a) being closed. -/
theorem rowBridgeTimeShiftLimit_of_rowBridgeLimit {n : ℕ} [NeZero n]
    (hb : RowBridgeLimitStatement n) : RowBridgeTimeShiftLimitStatement n :=
  rowBridgeTimeShiftLimit_of_children rowBridgeTimeShift_closed hb

/-- **The row bridge over child (b) alone** (children (a) and (e) closed). -/
theorem noncollapsedRFLimitRowBridge_of_rowBridgeLimit {n : ℕ} [NeZero n]
    (hb : RowBridgeLimitStatement n) : NoncollapsedRFLimitRowBridgeStatement n :=
  noncollapsedRFLimitRowBridge_of_poleNash rowBridgePoleNash hb

end RicciFlow.Bamler.Structure
