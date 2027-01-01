/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.BoxFiniteWindowShared
import RicciFlow.Bamler.Structure.RowBridgeEntropyRows
import RicciFlow.Bamler.Structure.RowBridgePoleNashClosed

/-! # Child (e′) of the shared finite-window bridge: the entropy bound at scale `1`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: the setting of Subsection 2.3
(l.640–671, noncollapsing (2.13) at l.661–665), the reduction at l.7393, and the limit over
`I_∞ = (-T_∞, 0]` of Section 15 (l.4484; Theorems 15.60 / 15.69 at l.5454, l.5582).

* `rowBridgeEntropyWindow`: the child (e′) `RowBridgeEntropyWindowStatement` of
  `BoxFiniteWindowShared.lean`, unconditionally. As for the frozen (e)
  (`rowBridgeEntropy_of_rows`, `T_∞ = ∞`), it is the row-level final-point floor
  `NoncollapsedRFLimit.eventually_final_nashFloor` at the scale `τ = 1`; that floor holds for
  every `T_∞` and needs only `-1 ∈ (-T_∞, 0)`, which is `1 < T_∞`. It uses the noncollapsing
  (2.13) at a row pole, `Lem_conv_P_star` at the final point and the two-scale bound with
  `R ≥ -n/(2c)` from the past room, and no limit-level Nash statement.
* `boxFiniteWindowShared_of_limitWindow`: the shared bridge `BoxFiniteWindowSharedStatement`
  over the child (b′) `RowBridgeLimitWindowStatement` alone (the frozen (a) is
  `rowBridgeTimeShift_closed`).
* `noncollapsedRFLimitRowBridgeFinite_of_limitWindow`: `hFinBridge` over (b′) alone.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open RicciFlow.Bamler.Entropy

namespace RicciFlow.Bamler.Structure

/-- **(e′) The entropy bound at scale `1`, for `T_∞ > 1`** (Bamler III, l.661–665 with
l.7393): the final-point row floor `eventually_final_nashFloor` at `τ = 1`, using
`-1 ∈ (-T_∞, 0)`. -/
theorem rowBridgeEntropyWindow {n : ℕ} [NeZero n] : RowBridgeEntropyWindowStatement n := by
  intro Y₀ τ₀ Tinf L h1 t' x' hconv
  have hm : (-1 : ℝ) ∈ limitTimes Tinf := ⟨by norm_num, by simpa using h1⟩
  exact L.eventually_final_nashFloor hconv one_pos (L.fullyDefined hm)

/-- **The shared finite-window bridge over (b′) alone**: the frozen (a) is
`rowBridgeTimeShift_closed` and (e′) is `rowBridgeEntropyWindow`. -/
theorem boxFiniteWindowShared_of_limitWindow {n : ℕ} [NeZero n]
    (hb : RowBridgeLimitWindowStatement n) : BoxFiniteWindowSharedStatement n :=
  boxFiniteWindowShared_of_children rowBridgeTimeShift_closed rowBridgeEntropyWindow hb

/-- **`hFinBridge` over (b′) alone** (Bamler III, l.7393 with the limit over `(-S, 0]`). -/
theorem noncollapsedRFLimitRowBridgeFinite_of_limitWindow {n : ℕ} [NeZero n]
    (hb : RowBridgeLimitWindowStatement n) : NoncollapsedRFLimitRowBridgeFiniteStatement n :=
  noncollapsedRFLimitRowBridgeFinite_of_shared (boxFiniteWindowShared_of_limitWindow hb)

end RicciFlow.Bamler.Structure
