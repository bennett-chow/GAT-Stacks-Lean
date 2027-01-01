/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevVaryingTargetJetBoundProofP
import RicciFlow.Bamler.Structure.WeakBckwdsDevVaryingTargetJetBoundProofL
import RicciFlow.Bamler.Structure.WeakBckwdsDevVaryingTargetJetBoundProofDA
import RicciFlow.Bamler.Structure.WeakBckwdsDevVaryingTargetJetBoundProofBJ

/-! # Child (J) of the varying-target transfer, proved; hence (T)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
line 7292. Assembles (J) from (L), (DA), (BJ), and (T) from (J) and the proved (D).
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped ContDiff Topology

namespace RicciFlow.Bamler.Structure

/-- **Child (J), proved.** -/
theorem weakBckwdsDevVaryingTargetJetBound : WeakBckwdsDevVaryingTargetJetBoundStatement :=
  weakBckwdsDevVaryingTargetJetBound_of_children vtjLocalIsometryJet vtjFirstDeriv vtjPullbackJet

/-- **Child (T) of the chart transfer, proved.** -/
theorem weakBckwdsDevVaryingTargetTransfer : WeakBckwdsDevVaryingTargetTransferStatement :=
  weakBckwdsDevVaryingTargetTransfer_of_jetBound weakBckwdsDevVaryingTargetJetBound

end RicciFlow.Bamler.Structure
