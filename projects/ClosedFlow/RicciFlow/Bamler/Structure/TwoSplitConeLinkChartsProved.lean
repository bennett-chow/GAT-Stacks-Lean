/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.TwoSplitConeLinkChartsClosed
import RicciFlow.Bamler.Structure.Prop161Proved
import RicciFlow.Analysis.Manifold.PullbackMetricTransferProof
import RicciFlow.Bamler.Structure.NConeSectorMeasureProof
import RicciFlow.Bamler.Structure.NConeSectorFixedTruncationProof
import RicciFlow.Bamler.Structure.NConeSectorRowVertexProof

/-! # The cone-link charts `hCharts`, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Proposition 17.3, lines
~7303–7316. `twoSplitConeLinkCharts_closed` (`TwoSplitConeLinkChartsClosed.lean`) is closed
over five leaves, all now proved with no hypotheses:
* `hConeLimG`: `codimTwoConeSliceLimitGen` (`Prop161Proved.lean`, Lane C);
* `hPull`: `pullbackMetricTransfer` (`PullbackMetricTransferProof.lean`);
* `hMeas`, `hFix`, `hVert`: `nConeSectorMeasureGen_proved`,
  `nConeSectorFixedTruncationGen_proved`, `nConeSectorRowVertexGen_proved`.
So `TwoSplitConeLinkChartsStatement E` (`hCharts`) holds with no hypotheses. -/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`hCharts`, proved** (Bamler III, proof of Proposition 17.3). -/
theorem twoSplitConeLinkCharts_proved : TwoSplitConeLinkChartsStatement.{u} E :=
  twoSplitConeLinkCharts_closed codimTwoConeSliceLimitGen
    RicciFlow.Analysis.Manifold.pullbackMetricTransfer (nConeSectorMeasureGen_proved 4)
    (nConeSectorFixedTruncationGen_proved 4) (nConeSectorRowVertexGen_proved 4)

/-- **`hCharts` at C's consumer type** `TwoSplitConeLinkChartsStatement.{0} ℝ⁴`, proved. -/
theorem twoSplitConeLinkCharts_proved_euclidean :
    TwoSplitConeLinkChartsStatement.{0} (EuclideanSpace ℝ (Fin 4)) :=
  twoSplitConeLinkCharts_proved

end RicciFlow.Bamler.Structure
