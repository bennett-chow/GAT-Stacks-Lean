/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowCaptureAssembly

/-! Axiom check for the window capture of regular-scale row points over `L1`, `L3`, `L4a`, and
for the consumed declarations `selbr_window_rows_thm924` (`L2`) and `thm924`. -/

open RicciFlow.Bamler.Structure Bamler.MetricFlow.SmoothConvergence

#print axioms limitRowRegularScaleWindowCapture'_of_chart
#print axioms lrwc_window_transport
#print axioms limitRowRegularScaleWindowChart'_of_children
#print axioms selbr_window_rows_thm924
#print axioms thm924
#print axioms limitRowRegularScalePointLimit'_of_windowChildren
