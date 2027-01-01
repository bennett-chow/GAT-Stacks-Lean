/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowHeatChartGradProof

/-! # Axiom audit: the chart gradient bound for heat solutions on limit rows

Bamler II Theorem 9.31; Bamler III arXiv:2009.03243v2 (child (E-y-ii-a) of
`Lem_splitting_map_HE_control_beyond` along the glued maps).
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.limitRowHeatChartGrad
#print axioms RicciFlow.Bamler.Structure.lrhcg_read_setup
#print axioms RicciFlow.Bamler.Structure.lrhcg_metric_contDiffAt
#print axioms RicciFlow.Bamler.Structure.lrhcg_time_contDiffAt
#print axioms RicciFlow.Bamler.Structure.lrhcg_coeffSmooth
#print axioms RicciFlow.Bamler.Structure.lrhcg_region_setup
#print axioms RicciFlow.Bamler.Structure.lrhcg_rowMetric_contDiffAt
#print axioms RicciFlow.Bamler.Structure.lrhcg_rowTime_contDiffAt
#print axioms RicciFlow.Bamler.Structure.lrhcg_mem_star
#print axioms RicciFlow.Bamler.Structure.lrhcg_mem_region_star
#print axioms RicciFlow.Bamler.Structure.lrhcg_elliptic
#print axioms RicciFlow.Bamler.Structure.lrhcg_metricCompact
#print axioms RicciFlow.Bamler.Structure.lrhcg_inputJetBound
#print axioms RicciFlow.Bamler.Structure.lrhcg_coeffBound
#print axioms RicciFlow.Bamler.Structure.lrhcg_moving_contMDiffAt
#print axioms RicciFlow.Bamler.Structure.lrhcg_rowTime_mem
#print axioms RicciFlow.Bamler.Structure.lrhcg_read_contDiffAt
#print axioms RicciFlow.Bamler.Structure.lrhcg_heatDrift
