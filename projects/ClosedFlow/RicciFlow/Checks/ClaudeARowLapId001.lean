/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550RowSliceChartLaplacianIdentityChildren

/-! Axiom audit (Claude A): `Thm1550RowSliceChartLaplacianIdentityStatement` over its children
(`Thm1550RowSliceChartLaplacianIdentityChildren.lean`), and the proved children (a), (c). -/

set_option autoImplicit false

#check @RicciFlow.Bamler.Structure.RlapidEuclidOpenLaplacianStatement
#check @RicciFlow.Bamler.Structure.RlapidRowChartLocalDiffeoStatement
#check @RicciFlow.Bamler.Structure.rlapid_laplacian_localPull_cross
#check @RicciFlow.Bamler.Structure.rlapid_map_laplacian
#check @RicciFlow.Bamler.Structure.rlapidRowChartLocalDiffeo
#check @RicciFlow.Bamler.Structure.thm1550RowSliceChartLaplacianIdentity_of_children
#check @RicciFlow.Bamler.Structure.thm1550RowSliceChartLaplacianIdentity_of_euclid

#print axioms RicciFlow.Bamler.Structure.rlapid_laplacian_localPull_cross
#print axioms RicciFlow.Bamler.Structure.rlapid_map_laplacian
#print axioms RicciFlow.Bamler.Structure.rlapidRowChartLocalDiffeo
#print axioms RicciFlow.Bamler.Structure.thm1550RowSliceChartLaplacianIdentity_of_children
#print axioms RicciFlow.Bamler.Structure.thm1550RowSliceChartLaplacianIdentity_of_euclid
