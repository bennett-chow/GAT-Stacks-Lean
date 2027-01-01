/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevWideSlabFlatCentreSplit

/-! # (C1) `H_n`-centres at the slice `T - 125`

Bamler II (arXiv:2008.07093v3), `Prop_exist_H-center`, as used in Bamler III
(arXiv:2009.03243v2, `RF-30-arxiv-2.tex`), Claim `Cl_x_pp_no_expansion`, lines 7262–7284.

Proved here, with no new hypothesis: `weakBckwdsDevWideSlabCentreExists`, i.e.
`WeakBckwdsDevWideSlabCentreExistsStatement` (`WeakBckwdsDevWideSlabFlatCentreSplit.lean`).

*Route.* The kernel of a closed row is an evolving heat kernel on `[kernelStart, T]`; on the
regular slab the metric family is locally smooth and `∂ₜg = -2 Ric`, so the proved
`IsEvolvingHeatKernel.exists_isHnCenter` applies at `s = T - 125`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(C1) proved.** On a closed row whose kernel reaches back past `T - 126` and whose kernel
slab is regular, every `ν_{x, T; T - 125}` has an `H_n`-centre (Bamler II,
`Prop_exist_H-center`). -/
theorem weakBckwdsDevWideSlabCentreExists :
    WeakBckwdsDevWideSlabCentreExistsStatement.{u} E := by
  intro X hn ha hJ x
  let S := X.data.S
  have hflow : Ioo X.kernelStart X.time ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hSR : ∀ r ∈ Ioo X.kernelStart X.time, ∀ (y : X.data.M) (w : TangentSpace 𝓘(ℝ, E) y),
      -2 * ricciTensor (S.base.metric r) y w w ≤
        deriv (fun s => (S.base.metric s).inner y w w) r := by
    intro r hr y w
    have hh := (metricDerivAt S X.data.isSolution ⟨r, hflow hr⟩ y w w).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  let _ : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  exact X.isKernel.exists_isHnCenter hg hSR (by linarith only [ha])
    (by linarith only : X.time - 125 ≤ X.time) le_rfl x

end RicciFlow.Bamler.Structure
