/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFlatComponentChildren
import RicciFlow.Bamler.Structure.ClosedUnitSourceRegularPole

/-! # The base rows are scale-normalized almost static (`CentredBaseRowStaticStatement`)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, line 7136: hypothesis (A) of
`Thm_limit_from_static` at the static point `(pᵢ, zᵢ)`, at scale `r = 1`.

The row binder `CentredPastRows.static` is
`IsScaleNormalizedAlmostStatic (X i).data.S (X i).kernel zᵢ δᵢ 1 pᵢ`. It is transported field by
field to the base row (time-restricted solution, regular-slab kernel `basePole`):

* `time_domain`: the base-row carrier is exactly `[zᵢ - δᵢ⁻¹, zᵢ]`;
* the metric of `timeRestrict` is the original metric (definitionally);
* on the band `[zᵢ - δᵢ⁻¹, zᵢ - δᵢ]` every time is `< zᵢ`, so the conjugate kernel measures at
  pole `zᵢ` agree (`atRegularPole_conjugateKernelMeasure_eq`), which moves `ricci_energy` and
  `scalar_upper`; `scalar_lower` reads the metric only.

No literal `IsAlmostStatic` is used, and the scale is `r = 1` on both sides.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`CentredBaseRowStaticStatement`** (Bamler III line 7136): the base rows, pointed at the
static point `(pᵢ, zᵢ)` with the regular-slab kernel, are scale-normalized `(δᵢ, 1)`-static. -/
theorem centredBaseRowStatic : CentredBaseRowStaticStatement.{u} E := by
  intro _ _ A X e y w T₀ L z p B δ D h Y hent i
  have hs := h.static i
  have hTX : (z i).time ≤ (X i).time := by linarith [h.time i]
  -- the conjugate measures agree on the band, where every time is before the pole `zᵢ`
  have hmeas : ∀ t ∈ Icc (splittingStart (z i).time (δ i) 1) (splittingEnd (z i).time (δ i) 1),
      conjugateKernelMeasure (X i).data.S.base.metric (h.basePole i).kernel (z i).time (p i) t =
        conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (z i).time (p i) t := by
    intro t ht
    have hlt : t < (z i).time := by
      have h2 := ht.2
      simp only [splittingEnd, one_pow, mul_one] at h2
      linarith [h.pos i]
    exact (X i).atRegularPole_conjugateKernelMeasure_eq _ (z i).time (h.base_lt i)
      (h.base_slab i) (h.kernelStart i) hTX ht.1 hlt (p i)
  refine ⟨hs.epsilon_pos, hs.epsilon_lt_one, hs.radius_pos, subset_rfl, ?_, ?_,
    hs.scalar_lower⟩
  · change staticRicciEnergy (X i).data.S.base.metric (h.basePole i).kernel (z i).time (δ i) 1
      (p i) ≤ ENNReal.ofReal (δ i)
    have heq : staticRicciEnergy (X i).data.S.base.metric (h.basePole i).kernel (z i).time
        (δ i) 1 (p i) =
        staticRicciEnergy (X i).data.S.base.metric (X i).kernel (z i).time (δ i) 1 (p i) := by
      unfold staticRicciEnergy
      congr 1
      refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      simp only [hmeas t ht]
    rw [heq]
    exact hs.ricci_energy
  · intro t ht
    change 1 ^ 2 * (∫ x, metricScalarAt ((X i).data.S.base.metric t) x
      ∂conjugateKernelMeasure (X i).data.S.base.metric (h.basePole i).kernel (z i).time (p i) t)
      ≤ δ i
    rw [hmeas t ht]
    exact hs.scalar_upper t ht

end RicciFlow.Bamler.Structure
