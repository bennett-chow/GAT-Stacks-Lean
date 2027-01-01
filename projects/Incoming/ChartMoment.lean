/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted work on the two moment estimates in the regular measure normalization.
-/
import AdaptedPower
import DifferentialGeometry.Analysis.Integration.Measure.Chart.Integrability

noncomputable section
open Filter Set MeasureTheory Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof
open scoped Manifold ContDiff Topology ENNReal

namespace MMPCheck
open Projective DifferentialGeometry.PDE.RicciFlow
attribute [local instance] ComplexManifold.realIsManifold

variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- Local integrability in model coordinates implies local integrability
for any smooth Riemannian volume in the same chart. -/
theorem chart_moment [CompactSpace N] (h : SmoothRiemannianMetric II N) (x : N) {f : N → ℝ}
    (hi : IntegrableAtFilter (fun z => f ((chartAt E x).symm z))
      (𝓝 (chartAt E x x)) modelHaar) :
    IntegrableAtFilter f (𝓝 x) (riemannianVolumeMeasure II N h) := by
  let e := chartAt E x
  have hx : x ∈ e.source := mem_chart_source E x
  obtain ⟨s, hs, hf⟩ := hi
  obtain ⟨K, ⟨hk, ck⟩, hsub⟩ := (compact_basis_nhds x).mem_iff.mp
    (inter_mem (e.open_source.mem_nhds hx) ((e.continuousAt hx).preimage_mem_nhds hs))
  have hk' : K ⊆ e.source := fun _ hz => (hsub hz).1
  have ts : tsupport (K.indicator f) ⊆ K := by
    apply closure_minimal _ ck.isClosed
    exact Set.support_indicator_subset
  let L := e '' K
  have cl : IsCompact L := ck.image_of_continuousOn (e.continuousOn.mono hk')
  have ht : L ⊆ e.target := image_subset_iff.mpr fun _ hz => e.map_source (hk' hz)
  have hl : L ⊆ s := image_subset_iff.mpr fun _ hz => (hsub hz).2
  have hext : (extChartAt II x).target = e.target := by
    rw [extChartAt_target]
    exact Set.ext fun z => ⟨fun hz => hz.1, fun hz => ⟨hz, z, rfl⟩⟩
  have hd : ContinuousOn (chartDensityOnE h x) L :=
    (chartDensityOnE_contDiffOn h x).continuousOn.mono (hext.symm ▸ ht)
  have iv := IntegrableOn.continuousOn_mul hd (hf.mono_set hl) cl
  refine ⟨K, hk, (integrable_indicator_iff ck.measurableSet).mp ?_⟩
  have hc : HasCompactSupport (K.indicator f) := ck.of_isClosed_subset
    (isClosed_tsupport _) ts
  apply (integrable_riemannianVolumeMeasure_iff_chartDensity_of_tsupport_subset
    h x hc (by rw [extChartAt_source]; exact ts.trans hk')).mpr
  rw [hext]
  refine (iv.integrable_indicator cl.measurableSet).integrableOn.congr ?_
  change _ =ᵐ[(modelHaar (E := E)).restrict e.target]
    (fun z => chartDensityOnE h x z * K.indicator f (e.symm z))
  filter_upwards [ae_restrict_mem e.open_target.measurableSet] with z hz
  have iff : z ∈ L ↔ e.symm z ∈ K := by
    constructor
    · rintro ⟨w, hw, rfl⟩
      rwa [e.left_inv (hk' hw)]
    · exact fun hw => ⟨_, hw, e.right_inv hz⟩
  by_cases hL : z ∈ L
  · rw [indicator_of_mem hL, indicator_of_mem (iff.mp hL)]
  · rw [indicator_of_notMem hL, indicator_of_notMem (mt iff.mpr hL), mul_zero]

end MMPCheck
end
