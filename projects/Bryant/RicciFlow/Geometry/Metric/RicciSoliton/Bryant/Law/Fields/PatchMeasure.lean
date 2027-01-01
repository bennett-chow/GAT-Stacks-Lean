/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.ChartComponents
import DifferentialGeometry.Analysis.Elliptic.MetricExtension
import DifferentialGeometry.Analysis.Integration.Measure.ChartIntegral
import DifferentialGeometry.Analysis.Integration.Measure.Chart.MeasureComparison

/-! # Chart measures for the local connection equation

A compact subpatch suffices to transfer both null sets and the distributional
test integrals between the Riemannian and Euclidean measures.
-/

noncomputable section
open Set Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.MetricExtension

namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M] (g : SmoothRiemannianMetric I₄ M)
local notation "V₄" => EuclideanSpace ℝ (Fin (Module.finrank ℝ (Euc 4)))
local notation "μ" => riemannianVolumeMeasure I₄ M g
local notation "iso" => toEuclidean (E := Euc 4)
private local instance : MeasurableSpace (Euc 4) := borel _
private local instance : BorelSpace (Euc 4) := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Change of variables for an arbitrary measurable distributional pairing
supported compactly inside a chart. -/
theorem integral_componentChart (p : M) {b : M → ℝ} (hc : HasCompactSupport b)
    (hs : tsupport b ⊆ (chartAt (Euc 4) p).source)
    (hb : AEStronglyMeasurable b (chartLocalMeasure g p)) :
    ∫ x, b x ∂μ = ∫ z in componentChartTarget p,
      densityOnEuclid g p z * b (componentChartInverse p z) := by
  rw [integral_riemannianVolumeMeasure_eq_chartDensity_of_tsupport_subset g p hc hs hb]
  have he : MeasurePreserving iso (modelHaar (E := Euc 4)) volume :=
    ⟨(iso).continuous.measurable, map_toEuclidean_modelHaar_eq_volume⟩
  rw [componentChartTarget, he.setIntegral_image_emb (iso).toHomeomorph.measurableEmbedding]
  simp only [densityOnEuclid, componentChartInverse, ContinuousLinearEquiv.symm_apply_apply]

/-- A Euclidean almost-everywhere statement holds on its manifold subpatch.
The predicate and its exceptional set may be nonmeasurable. -/
theorem ae_componentChart_on_compact (p : M) {Ω : Set V₄} (hΩ : MeasurableSet Ω)
    {K : Set M} (hK : IsCompact K) (hs : K ⊆ (chartAt (Euc 4) p).source)
    (hKΩ : ∀ x ∈ K, iso ((extChartAt I₄ p) x) ∈ Ω)
    {P : V₄ → Prop} (hP : ∀ᵐ z ∂volume.restrict Ω, P z) :
    ∀ᵐ x ∂(μ).restrict K, P (iso ((extChartAt I₄ p) x)) := by
  rw [riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict g p hK hs,
    ae_restrict_iff' hK.measurableSet]
  have hbad : (volume : Measure V₄) {z | ¬ (z ∈ Ω → P z)} = 0 :=
    (ae_iff.mp ((ae_restrict_iff' hΩ).mp hP))
  obtain ⟨N, hN, hm, hnull⟩ := exists_measurable_superset_of_null hbad
  have hchart := DifferentialGeometry.Analysis.Sobolev.Chart.ae_chart_of_volume g p hm.compl
    (measure_eq_zero_iff_ae_notMem.mp hnull)
  filter_upwards [hchart] with x hx hxK
  by_contra hn
  exact hx (hs hxK) (hN (fun h => hn (h (hKΩ x hxK))))

omit [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M] in
/-- On the chart target, the inverse-chart point has precisely the prescribed coordinates. -/
theorem componentChart_coord_inverse (p : M) {z : V₄} (hz : z ∈ componentChartTarget p) :
    iso ((extChartAt I₄ p) (componentChartInverse p z)) = z := by
  obtain ⟨y, hy, rfl⟩ := hz
  simp only [componentChartInverse, ContinuousLinearEquiv.symm_apply_apply,
    (extChartAt I₄ p).right_inv hy]

/-- Integration on a subpatch containing the entire compact support. -/
theorem integral_componentChart_on (p : M) {Ω K : Set V₄} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (hs : Ω ⊆ componentChartTarget p) {b : M → ℝ} (hm : Measurable b)
    (h0 : ∀ x ∉ componentChartInverse p '' K, b x = 0) :
    ∫ x, b x ∂μ = ∫ z in Ω, densityOnEuclid g p z * b (componentChartInverse p z) := by
  have hKI : IsCompact (componentChartInverse p '' K) := hK.image_of_continuousOn
    ((contMDiffOn_chart_symm (I := I₄) p).continuousOn.mono (hKΩ.trans hs))
  have hbK : tsupport b ⊆ componentChartInverse p '' K := closure_minimal
    (fun x hx => Classical.byContradiction fun hn => hx (h0 x hn)) hKI.isClosed
  have hb := hKI.of_isClosed_subset (isClosed_tsupport _) hbK
  have hsrc : tsupport b ⊆ (chartAt (Euc 4) p).source := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := hbK hx
    simpa only [componentChartInverse, extChartAt_source_eq_chartAt_source] using
      (extChartAt I₄ p).map_target (toEuclidean_symm_mem_target (I := I₄) (hs (hKΩ hz)))
  rw [integral_componentChart g p hb hsrc hm.aestronglyMeasurable]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (chartTargetEuclid_isOpen (I := I₄) p).measurableSet hs
  intro z hz
  rw [h0, mul_zero]
  rintro ⟨y, hy, he⟩
  have hc := congrArg (fun x => iso ((extChartAt I₄ p) x)) he
  rw [componentChart_coord_inverse p (hs (hKΩ hy)), componentChart_coord_inverse p hz.1] at hc
  exact hz.2 (hc ▸ hKΩ hy)

end BryantBlueprint
