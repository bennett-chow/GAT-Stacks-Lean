/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.VolumeDensityFamily
import RicciFlow.Analysis.IntegralKernel.TimeSlabCarrier
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityIntegrability

/-!
# The actual Riemannian spacetime density on the original slab

A fixed reference volume and the canonical intrinsic density give the genuine
changing slice volumes. The density is extended by zero outside the original
integration slab solely for measurability; it is not differentiated there.
Compactness supplies an actual finite nonnegative slice-mass bound.
-/

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold Topology ContDiff ENNReal NNReal
open DifferentialGeometry
namespace DifferentialGeometry.Integral.Measure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance [CompactSpace M] (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

/-- Joint smoothness of the actual density relative to one fixed reference metric. -/
theorem contMDiffOn_riemannianVolumeDensity_fixed
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => riemannianVolumeDensity q (g p.1) p.2) (J ×ˢ univ) := by
  have hq : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, q.inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) :=
    q.contMDiff.comp contMDiff_snd
  intro p hp
  exact (contMDiffAt_riemannianVolumeDensity_family
    (IP := 𝓘(ℝ, ℝ).prod I) (fun _ : ℝ × M => q) (fun p : ℝ × M => g p.1)
    (fun p : ℝ × M => p.2) p (hq.contMDiffAt (x := p))
    (hg.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds hp))).contMDiffWithinAt

/-- The canonical nonnegative density, retained exactly on the original slab. -/
def riemannianSpacetimeDensity (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ) : ℝ × M → ℝ≥0 :=
  (Icc a b ×ˢ univ).indicator (fun p =>
    (⟨riemannianVolumeDensity q (g p.1) p.2,
      (riemannianVolumeDensity_pos q (g p.1) p.2).le⟩ : ℝ≥0))

/-- On the original time interval the density is exactly the actual volume ratio. -/
theorem riemannianSpacetimeDensity_eq (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {a b r : ℝ} (hr : r ∈ Icc a b) (x : M) :
    (riemannianSpacetimeDensity q g a b (r, x) : ℝ) = riemannianVolumeDensity q (g r) x := by
  have he : riemannianSpacetimeDensity q g a b (r, x) =
      (⟨riemannianVolumeDensity q (g r) x,
        (riemannianVolumeDensity_pos q (g r) x).le⟩ : ℝ≥0) :=
    indicator_of_mem (show (r, x) ∈ Icc a b ×ˢ univ from ⟨hr, mem_univ x⟩) _
  exact congrArg (fun v : ℝ≥0 => (v : ℝ)) he

/-- The density is globally measurable without any coefficient assumption
outside the original open coefficient interval. -/
theorem measurable_riemannianSpacetimeDensity
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {a b : ℝ} (hKJ : Icc a b ⊆ J) : Measurable (riemannianSpacetimeDensity q g a b) := by
  classical
  have hc := (contMDiffOn_riemannianVolumeDensity_fixed q g hJ hg).continuousOn.mono
    (Set.prod_mono hKJ Subset.rfl)
  have hn : ContinuousOn (fun p : ℝ × M =>
      (⟨riemannianVolumeDensity q (g p.1) p.2,
        (riemannianVolumeDensity_pos q (g p.1) p.2).le⟩ : ℝ≥0)) (Icc a b ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict] at hc ⊢
    exact hc.subtype_mk _
  have hm := hn.measurable_piecewise (continuousOn_const (c := (0 : ℝ≥0)))
    (measurableSet_Icc.prod MeasurableSet.univ)
  have he : riemannianSpacetimeDensity q g a b =
      (Icc a b ×ˢ univ).piecewise (fun p : ℝ × M =>
        (⟨riemannianVolumeDensity q (g p.1) p.2,
          (riemannianVolumeDensity_pos q (g p.1) p.2).le⟩ : ℝ≥0)) (fun _ => 0) := by
    funext p
    by_cases hp : p ∈ Icc a b ×ˢ (univ : Set M)
    · rw [piecewise_eq_of_mem _ _ _ hp]
      exact indicator_of_mem hp _
    · rw [piecewise_eq_of_notMem _ _ _ hp]
      exact indicator_of_notMem hp _
  rw [he]
  exact hm

/-- Every actual changing slice has a uniform finite nonnegative mass bound.
The premise is genuine compact coefficient regularity, not a totalized real integral bound. -/
theorem exists_riemannianSpacetimeDensity_mass_bound [CompactSpace M]
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {a b : ℝ} (hKJ : Icc a b ⊆ J) :
    ∃ V ≥ 0, ∀ r ∈ Icc a b,
      (∫⁻ x, (riemannianSpacetimeDensity q g a b (r, x) : ℝ≥0∞)
        ∂riemannianVolumeMeasure (I := I) (M := M) q) ≤ ENNReal.ofReal V := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) q
  have hc := (contMDiffOn_riemannianVolumeDensity_fixed q g hJ hg).continuousOn.mono
    (Set.prod_mono hKJ Subset.rfl)
  have hK : IsCompact (Icc a b ×ˢ (univ : Set M)) := isCompact_Icc.prod isCompact_univ
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn hc
  let C := max R 0
  have hC : 0 ≤ C := le_max_right _ _
  refine ⟨C * (μ univ).toReal, mul_nonneg hC ENNReal.toReal_nonneg, ?_⟩
  intro r hr
  calc
    _ ≤ ∫⁻ _x : M, ENNReal.ofReal C ∂μ := by
      apply lintegral_mono
      intro x
      change (riemannianSpacetimeDensity q g a b (r, x) : ℝ≥0∞) ≤ ENNReal.ofReal C
      rw [← ENNReal.ofReal_coe_nnreal, riemannianSpacetimeDensity_eq q g hr x]
      apply ENNReal.ofReal_le_ofReal
      exact (le_abs_self _).trans ((hR (r, x) ⟨hr, mem_univ x⟩).trans (le_max_left _ _))
    _ = _ := by
      rw [lintegral_const, ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal (measure_ne_top μ univ)]

/-- The density gives exactly the canonical slice volume, including original endpoints. -/
theorem riemannianVolumeMeasure_eq_spacetimeDensity
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b r : ℝ} (hr : r ∈ Icc a b) :
    riemannianVolumeMeasure (I := I) (M := M) (g r) =
      (riemannianVolumeMeasure (I := I) (M := M) q).withDensity
        (fun x => (riemannianSpacetimeDensity q g a b (r, x) : ℝ≥0∞)) := by
  rw [riemannianVolumeMeasure_eq_withDensity q (g r)]
  congr 1
  funext x
  rw [← ENNReal.ofReal_coe_nnreal, riemannianSpacetimeDensity_eq q g hr x]

end DifferentialGeometry.Integral.Measure
