/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.RiemannianSpacetimeIntegral
import RicciFlow.Geometry.Metric.Family.GaussianMass

/-!
# Gaussian seed rows are integrable in actual spacetime

The time-space splitting retains each original slice volume. The outer time
integrability is a conclusion, including for signed, unbounded integrands.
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
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

/-- A uniform actual slice L1 bound proves genuine spacetime integrability.
The integrand may be signed and unbounded near a time face. -/
theorem integrable_riemannianSpacetime_of_slice_mass
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {a b : ℝ} (hKJ : Icc a b ⊆ J)
    (f : ℝ × M → ℝ) (hf : Measurable f) {C : ℝ}
    (hbound : ∀ r ∈ Icc a b,
      (∫⁻ x, ENNReal.ofReal ‖f (r, x)‖
        ∂riemannianVolumeMeasure (I := I) (M := M) (g r)) ≤ ENNReal.ofReal C) :
    Integrable f (riemannianSpacetimeMeasure q g a b) := by
  refine ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_norm f).mpr ?_⟩
  rw [lintegral_riemannianSpacetimeMeasure q g hJ hg hKJ
    (fun p => ENNReal.ofReal ‖f p‖) hf.norm.ennreal_ofReal]
  calc
    _ ≤ ∫⁻ _r in Icc a b, ENNReal.ofReal C := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      exact hbound r hr
    _ < ⊤ := by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

variable [I.Boundaryless] [PreconnectedSpace M] [NeZero (Module.finrank ℝ E)]
open RicciFlow.Geometry.Metric.Family

/-- A causal measurable row with a fixed-reference Gaussian bound is genuinely
integrable against the original changing-volume spacetime measure. Compact
geometry produces the required slice mass constant. -/
theorem integrable_riemannianSpacetime_of_gaussian_bound
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {a b : ℝ} (hKJ : Icc a b ⊆ J)
    {c B t : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (htb : t ≤ b)
    (x : M) (f : ℝ × M → ℝ) (hf : Measurable f)
    (hcausal : ∀ r ∈ Icc a b, t ≤ r → ∀ y, f (r, y) = 0)
    (hbound : ∀ r ∈ Icc a b, r < t → ∀ y,
      ‖f (r, y)‖ ≤ B * riemannianGaussian q c (t - r) x y) :
    Integrable f (riemannianSpacetimeMeasure q g a b) := by
  have hloc : LocallySmoothOn g (Icc a b) := by
    intro p hp
    exact ⟨J ×ˢ univ, (hJ.prod isOpen_univ).mem_nhds ⟨hKJ hp.1, mem_univ _⟩,
      fun z => (g z.1).inner z.2, hg, fun _ _ _ => rfl⟩
  obtain ⟨A, _hA, hmass⟩ := hloc.exists_uniform_gaussian_mass_bound isCompact_Icc q hc
    (show 0 < max (b - a) 1 by exact zero_lt_one.trans_le (le_max_right _ _))
  apply integrable_riemannianSpacetime_of_slice_mass q g hJ hg hKJ f hf
    (C := B * A)
  intro r hr
  by_cases hrt : r < t
  · have hh : t - r ≤ max (b - a) 1 :=
      (sub_le_sub htb hr.1).trans (le_max_left _ _)
    have hm := (hmass r hr (t - r) (sub_pos.mpr hrt) hh x).1
    calc
      _ ≤ ∫⁻ y, ENNReal.ofReal (B * riemannianGaussian q c (t - r) x y)
          ∂riemannianVolumeMeasure (I := I) (M := M) (g r) :=
        lintegral_mono (fun y => ENNReal.ofReal_le_ofReal (hbound r hr hrt y))
      _ = ENNReal.ofReal B * ∫⁻ y, ENNReal.ofReal (riemannianGaussian q c (t - r) x y)
          ∂riemannianVolumeMeasure (I := I) (M := M) (g r) := by
        simp_rw [ENNReal.ofReal_mul hB]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal B * ENNReal.ofReal A := mul_le_mul le_rfl hm bot_le bot_le
      _ = ENNReal.ofReal (B * A) := (ENNReal.ofReal_mul hB).symm
  · have hz : (fun y => ENNReal.ofReal ‖f (r, y)‖) = fun _ => 0 := by
      funext y
      rw [hcausal r hr (le_of_not_gt hrt) y, norm_zero, ENNReal.ofReal_zero]
    rw [hz, lintegral_zero]
    exact bot_le

end DifferentialGeometry.Integral.Measure
