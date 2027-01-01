/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingBall

/-! # Compact chart domination for the marked tests -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

/-- A single compact chart bound controls all restricted source measures and weights.
Null sets are pulled back on the entire active region. -/
def nativeDiscMarkingDominationContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) (c : OpenPartialHomeomorph Y F)
    (K : Set F), c ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ Y → IsCompact K → K ⊆ c.target →
    letI : MeasurableSpace F := borel F
    letI : MeasurableSpace Y := borel Y
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {W : Type*} [MeasurableSpace W] (j : W → Y), Measurable j →
      ∀ ν : Measure W, ν ≤ (riemannianVolumeMeasure 𝓘(ℝ, F) Y h).comap j →
      ∀ (w : Y → ℝ) (χ : Y → F), Measurable w → Measurable χ →
      (∀ x, w x ∈ Icc (0 : ℝ) 1) →
      (∀ x, w x ≠ 0 → x ∈ c.source ∧ χ x = c x ∧ χ x ∈ K) →
      (ν.withDensity (fun x => ENNReal.ofReal (w (j x)))).map (χ ∘ j) ≤
        ENNReal.ofReal C • (modelHaar (E := F)).restrict K ∧
      ∀ B : Set F, MeasurableSet B → modelHaar B = 0 →
        ∀ᵐ x ∂ν, w (j x) ≠ 0 → χ (j x) ∉ B

/-- Bound the volume by the Jacobian of the inverse chart before inserting
the bounded weight. This also gives the unweighted exceptional set estimate. -/
theorem native_disc_marking_domination : nativeDiscMarkingDominationContract := by
  intro F _ _ _ Y _ _ _ _ _ h c K hc hK hsub
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  have hr := ComplexManifold.maximalAtlas_real hc
  let Φ : PartialDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) F Y 1 :=
    { toPartialEquiv := c.symm.toPartialEquiv
      open_source := c.open_target
      open_target := c.open_source
      contMDiffOn_toFun := (contMDiffOn_symm_of_mem_maximalAtlas hr).of_le (by simp)
      contMDiffOn_invFun := (contMDiffOn_of_mem_maximalAtlas hr).of_le (by simp) }
  have hsrc : K ⊆ Φ.source := hsub
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ((paramDensity_contOn h Φ).mono hsrc)
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro W _ j hj ν hν w χ hw hχ hw' hloc
  let S := {x | w (j x) ≠ 0}
  have hs : MeasurableSet S := (measurableSet_eq_fun (hw.comp hj) measurable_const).compl
  have hm := hχ.comp hj
  have hb (B : Set F) (hB : MeasurableSet B) :
      ν ((χ ∘ j) ⁻¹' B ∩ S) ≤ ENNReal.ofReal (max C 0) * modelHaar (B ∩ K) := by
    have hi : j '' ((χ ∘ j) ⁻¹' B ∩ S) ⊆ Φ '' (B ∩ K) := by
      rintro _ ⟨x, ⟨hxb, hxs⟩, rfl⟩
      obtain ⟨h₁, h₂, h₃⟩ := hloc (j x) hxs
      refine ⟨χ (j x), ⟨hxb, h₃⟩, ?_⟩
      change c.symm (χ (j x)) = j x
      rw [h₂, c.left_inv h₁]
    have hbk := hB.inter hK.measurableSet
    refine (hν _).trans ((Measure.comap_apply_le j _
      ((hm hB).inter hs).nullMeasurableSet).trans ((measure_mono hi).trans ?_))
    rw [riemannianVolumeMeasure_image_param_eq h Φ hbk (inter_subset_right.trans hsrc),
      ← setLIntegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hbk] with z hz
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans
      ((hC z hz.2).trans (le_max_left _ _)))
  constructor
  · have hle : ν.withDensity (fun x => ENNReal.ofReal (w (j x))) ≤ ν.restrict S := by
      rw [← withDensity_indicator_one hs]
      refine withDensity_mono (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx, Pi.one_apply]
        exact ENNReal.ofReal_le_one.mpr (hw' _).2
      · have hz : w (j x) = 0 := not_ne_iff.mp hx
        simp [hz]
    refine Measure.le_iff.mpr fun B hB => ?_
    rw [Measure.map_apply hm hB, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hB]
    refine (hle _).trans ?_
    rw [Measure.restrict_apply (hm hB)]
    exact hb B hB
  · intro B hB hzero
    have hnull := hb B hB
    rw [measure_mono_null inter_subset_left hzero, mul_zero, nonpos_iff_eq_zero] at hnull
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hx hx' hxb
    exact hx ⟨hxb, hx'⟩

end DifferentialGeometry.PDE.RicciFlow
end
