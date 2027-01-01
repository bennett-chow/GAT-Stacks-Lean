/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.SmoothMeasureExt
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Local smooth tests identify the actual nonnegative weighted measures. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Equality on smooth tests supported in a set identifies both actual measures
after multiplication by any nonnegative smooth weight supported there. -/
theorem withDensity_eq_of_integral_eq_smooth_supported
    {μ ν : Measure M} [μ.Regular] [ν.Regular] {U : Set M}
    (h : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      tsupport (φ : M → ℝ) ⊆ U → (∫ x, φ x ∂μ) = ∫ x, φ x ∂ν)
    (η : C^∞⟮I, M; ℝ⟯) (hη0 : ∀ x, 0 ≤ η x)
    (hηU : tsupport (η : M → ℝ) ⊆ U) :
    μ.withDensity (fun x => ENNReal.ofReal (η x)) =
      ν.withDensity (fun x => ENNReal.ofReal (η x)) := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : IsLocallyFiniteMeasure (μ.withDensity (fun x => ENNReal.ofReal (η x))) :=
    IsLocallyFiniteMeasure.withDensity_ofReal η.contMDiff.continuous
  let : IsLocallyFiniteMeasure (ν.withDensity (fun x => ENNReal.ofReal (η x))) :=
    IsLocallyFiniteMeasure.withDensity_ofReal η.contMDiff.continuous
  apply measure_eq_of_integral_eq_smooth_compact (I := I)
  intro φ hφ
  have hh := h (η * φ) hφ.mul_left (tsupport_mul_subset_left.trans hηU)
  have hm : Measurable (fun x => ENNReal.ofReal (η x)) :=
    ENNReal.measurable_ofReal.comp η.contMDiff.continuous.measurable
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  change (∫ x, η x * φ x ∂μ) = ∫ x, η x * φ x ∂ν at hh
  simpa only [ENNReal.toReal_ofReal (hη0 _), smul_eq_mul] using hh

/-- Smooth compact tests supported in an open set determine the restrictions
of actual regular measures to that open set. -/
theorem restrict_eq_of_integral_eq_smooth_supported
    {μ ν : Measure M} [μ.Regular] [ν.Regular] {U : Set M} (hU : IsOpen U)
    (h : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      tsupport (φ : M → ℝ) ⊆ U → (∫ x, φ x ∂μ) = ∫ x, φ x ∂ν) :
    μ.restrict U = ν.restrict U := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  have hc (K : Set M) (hK : IsCompact K) (hKU : K ⊆ U) : μ K = ν K := by
    obtain ⟨η, hη, hηc, hηone, hηU, hη01⟩ :=
      Analysis.exists_mfd_bump (I := I) hK hU hKU
    let ηs : C^∞⟮I, M; ℝ⟯ := ⟨η, hη⟩
    have hw := withDensity_eq_of_integral_eq_smooth_supported h ηs
      (fun x => (hη01 (mem_range_self x)).1) hηU
    have hmass (σ : Measure M) :
        σ.withDensity (fun x => ENNReal.ofReal (η x)) K = σ K := by
      rw [withDensity_apply _ hK.measurableSet]
      have heq : (fun x => ENNReal.ofReal (η x)) =ᵐ[σ.restrict K] fun _ => 1 := by
        apply ae_restrict_of_forall_mem hK.measurableSet
        intro x hx
        change ENNReal.ofReal (η x) = 1
        simp only [hηone.self_of_nhdsSet hx, Pi.one_apply, ENNReal.ofReal_one]
      rw [lintegral_congr_ae heq]
      simp only [lintegral_const, Measure.restrict_apply_univ, one_mul]
    calc
      μ K = μ.withDensity (fun x => ENNReal.ofReal (η x)) K := (hmass μ).symm
      _ = ν.withDensity (fun x => ENNReal.ofReal (η x)) K := congrArg (fun σ => σ K) hw
      _ = ν K := hmass ν
  have hopen (V : Set M) (hV : IsOpen V) (hVU : V ⊆ U) : μ V = ν V := by
    rw [Measure.Regular.innerRegular.measure_eq_iSup hV,
      Measure.Regular.innerRegular.measure_eq_iSup hV]
    apply iSup_congr
    intro K
    apply iSup_congr
    intro hKV
    apply iSup_congr
    intro hK
    exact hc K hK (hKV.trans hVU)
  apply Measure.OuterRegular.ext_isOpen
  intro V hV
  rw [Measure.restrict_apply hV.measurableSet, Measure.restrict_apply hV.measurableSet]
  exact hopen (V ∩ U) (hV.inter hU) inter_subset_right

end DifferentialGeometry
