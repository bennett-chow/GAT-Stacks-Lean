/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Measure.SmoothTestExt

/-! Compact smooth tests supported in an open set determine the restrictions
of regular measures to that set. The proof uses actual compact cutoffs. -/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

private theorem compact_measure_le_of_smooth_test_le_on
    {μ ν : Measure M} [IsFiniteMeasureOnCompacts μ] [ν.OuterRegular]
    {U : Set M} (hU : IsOpen U)
    (hμν : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ U → (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν)
    {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U) : μ K ≤ ν K := by
  rw [K.measure_eq_iInf_isOpen ν]
  refine le_iInf fun V => le_iInf fun hKV => le_iInf fun hV => ?_
  obtain ⟨χ, hχ, hc, hone, hsupport, hbounds⟩ :=
    DifferentialGeometry.Analysis.exists_mfd_bump (I := I) hK (hV.inter hU)
      (subset_inter hKV hKU)
  have hb (x : M) : χ x ∈ Icc (0 : ℝ) 1 := hbounds ⟨x, rfl⟩
  calc
    μ K ≤ ENNReal.ofReal (∫ x, χ x ∂μ) :=
      (hχ.continuous.integrable_of_hasCompactSupport hc).measure_le_integral
        (Eventually.of_forall fun x => (hb x).1)
        (fun x hx => by rw [hone.self_of_nhdsSet hx]; rfl)
    _ ≤ ENNReal.ofReal (∫ x, χ x ∂ν) :=
      ENNReal.ofReal_le_ofReal (hμν χ hχ hc (hsupport.trans inter_subset_right))
    _ ≤ ν V := integral_le_measure (fun x _ => (hb x).2) (fun x hx => by
      have hnot : x ∉ tsupport χ := fun hh => hx (hsupport hh).1
      rw [image_eq_zero_of_notMem_tsupport hnot])

/-- Compact smooth tests supported in an open set determine the restrictions
of regular measures to that open set. -/
theorem restrict_eq_of_integral_smooth_compact_eq_on
    {μ ν : Measure M} [μ.Regular] [ν.Regular] {U : Set M} (hU : IsOpen U)
    (hμν : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ U → (∫ x, f x ∂μ) = ∫ x, f x ∂ν) :
    μ.restrict U = ν.restrict U := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : (μ.restrict U).Regular := inferInstance
  let : (ν.restrict U).Regular := inferInstance
  apply Measure.OuterRegular.ext_isOpen
  intro V hV
  rw [Measure.restrict_apply hV.measurableSet, Measure.restrict_apply hV.measurableSet,
    (hV.inter hU).measure_eq_iSup_isCompact μ, (hV.inter hU).measure_eq_iSup_isCompact ν]
  apply iSup_congr
  intro K
  apply iSup_congr
  intro hKV
  apply iSup_congr
  intro hK
  exact le_antisymm
    (compact_measure_le_of_smooth_test_le_on (I := I) hU
      (fun f hf hc hs => (hμν f hf hc hs).le) hK (hKV.trans inter_subset_right))
    (compact_measure_le_of_smooth_test_le_on (I := I) hU
      (fun f hf hc hs => (hμν f hf hc hs).ge) hK (hKV.trans inter_subset_right))
end RicciFlow.Geometry
