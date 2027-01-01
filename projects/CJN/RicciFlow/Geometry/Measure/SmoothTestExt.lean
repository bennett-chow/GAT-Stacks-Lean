/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Regular measures on a smooth manifold are determined by compact smooth tests.
The proof constructs the separating cutoffs from compact sets. -/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

private theorem compact_measure_le_of_smooth_test_le
    {μ ν : Measure M} [IsFiniteMeasureOnCompacts μ] [ν.OuterRegular]
    (hμν : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν)
    {K : Set M} (hK : IsCompact K) : μ K ≤ ν K := by
  rw [K.measure_eq_iInf_isOpen ν]
  refine le_iInf fun U => le_iInf fun hKU => le_iInf fun hU => ?_
  obtain ⟨χ, hχ, hc, hone, hsupport, hbounds⟩ :=
    DifferentialGeometry.Analysis.exists_mfd_bump (I := I) hK hU hKU
  have hb (x : M) : χ x ∈ Icc (0 : ℝ) 1 := hbounds ⟨x, rfl⟩
  calc
    μ K ≤ ENNReal.ofReal (∫ x, χ x ∂μ) :=
      (hχ.continuous.integrable_of_hasCompactSupport hc).measure_le_integral
        (Eventually.of_forall fun x => (hb x).1)
        (fun x hx => by rw [hone.self_of_nhdsSet hx]; rfl)
    _ ≤ ENNReal.ofReal (∫ x, χ x ∂ν) := ENNReal.ofReal_le_ofReal (hμν χ hχ hc)
    _ ≤ ν U := integral_le_measure (fun x _ => (hb x).2) (fun x hx => by
      have hnot : x ∉ tsupport χ := fun hh => hx (hsupport hh)
      rw [image_eq_zero_of_notMem_tsupport hnot])

/-- Compactly supported smooth real tests determine regular measures on
a smooth manifold. The separating cutoffs are constructed from compact sets. -/
theorem measure_eq_of_integral_smooth_compact_eq
    {μ ν : Measure M} [μ.Regular] [ν.Regular]
    (hμν : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      (∫ x, f x ∂μ) = ∫ x, f x ∂ν) : μ = ν := by
  apply Measure.OuterRegular.ext_isOpen
  apply Measure.InnerRegularWRT.eq_of_innerRegularWRT_of_forall_eq
    Measure.Regular.innerRegular Measure.Regular.innerRegular
  intro K hK
  exact le_antisymm
    (compact_measure_le_of_smooth_test_le (I := I) (fun f hf hc => (hμν f hf hc).le) hK)
    (compact_measure_le_of_smooth_test_le (I := I) (fun f hf hc => (hμν f hf hc).ge) hK)
end RicciFlow.Geometry
