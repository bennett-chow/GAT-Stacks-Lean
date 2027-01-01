/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Sobolev.Chart.Defs

/-! # A pointwise interior principle for nested chart cylinders -/
noncomputable section
open Manifold Set DifferentialGeometry DifferentialGeometry.Analysis.Sobolev
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- Any pointwise property valid on all the innermost cylinders holds throughout the interior. -/
def nestedChartCylinderPrinciple (T : ℝ) : Prop :=
  ∀ P : ℝ → M → Prop,
    (∀ (α : M) (Ω : Set Eucl), IsOpen Ω → IsCompact (closure Ω) →
      closure Ω ⊆ Chart.chartTargetEuclid (I := I) α →
      ∀ (a b : ℝ), 0 < a → a < b → b < T →
      ∀ (Ω₀ : Set Eucl), IsOpen Ω₀ → closure Ω₀ ⊆ Ω →
      ∀ (s t : ℝ), a < s → s < t → t < b →
      ∀ (Ω₁ Ω₂ : Set Eucl), IsOpen Ω₁ → closure Ω₁ ⊆ Ω₀ →
        IsOpen Ω₂ → closure Ω₂ ⊆ Ω₁ →
      ∀ (u w : ℝ), s < u → u < w → w < t →
      ∀ (Ω₃ : Set Eucl), IsOpen Ω₃ → closure Ω₃ ⊆ Ω₂ →
      ∀ p ∈ Ioo u w ×ˢ Ω₃,
        P p.1 ((extChartAt I α).symm ((toEuclidean (E := E)).symm p.2))) →
    ∀ r ∈ Ioo (0 : ℝ) T, ∀ x : M, P r x

/-- Center a chain of nested chart cylinders at any specified interior time and point. -/
theorem forall_of_nested_chart_cylinders (T : ℝ) :
    nestedChartCylinderPrinciple (I := I) (M := M) T := by
  intro P hlocal r hr x
  obtain ⟨a, ha, har⟩ := exists_between hr.1
  obtain ⟨b, hrb, hb⟩ := exists_between hr.2
  obtain ⟨s, has, hsr⟩ := exists_between har
  obtain ⟨t, hrt, htb⟩ := exists_between hrb
  obtain ⟨u, hsu, hur⟩ := exists_between hsr
  obtain ⟨w, hrw, hwt⟩ := exists_between hrt
  let y₀ := toEuclidean (extChartAt I x x)
  have hy₀ : y₀ ∈ Chart.chartTargetEuclid (I := I) x :=
    ⟨extChartAt I x x, (extChartAt I x).map_source (mem_extChartAt_source x), rfl⟩
  obtain ⟨Ω, hΩ, hxΩ, hΩs, hΩc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton : IsCompact {y₀}) (Chart.chartTargetEuclid_isOpen (I := I) x)
    (singleton_subset_iff.mpr hy₀)
  obtain ⟨Ω₀, hΩ₀, hx₀, hΩ₀Ω, _hΩ₀c⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton : IsCompact {y₀}) hΩ hxΩ
  obtain ⟨Ω₁, hΩ₁, hx₁, hΩ₁Ω₀, _hΩ₁c⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton : IsCompact {y₀}) hΩ₀ hx₀
  obtain ⟨Ω₂, hΩ₂, hx₂, hΩ₂Ω₁, _hΩ₂c⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton : IsCompact {y₀}) hΩ₁ hx₁
  obtain ⟨Ω₃, hΩ₃, hx₃, hΩ₃Ω₂, _hΩ₃c⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton : IsCompact {y₀}) hΩ₂ hx₂
  have hh := hlocal x Ω hΩ hΩc hΩs a b ha (har.trans hrb) hb Ω₀ hΩ₀ hΩ₀Ω
    s t has (hsr.trans hrt) htb Ω₁ Ω₂ hΩ₁ hΩ₁Ω₀ hΩ₂ hΩ₂Ω₁
    u w hsu (hur.trans hrw) hwt Ω₃ hΩ₃ hΩ₃Ω₂ (r, y₀)
    ⟨⟨hur, hrw⟩, hx₃ (mem_singleton y₀)⟩
  change P r ((extChartAt I x).symm ((toEuclidean (E := E)).symm
    (toEuclidean (extChartAt I x x)))) at hh
  rwa [ContinuousLinearEquiv.symm_apply_apply,
    (extChartAt I x).left_inv (mem_extChartAt_source x)] at hh

end DifferentialGeometry.Geometry
end
