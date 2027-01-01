/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FlowIsometry
/-! # Algebra of almost-always flow isometries -/
open MeasureTheory ProbabilityTheory Set
universe u
noncomputable section
namespace Bamler.MetricFlow.AEFlowIsometry
variable {I J K : Set ℝ} {F : MetricFlow.{u} I} {G : MetricFlow.{u} J}
  {H : MetricFlow.{u} K}
/-- The identity almost-always flow isometry, defined at every original time. -/
def refl (F : MetricFlow.{u} I) : AEFlowIsometry F F where
  times := I
  subset_left := Subset.rfl
  subset_right := Subset.rfl
  null_left := by simp
  null_right := by simp
  iso := FlowIsometry.refl _
/-- Inverse with the same common time domain. -/
def symm (φ : AEFlowIsometry F G) : AEFlowIsometry G F where
  times := φ.times
  subset_left := φ.subset_right
  subset_right := φ.subset_left
  null_left := φ.null_right
  null_right := φ.null_left
  iso := φ.iso.symm
/-- Compose almost-always flow isometries on the intersection of their domains.
Both complements remain null; every slice and kernel map is the actual composite. -/
def trans (φ : AEFlowIsometry F G) (ψ : AEFlowIsometry G H) : AEFlowIsometry F H where
  times := φ.times ∩ ψ.times
  subset_left := inter_subset_left.trans φ.subset_left
  subset_right := inter_subset_right.trans ψ.subset_right
  null_left := by
    classical
    apply measure_mono_null (t := (I \ φ.times) ∪ (J \ ψ.times))
    · intro t ht
      by_cases hφ : t ∈ φ.times
      · exact Or.inr ⟨φ.subset_right hφ, fun hψ => ht.2 ⟨hφ, hψ⟩⟩
      · exact Or.inl ⟨ht.1, hφ⟩
    · exact measure_union_null φ.null_left ψ.null_left
  null_right := by
    classical
    apply measure_mono_null (t := (K \ ψ.times) ∪ (J \ φ.times))
    · intro t ht
      by_cases hψ : t ∈ ψ.times
      · exact Or.inr ⟨ψ.subset_left hψ, fun hφ => ht.2 ⟨hφ, hψ⟩⟩
      · exact Or.inl ⟨ht.1, hψ⟩
    · exact measure_union_null ψ.null_right φ.null_right
  iso := (φ.iso.restrict inter_subset_left).trans (ψ.iso.restrict inter_subset_right)
end Bamler.MetricFlow.AEFlowIsometry
