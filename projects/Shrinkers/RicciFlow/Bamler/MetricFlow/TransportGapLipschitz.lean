/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.TransportGap
/-! # Spatial Lipschitz estimates for the kernel transport gap -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- The transport gap is 2-Lipschitz in each spatial variable, in joint one-sided form. -/
theorem kernelTransportGap_le_add (F : MetricFlow.{u} I) (s t : I) (hst : s ≤ t)
    (x₁ x₂ y₁ y₂ : F.Slice t) :
    F.kernelTransportGap s t hst (x₁, x₂) ≤ F.kernelTransportGap s t hst (y₁, y₂) +
      2 * dist x₁ y₁ + 2 * dist x₂ y₂ := by
  let κ := F.kernelProbability s t hst
  have hw : wassersteinOnePrimal (κ y₁) (κ y₂) ≤
      edist x₁ y₁ + wassersteinOnePrimal (κ x₁) (κ x₂) + edist x₂ y₂ := by
    calc
      _ ≤ wassersteinOnePrimal (κ y₁) (κ x₁) +
          wassersteinOnePrimal (κ x₁) (κ y₂) := wassersteinOnePrimal_triangle _ _ _
      _ ≤ wassersteinOnePrimal (κ y₁) (κ x₁) +
          (wassersteinOnePrimal (κ x₁) (κ x₂) + wassersteinOnePrimal (κ x₂) (κ y₂)) :=
        add_le_add le_rfl (wassersteinOnePrimal_triangle _ _ _)
      _ ≤ edist x₁ y₁ + wassersteinOnePrimal (κ x₁) (κ x₂) + edist x₂ y₂ := by
        rw [add_assoc]
        exact add_le_add (by simpa only [edist_comm] using
          F.wassersteinOnePrimal_kernel_le_edist s t hst y₁ x₁)
          (add_le_add le_rfl (F.wassersteinOnePrimal_kernel_le_edist s t hst x₂ y₂))
  have hwfin : wassersteinOnePrimal (κ x₁) (κ x₂) ≠ ∞ :=
    ne_top_of_le_ne_top (edist_ne_top _ _) (F.wassersteinOnePrimal_kernel_le_edist s t hst x₁ x₂)
  have hwr := ENNReal.toReal_mono (by finiteness) hw
  rw [ENNReal.toReal_add (by finiteness) (edist_ne_top _ _),
    ENNReal.toReal_add (edist_ne_top _ _) hwfin,
    edist_dist, edist_dist, ENNReal.toReal_ofReal dist_nonneg,
    ENNReal.toReal_ofReal dist_nonneg] at hwr
  have hd := dist_triangle4 x₁ y₁ y₂ x₂
  rw [dist_comm y₂ x₂] at hd
  change dist x₁ x₂ - (wassersteinOnePrimal (κ x₁) (κ x₂)).toReal ≤
    dist y₁ y₂ - (wassersteinOnePrimal (κ y₁) (κ y₂)).toReal + _ + _
  linarith
/-- Fixing the second point, the transport gap is 2-Lipschitz. -/
theorem lipschitzWith_kernelTransportGap_left (F : MetricFlow.{u} I)
    (s t : I) (hst : s ≤ t) (y : F.Slice t) :
    LipschitzWith 2 (fun x => F.kernelTransportGap s t hst (x, y)) := by
  apply LipschitzWith.of_le_add_mul
  intro x z
  simpa using F.kernelTransportGap_le_add s t hst x y z y

/-- Fixing the first point, the transport gap is 2-Lipschitz. -/
theorem lipschitzWith_kernelTransportGap_right (F : MetricFlow.{u} I)
    (s t : I) (hst : s ≤ t) (x : F.Slice t) :
    LipschitzWith 2 (fun y => F.kernelTransportGap s t hst (x, y)) := by
  apply LipschitzWith.of_le_add_mul
  intro y z
  simpa using F.kernelTransportGap_le_add s t hst x y x z

/-- The transport gap is 4-Lipschitz for the product maximum metric. -/
theorem lipschitzWith_kernelTransportGap (F : MetricFlow.{u} I)
    (s t : I) (hst : s ≤ t) : LipschitzWith 4 (F.kernelTransportGap s t hst) := by
  apply LipschitzWith.of_le_add_mul
  intro p q
  have h := F.kernelTransportGap_le_add s t hst p.1 p.2 q.1 q.2
  change F.kernelTransportGap s t hst p ≤ F.kernelTransportGap s t hst q + 4 * dist p q
  rw [Prod.dist_eq]
  have h₁ := le_max_left (dist p.1 q.1) (dist p.2 q.2)
  have h₂ := le_max_right (dist p.1 q.1) (dist p.2 q.2)
  linarith

end Bamler.MetricFlow
