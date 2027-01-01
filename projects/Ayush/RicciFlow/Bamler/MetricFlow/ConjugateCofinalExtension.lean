/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConjugateEvolution
/-! # Unique conjugate extension from a future-cofinal time subset -/
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow
universe u
variable {I J : Set ℝ}
private theorem cofinal_probability_eq (F : MetricFlow.{u} I) (hJI : J ⊆ I)
    (α : ∀ t : J, ProbabilityMeasure (F.Slice ⟨t,hJI t.2⟩))
    (hα : ∀ (s t : J) (hst : s ≤ t), (α s : Measure _) =
      F.kernel ⟨s,hJI s.2⟩ ⟨t,hJI t.2⟩ hst ∘ₘ (α t : Measure _))
    (s : I) (t v : J) (hst : (s : ℝ) ≤ t) (hsv : (s : ℝ) ≤ v) :
    F.kernel s ⟨t,hJI t.2⟩ hst ∘ₘ (α t : Measure _) =
      F.kernel s ⟨v,hJI v.2⟩ hsv ∘ₘ (α v : Measure _) := by
  let w : J := max t v
  rw [hα t w (le_max_left _ _), hα v w (le_max_right _ _)]
  rw [Measure.comp_assoc, Measure.comp_assoc, F.kernel_comp, F.kernel_comp]
namespace ConjugateHeatFlow
/-- Extend an actual compatible conjugate probability family from a future-cofinal
time subset, by the original backward kernels. No moment or concentration hypothesis. -/
noncomputable def extendCofinal (F : MetricFlow.{u} I) (hJI : J ⊆ I)
    (hc : ∀ s : I, ∃ t : J, (s : ℝ) ≤ t)
    (μ : (F.restrict hJI).ConjugateHeatFlow) : F.ConjugateHeatFlow := by
  let α : ∀ t : J, ProbabilityMeasure (F.Slice ⟨t,hJI t.2⟩) := μ.probability
  have hα : ∀ (s t : J) (hst : s ≤ t), (α s : Measure _) =
      F.kernel ⟨s,hJI s.2⟩ ⟨t,hJI t.2⟩ hst ∘ₘ (α t : Measure _) := μ.reproduction
  exact {
    probability := fun s => (F.kernel s ⟨(hc s).choose,hJI (hc s).choose.2⟩
      (hc s).choose_spec ∘ₘ (α (hc s).choose : Measure _)).toProbabilityMeasure
    reproduction := fun s t hst => by
      change F.kernel s ⟨(hc s).choose,hJI (hc s).choose.2⟩ (hc s).choose_spec ∘ₘ
          (α (hc s).choose : Measure _) =
        F.kernel s t hst ∘ₘ (F.kernel t ⟨(hc t).choose,hJI (hc t).choose.2⟩
          (hc t).choose_spec ∘ₘ (α (hc t).choose : Measure _))
      rw [Measure.comp_assoc, F.kernel_comp]
      exact cofinal_probability_eq F hJI α hα s _ _ _ _ }
variable (F : MetricFlow.{u} I) (hJI : J ⊆ I)
    (hc : ∀ s : I, ∃ t : J, (s : ℝ) ≤ t)
    (μ : (F.restrict hJI).ConjugateHeatFlow)
/-- At any time, the extended probability is the original backward mixture
from ANY later original time, independently of the choice used in the construction. -/
theorem extendCofinal_probability (s : I) (t : J) (hst : (s : ℝ) ≤ t) :
    ((extendCofinal F hJI hc μ).probability s : Measure _) =
      F.kernel s ⟨t,hJI t.2⟩ hst ∘ₘ
        ((show ProbabilityMeasure (F.Slice ⟨t,hJI t.2⟩) from μ.probability t) : Measure _) :=
  cofinal_probability_eq F hJI (fun t => μ.probability t) μ.reproduction s _ _ _ _
/-- The extended conjugate flow restricts exactly to the supplied original flow. -/
theorem extendCofinal_restrict :
    (extendCofinal F hJI hc μ).restrict F hJI = μ := by
  apply ConjugateHeatFlow.ext
  intro s
  apply Subtype.ext
  change ((extendCofinal F hJI hc μ).probability ⟨s,hJI s.2⟩ : Measure (F.Slice ⟨s,hJI s.2⟩)) =
    ((show ProbabilityMeasure (F.Slice ⟨s,hJI s.2⟩) from μ.probability s) : Measure _)
  rw [extendCofinal_probability F hJI hc μ _ s le_rfl, F.kernel_refl]
  simp
/-- The extension is unique among all conjugate probability flows with the
given restriction, without additional moments, support or concentration assumptions. -/
theorem eq_extendCofinal (ν : F.ConjugateHeatFlow)
    (hν : ν.restrict F hJI = μ) : ν = extendCofinal F hJI hc μ := by
  apply ConjugateHeatFlow.ext
  intro s
  obtain ⟨t,hst⟩ := hc s
  apply Subtype.ext
  change (ν.probability s : Measure (F.Slice s)) =
    ((extendCofinal F hJI hc μ).probability s : Measure (F.Slice s))
  rw [extendCofinal_probability F hJI hc μ s t hst, ν.reproduction s ⟨t,hJI t.2⟩ hst]
  have h := congrArg (fun α => α.probability t) hν
  change ν.probability ⟨t,hJI t.2⟩ = μ.probability t at h
  rw [h]
end ConjugateHeatFlow
end Bamler.MetricFlow
