/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportCorrespondence
import RicciFlow.Bamler.MetricFlow.PointConvergenceCongr

/-! # Same-time source-support point selection preserving actual convergence -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
universe u v
namespace Bamler.MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A : Set ℝ}

theorem exists_sourceSupport_pointConvergesWithin_of_eventually_mem
    (C : Correspondence.{u, v} F A) (μ : ∀ k, (F (some k)).ConjugateHeatFlow)
    (T : ∀ o, I o) (xInf : (F none).Slice (T none))
    (x : ∀ k, (F (some k)).Slice (T (some k))) (J : Set ℝ)
    (hx : C.PointConvergesWithin T
      (fun o => match o with | none => xInf | some k => x k) J)
    (hsupport : ∀ᶠ k in atTop, x k ∈
      ((μ k).probability (T (some k)) : Measure ((F (some k)).Slice (T (some k)))).support) :
    ∃ y : ∀ k, (MetricFlowPair.ofConjugateHeatFlowSupport (μ k)).flow.Slice (T (some k)),
      (∀ᶠ k in atTop, (y k).val = x k) ∧
      (C.restrictSourceSupport μ).PointConvergesWithin T
        (fun o => match o with | none => xInf | some k => y k) J := by
  classical
  have hnonempty (k : ℕ) :
      ((μ k).probability (T (some k)) :
        Measure ((F (some k)).Slice (T (some k)))).support.Nonempty :=
    Measure.nonempty_support (IsProbabilityMeasure.ne_zero _)
  let y (k : ℕ) : (MetricFlowPair.ofConjugateHeatFlowSupport (μ k)).flow.Slice (T (some k)) :=
    if h : x k ∈ ((μ k).probability (T (some k)) : Measure _).support then ⟨x k, h⟩
    else ⟨(hnonempty k).choose, (hnonempty k).choose_spec⟩
  have he : ∀ᶠ k in atTop, (y k).val = x k := hsupport.mono fun k hk => by simp [y, hk]
  refine ⟨y, he, (C.restrictSourceSupport_pointConvergesWithin_iff μ T xInf y J).mpr ?_⟩
  let z : ∀ o, (F o).SpaceTime := fun o => ⟨T o, match o with
    | none => xInf
    | some k => x k⟩
  let w : ∀ o, (F o).SpaceTime := fun o => ⟨T o, match o with
    | none => xInf
    | some k => (y k).val⟩
  have hz : C.PointConvergesWithin (fun o => (z o).time) (fun o => (z o).point) J := by
    simpa only [z] using hx
  have hw := hz.congr_eventually (y := w) rfl (he.mono fun k hk => by
    dsimp only [z, w]
    rw [hk])
  exact hw
end Bamler.MetricFlow.Correspondence
