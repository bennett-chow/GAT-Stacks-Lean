/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalComplexCovectorHeatProofAnalysis

/-! Uncompiled whole-proof SOURCE. Exact initial/right derivatives, full Euler limits,
Bochner Laplace transforms and genuine nonstationarity under the same normalized map. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatProof
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]


variable [NormedSpace ℂ Y]

/-- The full native domain vector and its value are recovered from the exact graph. -/
theorem transported_domain_vector (T : X ≃ₗᵢ[ℝ] Y)
    (A : X →ₗ.[ℝ] X) (Ac : Y →ₗ.[ℂ] Y)
    (hg : ∀ x y, (T x, T y) ∈ Ac.graph ↔ (x, y) ∈ A.graph) (v : Ac.domain) :
    ∃ u : A.domain, T u.val = v.val ∧ T (A u) = Ac v := by
  obtain ⟨x, hx⟩ := T.surjective v.val
  obtain ⟨y, hy⟩ := T.surjective (Ac v)
  have hxy := (hg x y).mp (show (T x, T y) ∈ Ac.graph by rw [hx, hy]; exact Ac.mem_graph v)
  obtain ⟨u, hu, huy⟩ := (A.mem_graph_iff).mp hxy
  exact ⟨u, (congrArg T hu).trans hx, (congrArg T huy).trans hy⟩

/-- The literal strong equation transports on the entire positive-time domain. -/
theorem strong_condition_transport (T : X ≃ₗᵢ[ℝ] Y)
    (A : X →ₗ.[ℝ] X) (Ac : Y →ₗ.[ℂ] Y)
    (hg : ∀ x y, (T x, T y) ∈ Ac.graph ↔ (x, y) ∈ A.graph)
    (x : X) (w : ℝ → X)
    (hw : w 0 = x ∧ ContinuousOn w (Ici 0) ∧
      ∀ t, 0 < t → ∃ u : A.domain, u.val = w t ∧ HasDerivAt w (-(A u)) t) :
    T (w 0) = T x ∧ ContinuousOn (fun t => T (w t)) (Ici 0) ∧
      ∀ t, 0 < t → ∃ v : Ac.domain,
        v.val = T (w t) ∧ HasDerivAt (fun s => T (w s)) (-(Ac v)) t := by
  refine ⟨congrArg T hw.1, T.continuous.comp_continuousOn hw.2.1, ?_⟩
  intro t ht
  obtain ⟨u, hu, hd⟩ := hw.2.2 t ht
  have hgraph := (hg u.val (A u)).mpr (A.mem_graph u)
  obtain ⟨v, hv, hAv⟩ := (Ac.mem_graph_iff).mp hgraph
  change v.val = T u.val at hv
  change Ac v = T (A u) at hAv
  refine ⟨v, hv.trans (congrArg T hu), ?_⟩
  have hh := (isometry_hasDerivAt_iff T w (-(A u)) t).mpr hd
  simpa only [map_neg, ← hAv] using hh

/-- The converse strong equation is derived using the actual inverse isometry. -/
theorem strong_condition_inverse (T : X ≃ₗᵢ[ℝ] Y)
    (A : X →ₗ.[ℝ] X) (Ac : Y →ₗ.[ℂ] Y)
    (hg : ∀ x y, (T x, T y) ∈ Ac.graph ↔ (x, y) ∈ A.graph)
    (x : X) (w : ℝ → Y)
    (hw : w 0 = T x ∧ ContinuousOn w (Ici 0) ∧
      ∀ t, 0 < t → ∃ v : Ac.domain, v.val = w t ∧ HasDerivAt w (-(Ac v)) t) :
    T.symm (w 0) = x ∧ ContinuousOn (fun t => T.symm (w t)) (Ici 0) ∧
      ∀ t, 0 < t → ∃ u : A.domain,
        u.val = T.symm (w t) ∧ HasDerivAt (fun s => T.symm (w s)) (-(A u)) t := by
  refine ⟨by rw [hw.1, T.symm_apply_apply],
    T.symm.continuous.comp_continuousOn hw.2.1, ?_⟩
  intro t ht
  obtain ⟨v, hv, hd⟩ := hw.2.2 t ht
  obtain ⟨u, hu, hAu⟩ := transported_domain_vector T A Ac hg v
  refine ⟨u, ?_, ?_⟩
  · apply T.injective
    rw [T.apply_symm_apply, hu, hv]
  · have hh := (isometry_hasDerivAt_iff T.symm w (-(Ac v)) t).mpr hd
    have hhA : T.symm (-(Ac v)) = -(A u) := by
      rw [← hAu, map_neg, T.symm_apply_apply]
    rw [hhA] at hh
    exact hh

/-- Changing only irrelevant negative-time values preserves the strong equation. -/
theorem strong_condition_congr {𝕜 : Type*} [Ring 𝕜] [Module 𝕜 X]
    (A : X →ₗ.[𝕜] X) (x : X) (w v : ℝ → X)
    (heq : EqOn v w (Ici 0))
    (hw : w 0 = x ∧ ContinuousOn w (Ici 0) ∧
      ∀ t, 0 < t → ∃ u : A.domain, u.val = w t ∧ HasDerivAt w (-(A u)) t) :
    v 0 = x ∧ ContinuousOn v (Ici 0) ∧
      ∀ t, 0 < t → ∃ u : A.domain, u.val = v t ∧ HasDerivAt v (-(A u)) t := by
  refine ⟨(heq (by simp)).trans hw.1, hw.2.1.congr heq, ?_⟩
  intro t ht
  obtain ⟨u, hu, hd⟩ := hw.2.2 t ht
  refine ⟨u, hu.trans (heq (le_of_lt ht)).symm, ?_⟩
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  change 0 < s at hs
  exact heq (le_of_lt hs)
end DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatProof
