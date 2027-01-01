/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscProjectionCores
import OriginalDiscProjectionHeightSources

/-! # Uniform estimates on finite selections of disc charts -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Shrink once before the choice of projection or threshold.
The original charts still contain the closed cores. -/
def nativeDiscCoreAtlasContract : Prop :=
  ∀ {X E ι : Type*} [TopologicalSpace X] [CompactSpace X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι]
    (T : X → OpenPartialHomeomorph X E) (U : X → Set E)
    (W : X → E → ι → ℂ) (k : X → ι) (Ω : TopologicalSpace.Opens X) (R : X → ℝ),
    nativeDiscImmersionAtlas T U W k → Continuous R → (∀ x, R x ∈ Icc (0 : ℝ) 1) →
    (∀ x, x ∈ Ω ↔ 0 < R x) →
    (∀ p, ∃ (L : E → ℝ) (D : E → ℂ), ContDiffOn ℝ 2 L (U p) ∧ AnalyticOnNhd ℂ D (U p) ∧
      ∀ z ∈ U p, R ((T p).symm z) = Real.exp (L z) * ‖D z‖ ^ 2) →
    ∃ V K : X → Set E, (∀ p, IsOpen (V p) ∧ T p p ∈ V p ∧ V p ⊆ K p ∧
      IsCompact (K p) ∧ K p ⊆ U p) ∧
    ∃ (J : Finset X) (d : J → X → ℝ), (∀ x, ∑ i, d i x = 1) ∧
      (∀ x, ∃ i, 0 < d i x) ∧ ∀ i, Continuous (d i) ∧ (∀ x, d i x ∈ Icc (0 : ℝ) 1) ∧
      let q := fun x => d i x * R x
      ∃ (O : TopologicalSpace.Opens X) (y : X → E) (w : X → E → ℝ)
        (s : X → E → ℂ) (b : X → E → E),
        (∀ x, x ∈ O ↔ 0 < q x) ∧ O ≤ Ω ∧ (∀ x, q x ≤ R x) ∧
        nativeDiscAmbientData q y T V w s b ∧ nativeDiscCoreEstimates O (d i) q y T V

/-- Choose one inner ball per center with closed ball still
inside the original patch. All projections use those balls. -/
theorem native_disc_core_atlas : nativeDiscCoreAtlasContract := by
  intro X E ι _ _ _ _ _ _ T U W k Ω R h hc hR hΩ hloc
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  have hball (p : X) : ∃ r : ℝ, 0 < r ∧ closedBall (T p p) r ⊆ U p :=
    nhds_basis_closedBall.mem_iff.mp ((h p).2.1.mem_nhds (h p).2.2.2.1)
  choose r hr hs using hball
  let V := fun p => ball (T p p) (r p)
  let K := fun p => closedBall (T p p) (r p)
  have hm (p) : V p ⊆ K p := ball_subset_closedBall
  have hu (p) : V p ⊆ U p := (hm p).trans (hs p)
  have hk (p) : IsCompact (K p) := isCompact_closedBall _ _
  refine ⟨V, K, fun p => ⟨isOpen_ball, mem_ball_self (hr p), hm p, hk p, hs p⟩, ?_⟩
  obtain ⟨J, d, hsum, hcov, hf⟩ := native_disc_height_atlas T U W k Ω R h hc hR hΩ hloc
  refine ⟨J, d, hsum, hcov, fun i => ⟨(hf i).1, (hf i).2.1, ?_⟩⟩
  intro q
  obtain ⟨O, y, w, s, b, ho, hsub, hq, ha, he⟩ := (hf i).2.2
  refine ⟨O, y, w, s, b, ho, hsub, hq, ?_,
    native_disc_projection_cores O (d i) q y T V K ho hm
      (fun p => he p (K p) (hs p) (hk p))⟩
  intro p
  obtain ⟨hp, ht, ⟨h₁, _, _, h₂, h₃, h₄, h₅, h₆⟩, h₇⟩ := ha p
  exact ⟨hp, (hu p).trans ht,
    ⟨h₁, isOpen_ball, singleton_subset_iff.mpr (mem_ball_self (hr p)),
      h₂.mono (hu p), h₃.mono (hu p), h₄.mono (hu p), h₅.mono (hu p),
      fun z hz => h₆ z (hu p hz)⟩, fun z hz => h₇ z (hu p hz)⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_core_atlas))

end DifferentialGeometry.PDE.RicciFlow
end
