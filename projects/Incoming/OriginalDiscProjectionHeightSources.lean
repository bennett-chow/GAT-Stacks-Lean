/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscProjectionHeight
import OriginalDiscProjectionGlueSources

/-! # Projection atlas with compact Levi and differential bounds -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- The finite projections with the original exceptional height,
compact logarithmic Hessian estimates and projection derivative
bounds. The latter only use a threshold on d, independent of R. -/
def nativeDiscHeightAtlasContract : Prop :=
  ∀ {X E ι : Type*} [TopologicalSpace X] [CompactSpace X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι]
    (T : X → OpenPartialHomeomorph X E) (U : X → Set E)
    (W : X → E → ι → ℂ) (k : X → ι) (Ω : TopologicalSpace.Opens X) (R : X → ℝ),
    nativeDiscImmersionAtlas T U W k → Continuous R → (∀ x, R x ∈ Icc (0 : ℝ) 1) →
    (∀ x, x ∈ Ω ↔ 0 < R x) →
    (∀ p, ∃ (L : E → ℝ) (D : E → ℂ), ContDiffOn ℝ 2 L (U p) ∧ AnalyticOnNhd ℂ D (U p) ∧
      ∀ z ∈ U p, R ((T p).symm z) = Real.exp (L z) * ‖D z‖ ^ 2) →
    ∃ (J : Finset X) (d : J → X → ℝ), (∀ x, ∑ i, d i x = 1) ∧
      (∀ x, ∃ i, 0 < d i x) ∧ ∀ i, Continuous (d i) ∧ (∀ x, d i x ∈ Icc (0 : ℝ) 1) ∧
      let q := fun x => d i x * R x
      ∃ (O : TopologicalSpace.Opens X) (y : X → E) (w : X → E → ℝ)
        (s : X → E → ℂ) (b : X → E → E),
        (∀ x, x ∈ O ↔ 0 < q x) ∧ O ≤ Ω ∧ (∀ x, q x ≤ R x) ∧
        nativeDiscAmbientData q y T U w s b ∧
        ∀ p, ∀ K ⊆ U p, IsCompact K →
          let Q := q ∘ (T p).symm
          (∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, 0 < Q z →
            ContDiffAt ℝ 2 (Real.log ∘ Q) z ∧
            ∀ v, |nativeDiscLevi (Real.log ∘ Q) z v| ≤ C * ‖v‖ ^ 2) ∧
          ∀ δ : ℝ, 0 < δ → ∃ P : ℝ, 0 < P ∧ ∀ z ∈ K, δ ≤ d i ((T p).symm z) →
            ∀ v, ‖fderiv ℂ (y ∘ (T p).symm) z v‖ ^ 2 ≤ P * ‖v‖ ^ 2

/-- The whole family is selected before choosing the compact
cores or a positive projection threshold. Take the logarithm
only on the positive set of the combined height. -/
theorem native_disc_height_atlas : nativeDiscHeightAtlasContract := by
  intro X E ι _ _ _ _ _ _ T U W k Ω R h hc hR hΩ hloc
  obtain ⟨J, A, d, y, M, hsum, hcover, hm⟩ := native_disc_global_projections T U W k h
  choose L D hL hD hloc' using hloc
  refine ⟨J, d, hsum, hcover, fun i => ⟨(hm i).1, (hm i).2.1, ?_⟩⟩
  intro q
  let O : TopologicalSpace.Opens X := ⟨{x | 0 < q x},
    isOpen_lt continuous_const ((hm i).1.mul hc)⟩
  let s := fun p z => W p z (k i)
  let b := fun p => A i ∘ W p
  let w := fun p z => R ((T p).symm z) / M p z
  have hs (x) : q x ≤ R x := mul_le_of_le_one_left (hR x).1 ((hm i).2.1 x).2
  have ho : O ≤ Ω := fun x hx => (hΩ x).mpr (lt_of_lt_of_le hx (hs x))
  have H := (hm i).2.2
  let localData := fun p (K : Set E) (hk : IsCompact K) (hu : K ⊆ U p) =>
    native_disc_projection_height K (U p) (d i ∘ (T p).symm) (R ∘ (T p).symm)
      (M p) (L p) (D p) (s p) (b p) (y i ∘ (T p).symm) hk (H p).2.1 hu
      (H p).2.2.2.2.1 (H p).2.2.2.2.2.1 (H p).2.2.2.2.2.2.1
      (H p).2.2.2.2.2.2.2.1 (hL p) (hD p) (hloc' p) (H p).2.2.2.2.2.2.2.2
  refine ⟨O, y i, w, s, b, fun _ => Iff.rfl, ho, hs, ?_, ?_⟩
  · intro p
    have hp := localData p {T p p} isCompact_singleton
      (singleton_subset_iff.mpr (H p).2.2.2.1)
    exact ⟨(H p).1, (H p).2.2.1, hp.1, hp.2.2.2.1⟩
  · intro p K hu hk Q
    obtain ⟨hp, hl, he, _, hd⟩ := localData p K hk hu
    obtain ⟨C, hC, hb⟩ := native_disc_log_height K (U p) Q (w p)
      (fun z => L p z - Real.log (M p z)) (s p) (D p) (b p) hp hl (hD p) he
    exact ⟨⟨C, hC, fun z hz hz' => ⟨(hb z hz hz').1, fun v => (hb z hz hz').2 v |>.2⟩⟩, hd⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_height_atlas))

end DifferentialGeometry.PDE.RicciFlow
end
