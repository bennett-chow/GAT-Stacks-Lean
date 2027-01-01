/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorDiracCutoffH1
public import Smoothability.Topology.ScalarChartSmoothExtension

/-! # Genuine native scalar cutoffs of original weak Dirac kernels lift to old H1 -/
public section
noncomputable section
open Bundle TauCeti Module Set
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [BoundarylessManifold I M] (s : TangentSpinLift I M)

/-- The original native scalar, including its literal completed multiplier,
is retained when a genuine chart cutoff is reconstructed in the old H1 space. -/
theorem exists_spinorH1_preimage_of_annihilator_supported_scalar
    (a b : M) (β : Basis (Fin 4) ℝ F) (K : Set M) (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt F (TangentSpace I) a).baseSet)
    (hb : K ⊆ s.smoothFrameLiftCover.cover b) (Ω : TopologicalSpace.Opens F)
    (hΩK : (Ω : Set F) ⊆ (extChartAt I a) '' K)
    (hΩ : (Ω : Set F) ⊆ interior (extChartAt I a).target)
    (v : s.SpinorL2)
    (hv : ∀ ψ : s.SmoothSpinorH1,
      inner ℂ (s.spinorH1Dirac (s.spinorH1Embedding ψ)) v = 0)
    (κ : M → ℝ) (hκ : ContMDiff I 𝓘(ℝ) ∞ κ)
    (hs : tsupport κ ⊆ (extChartAt I a).source)
    (hi : (extChartAt I a) '' tsupport κ ⊆ Ω) :
    ∃ z : s.SpinorH1, s.spinorH1ToL2 z = s.spinorL2SmoothMul κ hκ v := by
  classical
  let e := extChartAt I a
  let χ := (Ω : Set F).indicator (κ ∘ e.symm)
  obtain ⟨hχ, hcχ, hsχ, _, hχκ⟩ := contDiff_compact_chart_scalar_extension
    a Ω (hΩ.trans interior_subset) κ hκ (isClosed_tsupport κ).isCompact hs hi
  obtain ⟨hκ', z, hz⟩ := s.exists_spinorH1_preimage_of_annihilator_chart_cutoff
    a b β K hK ha hb Ω hΩK hΩ v hv χ hχ hcχ (hsχ.trans hi)
  have he : (fun x => if x ∈ e.source then χ (e x) else 0) = κ := by
    funext x
    by_cases hx : x ∈ e.source
    · simp only [ite_eq_left hx]
      exact hχκ x hx
    · simp only [ite_eq_right hx]
      exact (image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))).symm
  refine ⟨z, ?_⟩
  convert hz using 1
  congr 2
  exact he.symm

end Smoothability.TangentSpinLift
