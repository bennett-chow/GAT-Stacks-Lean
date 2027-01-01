/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorDiracUnweightedGraph
public import Smoothability.Topology.TangentSpinorH1LocalizedGraphLimit
public import Smoothability.Topology.TangentSpinorL2SupportedFaithful
public import Smoothability.Topology.TangentSpinorL2CutoffCompatibility
public import Smoothability.Topology.TangentSpinorL2CutoffClosure
public import Smoothability.Topology.ScalarChartPullback
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Actual compact cutoffs of original Dirac annihilators belong to original H1 -/
public section
noncomputable section
open Bundle TauCeti MeasureTheory Module Set Filter
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [BoundarylessManifold I M] (s : TangentSpinLift I M)
local instance cutoffH1ImageBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance cutoffH1ImageVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance cutoffH1ImageMem (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

open Classical in
/-- Every literal compact chart cutoff of an original native Dirac annihilator
is the image of an element of the ORIGINAL H1 completion. Scalar smoothness,
graph approximation, supported closure membership and identification are derived. -/
theorem exists_spinorH1_preimage_of_annihilator_chart_cutoff
    (a b : M) (β : Basis (Fin 4) ℝ F) (K : Set M) (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt F (TangentSpace I) a).baseSet)
    (hb : K ⊆ s.smoothFrameLiftCover.cover b) (Ω : TopologicalSpace.Opens F)
    (hΩK : (Ω : Set F) ⊆ (extChartAt I a) '' K)
    (hΩ : (Ω : Set F) ⊆ interior (extChartAt I a).target)
    (v : s.SpinorL2)
    (hv : ∀ ψ : s.SmoothSpinorH1,
      inner ℂ (s.spinorH1Dirac (s.spinorH1Embedding ψ)) v = 0)
    (χ : F → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ Ω) :
    let κ : M → ℝ := fun x =>
      if x ∈ (extChartAt I a).source then χ (extChartAt I a x) else 0
    ∃ hκ : ContMDiff I 𝓘(ℝ) ∞ κ,
      ∃ z : s.SpinorH1, s.spinorH1ToL2 z = s.spinorL2SmoothMul κ hκ v := by
  classical
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let ν := (Module.finBasis ℝ F).addHaar
  let e := extChartAt I a
  let κ : M → ℝ := fun x => if x ∈ e.source then χ (e x) else 0
  obtain ⟨hκ, _, hκs, hκχ⟩ := contMDiff_compact_chart_pullback a χ hχ hc
    (hs.trans (hΩ.trans interior_subset))
  obtain ⟨A, hA, hgraph⟩ :=
    s.exists_spinorL2_coordinateLocalization_annihilator_original_graph
      a b β K hK ha hb Ω hΩK hΩ
  obtain ⟨hu, hf, _, Ψ, ⟨ε₀, hε₀, L, hL, hLΩ, hχL, hΨ⟩, hut, hft⟩ :=
    hgraph v hv χ hχ hc hs
  let ε : ℕ → ℝ := fun n => ε₀ / ((n : ℝ) + 2)
  have hε (n : ℕ) : 0 < ε n ∧ ε n < ε₀ := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hd : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    refine ⟨div_pos hε₀ hd, (div_lt_iff₀ hd).mpr ?_⟩
    nlinarith
  have hεt : Tendsto ε atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall (fun n => (hε n).1)⟩
    simpa only [ε, Nat.cast_add, Nat.cast_ofNat] using
      (tendsto_add_atTop_iff_nat 2).mpr (tendsto_const_div_atTop_nhds_zero_nat ε₀)
  have hΩb (y : F) (hy : y ∈ Ω) : e.symm y ∈ s.smoothFrameLiftCover.cover b := by
    obtain ⟨x, hx, he⟩ := hΩK hy
    have hxs : x ∈ e.source := by
      simpa only [e, extChartAt_source, TangentBundle.trivializationAt_baseSet] using ha hx
    rw [← he, e.left_inv hxs]
    exact hb hx
  obtain ⟨z, hzclosure, hzA⟩ := s.exists_spinorH1_supported_limit_with_localization
    a b Ω hΩ hΩb L hL hLΩ (fun n => Ψ (ε n))
    (fun n => (hΨ _ (hε n).1 (hε n).2).1)
    (fun n => (hΨ _ (hε n).1 (hε n).2).2.1)
    (fun n => (hΨ _ (hε n).1 (hε n).2).2.2.2.1)
    (fun n => (hΨ _ (hε n).1 (hε n).2).2.2.2.2)
    _ _ hu hf (hut.comp hεt) (hft.comp hεt) A hA
  let B : Set M := e.symm '' L
  have hLt : L ⊆ e.target := hLΩ.trans (hΩ.trans interior_subset)
  have hB : IsCompact B :=
    hL.image_of_continuousOn ((continuousOn_extChartAt_symm (I := I) a).mono hLt)
  have hBs : B ⊆ e.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact e.map_target (hLt hy)
  have hBa : B ⊆ (trivializationAt F (TangentSpace I) a).baseSet := by
    simpa only [e, extChartAt_source, TangentBundle.trivializationAt_baseSet] using hBs
  have hBb : B ⊆ s.smoothFrameLiftCover.cover b := by
    rintro _ ⟨y, hy, rfl⟩
    exact hΩb y (hLΩ hy)
  have hBΩ : e '' B ⊆ Ω := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [e.right_inv (hLt hy)]
    exact hLΩ hy
  have hTclosure := s.spinorL2SmoothMul_mem_supported_closure κ hκ B
    (hκs.trans (image_mono hχL)) v
  have hTA := s.spinorL2SmoothMul_localization_ae a b Ω κ hκ χ hχ.continuous hc
    (fun y hy => hκχ y (interior_subset (hΩ hy))) A hA v
  have hfaith := s.spinorL2_localization_injOn_supported_closure
    a b B hB hBa hBb Ω hBΩ A hA
  exact ⟨hκ, z, hfaith hzclosure hTclosure (Lp.ext (hzA.trans hTA.symm))⟩

end Smoothability.TangentSpinLift
