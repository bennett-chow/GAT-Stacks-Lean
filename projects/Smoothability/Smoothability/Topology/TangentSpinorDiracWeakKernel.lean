/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorDiracNativeCutoffH1
public import Smoothability.Topology.TangentSpinorDiracKernelCriterion
public import Smoothability.Topology.LinearChartDomains
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Global original H1 regularity of native Dirac annihilators -/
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

/-- Every annihilator of the ORIGINAL native Dirac image is the ORIGINAL L2
image of an actual kernel element in the ORIGINAL H1 completion. Genuine finite
scalar localization and supported graph reconstruction derive the regularity. -/
theorem exists_spinorH1_kernel_preimage_of_native_annihilator
    (v : s.SpinorL2)
    (hv : ∀ ψ : s.SmoothSpinorH1,
      inner ℂ (s.spinorH1Dirac (s.spinorH1Embedding ψ)) v = 0) :
    ∃ u : s.SpinorH1, s.spinorH1ToL2 u = v ∧ s.spinorH1Dirac u = 0 := by
  classical
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let β : Basis (Fin 4) ℝ F := (Module.finBasis ℝ F).reindex (finCongr s.modelRank)
  have hlocal (a : M) : ∃ U : TopologicalSpace.Opens M, a ∈ U ∧
      ∀ κ : M → ℝ, ∀ hκ : ContMDiff I 𝓘(ℝ) ∞ κ, tsupport κ ⊆ U →
        ∃ z : s.SpinorH1, s.spinorH1ToL2 z = s.spinorL2SmoothMul κ hκ v := by
    let e := extChartAt I a
    let L := ContinuousLinearEquiv.refl ℝ F
    obtain ⟨Ω, V, haV, _, _, hVO, hK, hKs, hKb, hInt, himage⟩ :=
      exists_nested_linear_chart_domains (I := I) a
        (BoundarylessManifold.isInteriorPoint (I := I))
        (s.smoothFrameLiftCover.cover a) (s.smoothFrameLiftCover.mem_cover a) L
    let K := (e.symm ∘ L.symm) '' closure (Ω : Set F)
    have hKa : K ⊆ (trivializationAt F (TangentSpace I) a).baseSet := by
      simpa only [extChartAt_source, TangentBundle.trivializationAt_baseSet] using hKs
    have him : e '' K = closure (Ω : Set F) := by
      change (id : F → F) '' (e '' K) = closure (Ω : Set F) at himage
      simpa only [image_id] using himage
    have hΩK : (Ω : Set F) ⊆ e '' K := by
      rw [him]
      exact subset_closure
    have hΩt : (Ω : Set F) ⊆ interior e.target := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := hΩK hy
      apply (I.isInteriorPoint_iff_of_mem_atlas (n := 1) one_ne_zero
        (chart_mem_atlas H a) ?_).mp (hInt x hx)
      simpa only [extChartAt_source] using hKs hx
    let U : TopologicalSpace.Opens M :=
      ⟨e.source ∩ e ⁻¹' (V : Set F), isOpen_extChartAt_preimage' a V.isOpen⟩
    have haU : a ∈ U := ⟨mem_extChartAt_source a, haV⟩
    refine ⟨U, haU, fun κ hκ hs => ?_⟩
    apply s.exists_spinorH1_preimage_of_annihilator_supported_scalar
      a a β K hK hKa hKb Ω hΩK hΩt v hv κ hκ
    · exact fun x hx => (hs hx).1
    · rintro _ ⟨x, hx, rfl⟩
      exact hVO (subset_closure (hs hx).2)
  choose U hcentre hU using hlocal
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun a : M => (U a : Set M)) (fun a => (U a).isOpen)
    (fun x _ => mem_iUnion_of_mem x (hcentre x))
  have hcover : (univ : Set M) ⊆ ⋃ a : t, (U a.val : Set M) := by
    intro x hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp (ht hx)
    obtain ⟨hat, hxa⟩ := mem_iUnion.mp ha
    exact mem_iUnion_of_mem ⟨a, hat⟩ hxa
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun a : t => (U a.val : Set M)) (fun a => (U a.val).isOpen) hcover
  have hp (a : t) : ∃ z : s.SpinorH1,
      s.spinorH1ToL2 z = s.spinorL2SmoothMul (ρ a) (ρ a).contMDiff v :=
    hU a.val (ρ a) (ρ a).contMDiff (hρ a)
  choose z hz using hp
  have hsum (x : M) : ∑ a : t, ρ a x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ x)
  have hmult : (∑ a : t, s.spinorL2SmoothMul (ρ a) (ρ a).contMDiff v) = v := by
    have he := s.sum_spinorL2SmoothMul_eq_id (fun a : t => (ρ a : M → ℝ))
      (fun a => (ρ a).contMDiff) hsum
    have he' := congrArg (fun T : s.SpinorL2 →L[ℂ] s.SpinorL2 => T v) he
    simpa only [_root_.sum_apply, ContinuousLinearMap.id_apply] using he'
  have hJ : s.spinorH1ToL2 (∑ a : t, z a) = v := by
    rw [map_sum]
    simpa only [hz] using hmult
  refine ⟨∑ a : t, z a, hJ, ?_⟩
  apply (s.spinorH1Dirac_eq_zero_iff_native_annihilator _).mpr
  intro ψ
  rw [hJ]
  exact hv ψ

end Smoothability.TangentSpinLift
