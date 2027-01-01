/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.SupportedExtension

/-! # Compactly supported extension through a partial diffeomorphism

This extends the existing smooth construction to every regularity, including
C1. The actual extension uses the existing `extendById` map, and its inverse
uses the existing inverse-extension theorem.
-/

noncomputable section
open Set Filter Function Manifold
open scoped Topology ContDiff Manifold
namespace PartialDiffeomorph
variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace G N] {n : ℕ∞ω}

private theorem contMDiff_supportedExtend
    (e : PartialDiffeomorph I J M N n) {f : N → N} (hf : ContMDiff J J n f)
    (hmap : MapsTo f e.target e.target) {K : Set N} (hK : IsCompact K)
    (hKt : K ⊆ e.target) (hfix : EqOn f id Kᶜ) :
    ContMDiff I I n (e.toOpenPartialHomeomorph.extendById f) := by
  have hKi : IsCompact (e.symm '' K) :=
    hK.image_of_continuousOn (e.symm.contMDiffOn.continuousOn.mono hKt)
  intro x
  by_cases hx : x ∈ e.source
  · have hc := e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hx)
    have hi := e.symm.contMDiffOn.contMDiffAt
      (e.open_target.mem_nhds (hmap (e.toPartialEquiv.map_source hx)))
    apply (hi.comp x (hf.contMDiffAt.comp x hc)).congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact ite_eq_left hy
  · have hxK : x ∉ e.symm '' K := by
      rintro ⟨y, hy, hxy⟩
      exact hx (hxy ▸ e.toPartialEquiv.map_target (hKt hy))
    apply contMDiffAt_id.congr_of_eventuallyEq
    filter_upwards [hKi.isClosed.isOpen_compl.mem_nhds hxK] with y hy
    exact OpenPartialHomeomorph.extendById_eq_of_notMem_image
      e.toOpenPartialHomeomorph f (fun _ hz => hfix hz) hy

/-- A diffeomorphism supported in a compact subset of a partial coordinate
source extends through those coordinates to a global diffeomorphism of the
same regularity, fixing the complement of the actual compact image. -/
theorem exists_compact_extension
    (e : PartialDiffeomorph J I N M n) (d : N ≃ₘ^n⟮J, J⟯ N)
    {K : Set N} (hK : IsCompact K) (hKs : K ⊆ e.source) (hfix : EqOn d id Kᶜ) :
    ∃ D : M ≃ₘ^n⟮I, I⟯ M,
      (∀ x ∈ e.source, D (e x) = e (d x)) ∧ EqOn D id (e '' K)ᶜ := by
  classical
  have hfixi : EqOn d.symm id Kᶜ := by
    intro x hx
    exact (congrArg d.symm (hfix hx)).symm.trans (d.symm_apply_apply x)
  have hmap {f : N → N} (hi : Injective f) (h : EqOn f id Kᶜ) :
      MapsTo f e.source e.source := by
    intro x hx
    by_contra hfx
    have he : f (f x) = f x := h (fun hz => hfx (hKs hz))
    exact hfx ((hi he).symm ▸ hx)
  have hdmap := hmap d.injective hfix
  have himap := hmap d.symm.injective hfixi
  let c := e.symm.toOpenPartialHomeomorph
  let D : M ≃ₘ^n⟮I, I⟯ M :=
    { toEquiv :=
        { toFun := c.extendById d
          invFun := c.extendById d.symm
          left_inv := DifferentialGeometry.Topology.Manifold.leftInverse_extendById_of_mapsTo
            c d.symm_apply_apply hdmap
          right_inv := DifferentialGeometry.Topology.Manifold.leftInverse_extendById_of_mapsTo
            c d.apply_symm_apply himap }
      contMDiff_toFun := contMDiff_supportedExtend e.symm d.contMDiff hdmap hK hKs hfix
      contMDiff_invFun := contMDiff_supportedExtend e.symm d.symm.contMDiff himap hK hKs hfixi }
  refine ⟨D, ?_, ?_⟩
  · intro x hx
    change c.extendById d (e x) = e (d x)
    rw [show c.extendById d (e x) = c.symm (d (c (e x))) from
      ite_eq_left (e.toPartialEquiv.map_source hx)]
    change e (d (e.toPartialEquiv.symm (e x))) = e (d x)
    rw [e.toPartialEquiv.left_inv hx]
  · intro x hx
    exact OpenPartialHomeomorph.extendById_eq_of_notMem_image c d (fun _ hz => hfix hz) hx

end PartialDiffeomorph
