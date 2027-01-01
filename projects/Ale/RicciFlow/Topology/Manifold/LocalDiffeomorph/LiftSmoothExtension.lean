/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Lift
import DifferentialGeometry.Analysis.Calculus.SmoothExtension.Closed

/-! # Smooth extension of an interval lift

A continuous lift of a smooth curve through a smooth local diffeomorphism
agrees locally with actual inverse branches. The pinned local-to-global
extension theorem gives a globally smooth vector-valued curve agreeing with
the lift on its closed interval. No lifting property outside that interval is
asserted or needed for interval parallel transport.
-/

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.isLiftOn
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- An actual interval lift of a globally smooth curve admits a globally
smooth extension with the same values on the entire closed interval. -/
theorem exists_contDiff_extension
    {F : E → M} {γ : ℝ → M} {U : Set E} {e₀ : E} {a b : ℝ} {η : ℝ → E}
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞ F U)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hη : isLiftOn F γ U e₀ a b η) :
    ∃ ζ : ℝ → E, ContDiff ℝ ∞ ζ ∧ EqOn ζ η (Icc a b) := by
  apply Analysis.exists_contDiff_extension_of_local (f := id) (g := η)
    (K := Icc a b) (by simpa only [image_id] using (isClosed_Icc : IsClosed (Icc a b)))
  intro x hx
  obtain ⟨φ, hxφ, hφeq⟩ := hloc ⟨η x, hη.mapsTo hx⟩
  have hxTarget : γ x ∈ φ.target := by
    rw [← (hη.2.2 x hx).2, hφeq hxφ]
    exact φ.map_source hxφ
  have hev : η ⁻¹' φ.source ∈ 𝓝[Icc a b] x :=
    (hη.continuousOn x hx).preimage_mem_nhdsWithin (φ.open_source.mem_nhds hxφ)
  obtain ⟨V, hV, hVs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev
  refine ⟨V ∩ γ ⁻¹' φ.target, inter_mem hV
    (hγ.continuous.continuousAt.preimage_mem_nhds (φ.open_target.mem_nhds hxTarget)),
    (φ.symm : M → E) ∘ γ, ?_, ?_⟩
  · exact (φ.contMDiffOn_invFun.comp hγ.contMDiffOn (fun _ hy => hy.2)).contDiffOn
  · intro y hy hyU
    have hys : η y ∈ φ.source := hVs ⟨hyU.1, hy⟩
    change φ.symm (γ y) = η y
    rw [← (hη.2.2 y hy).2, hφeq hys]
    exact φ.left_inv hys

end DifferentialGeometry.isLiftOn
