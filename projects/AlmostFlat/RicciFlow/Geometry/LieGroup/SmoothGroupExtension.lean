/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.InvariantTangent
import DifferentialGeometry.Analysis.Calculus.SmoothExtension.Compact

/-! # Global smooth representatives on compact parameter tubes

Actual global coordinate diffeomorphisms allow extension of smooth group maps
near a compact tube. Normalizing the initial slice preserves the map near the
tube if its original initial values are the identity there.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Manifold Filter Set
open scoped Manifold ContDiff Topology
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- A smooth group family near a compact tube has a globally smooth representative
with an identically normalized initial slice, agreeing on a neighborhood of the
tube. The compact tube must contain the time-zero projection of its points. -/
theorem exists_global_smooth_normalized_extension
    (c : Q ≃ₘ^∞⟮𝓘(ℝ, Q), I⟯ G) (f : ℝ × P → G)
    {U K : Set (ℝ × P)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × P) I ∞ f U)
    (hKzero : ∀ q ∈ K, ((0 : ℝ), q.2) ∈ K)
    {V : Set P} (hV : IsOpen V) (hKV : ∀ q ∈ K, q.2 ∈ V)
    (hzero : ∀ x ∈ V, f (0, x) = 1) :
    ∃ F : ℝ × P → G, ContMDiff 𝓘(ℝ, ℝ × P) I ∞ F ∧
      (∀ x, F (0, x) = 1) ∧ F =ᶠ[𝓝ˢ K] f := by
  have hc : ContDiffOn ℝ ∞ (c.symm ∘ f) U :=
    (c.symm.contMDiff.comp_contMDiffOn hf).contDiffOn
  obtain ⟨a, ha, _, hea⟩ :=
    DifferentialGeometry.Analysis.exists_contDiff_compactSupport_extension_on_isCompact
      hK hU hKU hc
  let g : ℝ × P → G := c ∘ a
  have hg : ContMDiff 𝓘(ℝ, ℝ × P) I ∞ g := c.contMDiff.comp ha.contMDiff
  have heg : g =ᶠ[𝓝ˢ K] f := by
    filter_upwards [hea] with q hq
    change c (a q) = f q
    rw [hq]
    exact c.apply_symm_apply (f q)
  let F : ℝ × P → G := fun q => (g (0, q.2))⁻¹ * g q
  have hF : ContMDiff 𝓘(ℝ, ℝ × P) I ∞ F :=
    (hg.comp (contDiff_const.prodMk contDiff_snd).contMDiff).inv.mul hg
  refine ⟨F, hF, fun x => by simp [F], ?_⟩
  apply eventually_nhdsSet_iff_forall.mpr
  intro q hq
  have he := eventually_nhdsSet_iff_forall.mp heg q hq
  have he0 := eventually_nhdsSet_iff_forall.mp heg (0, q.2) (hKzero q hq)
  have he0' : ∀ᶠ z : ℝ × P in 𝓝 q, g (0, z.2) = f (0, z.2) :=
    (continuous_const.prodMk continuous_snd).continuousAt.eventually he0
  have hV' : ∀ᶠ z : ℝ × P in 𝓝 q, z.2 ∈ V :=
    continuous_snd.continuousAt.eventually (hV.mem_nhds (hKV q hq))
  filter_upwards [he, he0', hV'] with z hz hz0 hzV
  change (g (0, z.2))⁻¹ * g z = f z
  rw [hz, hz0, hzero z.2 hzV, inv_one, one_mul]

end LieGroup
