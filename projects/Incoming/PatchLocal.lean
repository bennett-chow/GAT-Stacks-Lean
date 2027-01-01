/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu initial-current restriction.
-/
import PatchCutoff

/-! # Local ambient extension on one affine chart -/

noncomputable section
open Set Filter MeasureTheory Bundle IsManifold Manifold
open ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.DifferentialForm (chartPullback contDiffOn_chartPullback)
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E V Y β : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace V] [ChartedSpace E V]
    [IsManifold 𝓘(ℂ, E) ∞ V] [TopologicalSpace Y] [Fintype β] [DecidableEq β]
    {m n : ℕ}
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)

variable {p : V → Y} {w : Y → β → ℂ}

set_option maxHeartbeats 2000000 in
-- Retain the same inverse germ, denominator and real tangent coefficients.
/-- Near any regular center, every invariant test with support in a
sufficiently small compact set comes from one smooth compact affine test.
The affine support avoids the entire deleted locus. -/
theorem patch_local (hw : RatioPatches w) (hn : ∀ y, w y ≠ 0)
    (hp : Topology.IsOpenEmbedding p) (hg : AnalyticGerms E w p) (x : V) :
    ∃ U : Set V, IsOpen U ∧ x ∈ U ∧
      ∀ (K : Set V), IsCompact K → K ⊆ U → ∀ σ : Form E V m, VanishesOff σ K →
      jPullback jPullbackSmooth σ = σ → PatchTest w p σ := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp (hn (p x))
  let c := chartAt E x
  let Z := fun y => affineRatios a (w y)
  let R := Z ∘ p ∘ c.symm
  have hx : x ∈ c.source := mem_chart_source E x
  obtain ⟨hR, H, hi, B, ho, hm, hmap, hH, _⟩ :=
    affine_ratio_retraction hw hp.continuous hg x a ha
  have hr : ∀ᶠ u in 𝓝 x, u ∈ c.source ∧
      ContDiffAt ℂ ∞ R (c u) ∧ H ∘ R =ᶠ[𝓝 (c u)] id := by
    have hc := c.continuousAt hx
    filter_upwards [c.open_source.mem_nhds hx, hc.eventually (hR.eventually (by simp)),
      hc.eventually hi.eventuallyEq_nhds] with u hu h e
    exact ⟨hu, h.of_le (by simp), e⟩
  obtain ⟨O, hsub, hO, hxo⟩ := mem_nhds_iff.mp hr
  obtain ⟨S, hs, hS⟩ := ratio_neighborhood hw ha
    ((hp.isOpenMap O hO).eventually_mem (show p x ∈ p '' O from ⟨x, hxo, rfl⟩))
  let D := B ∩ interior S
  have hd : IsOpen D := ho.inter isOpen_interior
  have hd₀ : Z (p x) ∈ D := by
    have h : R (c x) ∈ B := hm
    rw [show R (c x) = Z (p x) by simp [R, c.left_inv hx]] at h
    exact ⟨h, mem_interior_iff_mem_nhds.mpr hs⟩
  have allD (y) (hy : w y a ≠ 0) (hz : Z y ∈ D) : y ∈ p '' O :=
    hS y hy (interior_subset hz.2)
  let U := {u | w (p u) a ≠ 0 ∧ Z (p u) ∈ D}
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro u ⟨hu, hz⟩
    exact inter_mem (hp.continuous.continuousAt.preimage_mem_nhds ((hw a).1.mem_nhds hu))
      (((ratio_continuousAt hw hu).comp hp.continuous.continuousAt).preimage_mem_nhds
        (hd.mem_nhds hz))
  refine ⟨U, hU, ⟨ha, hd₀⟩, ?_⟩
  intro K hK hku σ hσ hj
  have hc : c ∈ maximalAtlas 𝓘(ℂ, E) ∞ V := IsManifold.chart_mem_maximalAtlas x
  have ht : ContDiffOn ℝ ∞ (chartPullback c σ) c.target :=
    contDiffOn_chartPullback c
      (contMDiffOn_symm_of_mem_maximalAtlas (ComplexManifold.maximalAtlas_real hc)) σ
  have hkg : IsCompact ((Z ∘ p) '' K) := hK.image_of_continuousOn fun u hu =>
    ((ratio_continuousAt hw (hku hu).1).comp hp.continuous.continuousAt).continuousWithinAt
  obtain ⟨ρ, η, one, heta, sm, compact, support, factor⟩ :=
    compact_lift hkg hd (Set.image_subset_iff.mpr fun _ hu => (hku hu).2) c.open_target
      H (hH.mono inter_subset_left) (hmap.mono_left inter_subset_left) _ ht (by
        intro z hz v
        have e := chartPullback_jPullback jPullbackSmooth hc σ hz
        rw [hj] at e
        exact congrArg (fun a : E [⋀^Fin m]→L[ℝ] ℝ => a v) e.symm)
  refine ⟨x, a, D, η, hd, sm, compact, support, factor, ?_, ?_, ?_⟩
  · intro y hy hz
    obtain ⟨u, hu, rfl⟩ := allD y hy hz
    exact ⟨u, (hsub hu).1, rfl⟩
  · intro u hu
    exact hku (Classical.byContradiction fun h => hu (hσ u h))
  intro z hz hv hD
  obtain ⟨u, hu, e⟩ := allD (p (c.symm z)) hv hD
  have eu := hp.injective e
  subst u
  obtain ⟨_, hs', he⟩ := hsub hu
  rw [c.right_inv hz] at hs' he
  have recov := (testPullback_recover hs'
    ((hH.contDiffAt (ho.mem_nhds hD.1)).of_le (by simp)) he
      (chartPullback c σ)).self_of_nhds
  change testPullback R η z = chartPullback c σ z
  have eq : testPullback R η z =
      ρ (R z) • testPullback R (testPullback H (chartPullback c σ)) z := by
    unfold testPullback
    rw [heta]
    rfl
  rw [eq, recov]
  by_cases hk : c.symm z ∈ K
  · rw [one (R z) ⟨_, hk, rfl⟩, one_smul]
  have zero : chartPullback c σ z = 0 := by
    unfold chartPullback
    rw [hσ _ hk]
    rfl
  rw [zero, smul_zero]

end MMPCheck.Projective
end
