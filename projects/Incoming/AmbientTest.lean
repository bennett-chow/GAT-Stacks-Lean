/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted comparison with tests on the singular space.
-/
import CurrentProjection
import RegularRetraction
import TestPullback

/-! # Realizing complementary tests by local ambient forms

In degree 2n−2 we use invariance under J on the n-dimensional
regular chart. In higher ambient dimension the extension is specifically
the holomorphic pullback of that form from the chart. Compact support
on the regular locus gives an open zero neighborhood at every other point.
-/

noncomputable section
open Set Filter IsManifold Manifold
open ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry.DifferentialForm (chartPullback contDiffOn_chartPullback)
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E V Y β : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    [TopologicalSpace Y] [Fintype β] [DecidableEq β] {m : ℕ}

/-- A class of tests on the projective variety. They vanish locally
off the regular locus and, on it, come from smooth forms in ordinary
affine patches. The ambient forms factor through a holomorphic map into
the chart of complex dimension n. -/
def AmbientTest (w : Y → β → ℂ) (p : V → Y) (σ : TestForm E V m) : Prop :=
  (∀ y ∉ range p, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ ∀ x, p x ∈ U → σ.val x = 0) ∧
  ∀ x : V, ∃ b : β, w (p x) b ≠ 0 ∧
    let c := chartAt E x
    let R := fun t => affineRatios b (w (p (c.symm t)))
    let G := {j // j ≠ b} → ℂ
    ∃ (H : G → E) (τ : E → E [⋀^Fin m]→L[ℝ] ℝ) (B : Set G),
      IsOpen B ∧ R (c x) ∈ B ∧ MapsTo H B c.target ∧ ContDiffOn ℂ ω H B ∧
      ContDiffOn ℝ ∞ τ c.target ∧
      (∀ z ∈ c.target, ∀ v : Fin m → E, τ z (fun i => Complex.I • v i) = τ z v) ∧
      ContDiffOn ℝ ∞ (testPullback H τ) B ∧
      testPullback R (testPullback H τ) =ᶠ[𝓝 (c x)] chartPullback c σ.val

variable [FiniteDimensional ℂ E] [T2Space Y] {w : Y → β → ℂ} {p : V → Y}

/-- Invariant test forms on the regular locus have representatives
of this kind without any hypothesis on the singular strata. -/
theorem ambient_test (hw : RatioPatches w) (hn : ∀ y, w y ≠ 0)
    (hg : AnalyticGerms E w p) (σ : TestForm E V m)
    (hσ : jPullback jPullbackSmooth σ.val = σ.val) : AmbientTest w p σ := by
  have hp := analytic_label_continuous hn hg
  constructor
  · intro y hy
    obtain ⟨K, hK, hs⟩ := σ.property
    exact ⟨(p '' K)ᶜ, (hK.image hp).isClosed.isOpen_compl,
      fun h => hy (image_subset_range p K h), fun x hx => hs x fun hk => hx ⟨x, hk, rfl⟩⟩
  intro x
  obtain ⟨b, hb⟩ := Function.ne_iff.mp (hn (p x))
  refine ⟨b, hb, ?_⟩
  intro c R G
  have hx : x ∈ c.source := mem_chart_source E x
  have hc : c ∈ maximalAtlas 𝓘(ℂ, E) ∞ V := IsManifold.chart_mem_maximalAtlas x
  obtain ⟨hR, H, hi, B, ho, hm, hmap, hH, _⟩ := affine_ratio_retraction hw hp hg x b hb
  have ht : ContDiffOn ℝ ∞ (chartPullback c σ.val) c.target :=
    contDiffOn_chartPullback c
      (contMDiffOn_symm_of_mem_maximalAtlas (ComplexManifold.maximalAtlas_real hc)) σ.val
  refine ⟨H, chartPullback c σ.val, B, ho, hm, hmap, hH, ht, ?_, ?_, ?_⟩
  · intro z hz v
    have h := chartPullback_jPullback jPullbackSmooth hc σ.val hz
    rw [hσ] at h
    exact congrArg (fun a : E [⋀^Fin m]→L[ℝ] ℝ => a v) h.symm
  · intro y hy
    exact (testPullback_smooth ((hH.contDiffAt (ho.mem_nhds hy)).of_le (by simp))
      (ht.contDiffAt (c.open_target.mem_nhds (hmap hy)))).contDiffWithinAt
  exact testPullback_recover (hR.of_le (by simp))
    ((hH.contDiffAt (ho.mem_nhds hm)).of_le (by simp)) hi _

end MMPCheck.Projective
end
