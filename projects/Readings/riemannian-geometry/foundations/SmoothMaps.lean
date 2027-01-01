import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Smooth functions, smooth maps and diffeomorphisms

Foundations of Riemannian Geometry, following Hicks, §1.2.
Mathlib c55e6e786f49471c72fbddbec5415808896aec1e, Lean 4.35.0-rc3.
Use open sets for the book's local tests. The chart equivalences below also
work with Mathlib's within-set notion on arbitrary subsets.
-/

open Set
open scoped Manifold ContDiff

namespace SmoothMaps

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n d : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
variable [ChartedSpace (Model n) M] [ChartedSpace (Model d) N]
local notation "Iₘ" => 𝓘(ℝ, Model n)
local notation "Iₙ" => 𝓘(ℝ, Model d)

#check ContMDiffOn
#check ContMDiff
#check Diffeomorph

theorem real_in_chart {u : M → ℝ} {W : Set M}
    {e : OpenPartialHomeomorph M (Model n)}
    (he : e ∈ IsManifold.maximalAtlas Iₘ ∞ M) (hW : W ⊆ e.source) :
    ContMDiffOn Iₘ 𝓘(ℝ) ∞ u W ↔ ContDiffOn ℝ ∞ (u ∘ e.symm) (e '' W) := by
  rw [contMDiffOn_iff_source_of_mem_maximalAtlas he hW,
      contMDiffOn_iff_contDiffOn]
  rfl

theorem in_chart_pair {F : M → N} {W : Set M}
    {e : OpenPartialHomeomorph M (Model n)}
    {f : OpenPartialHomeomorph N (Model d)}
    (he : e ∈ IsManifold.maximalAtlas Iₘ ∞ M)
    (hf : f ∈ IsManifold.maximalAtlas Iₙ ∞ N)
    (hW : W ⊆ e.source) (hF : MapsTo F W f.source) :
    ContMDiffOn Iₘ Iₙ ∞ F W ↔
      ContDiffOn ℝ ∞ (f ∘ F ∘ e.symm) (e '' W) :=
  contMDiffOn_iff_of_mem_maximalAtlas' he hf hW hF

theorem change_both_charts {F : M → N} {W : Set M}
    {e e' : OpenPartialHomeomorph M (Model n)}
    {f f' : OpenPartialHomeomorph N (Model d)}
    (he : e ∈ IsManifold.maximalAtlas Iₘ ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas Iₘ ∞ M)
    (hf : f ∈ IsManifold.maximalAtlas Iₙ ∞ N)
    (hf' : f' ∈ IsManifold.maximalAtlas Iₙ ∞ N)
    (hW : W ⊆ e.source ∩ e'.source)
    (hF : MapsTo F W (f.source ∩ f'.source)) :
    ContDiffOn ℝ ∞ (f ∘ F ∘ e.symm) (e '' W) ↔
    ContDiffOn ℝ ∞ (f' ∘ F ∘ e'.symm) (e' '' W) := by
  have h := in_chart_pair he hf (hW.trans inter_subset_left)
    (hF.mono_right inter_subset_left)
  have h' := in_chart_pair he' hf' (hW.trans inter_subset_right)
    (hF.mono_right inter_subset_right)
  exact h.symm.trans h'

theorem smooth_on_open_iff_locally {F : M → N} {A : Set M} (hA : IsOpen A) :
    ContMDiffOn Iₘ Iₙ ∞ F A ↔
      ∀ p ∈ A, ∃ W ⊆ A, IsOpen W ∧ p ∈ W ∧ ContMDiffOn Iₘ Iₙ ∞ F W := by
  constructor
  · exact fun h p hp => ⟨A, Subset.rfl, hA, hp, h⟩
  · intro h
    apply contMDiffOn_of_locally_contMDiffOn
    intro p hp
    obtain ⟨W, _, hW, hpW, hs⟩ := h p hp
    exact ⟨W, hW, hpW, hs.mono inter_subset_right⟩

theorem hicks_scalar_test [IsManifold Iₘ ∞ M] [IsManifold Iₙ ∞ N]
    {F : M → N} {A : Set M} :
    ContMDiffOn Iₘ Iₙ ∞ F A ↔
      ContinuousOn F A ∧ ∀ B : Set N, IsOpen B → ∀ g : N → ℝ,
        ContMDiffOn Iₙ 𝓘(ℝ) ∞ g B →
        ContMDiffOn Iₘ 𝓘(ℝ) ∞ (g ∘ F) (A ∩ F ⁻¹' B) := by
  constructor
  · exact fun h => ⟨h.continuousOn, fun B _ g hg => hg.comp' h⟩
  · rintro ⟨hc, test⟩
    apply contMDiffOn_iff_target.mpr
    refine ⟨hc, fun y => ?_⟩
    let c := extChartAt Iₙ y
    let L := EuclideanSpace.equiv (Fin d) ℝ
    have hcL : ContMDiffOn Iₙ 𝓘(ℝ, Fin d → ℝ) ∞ (L ∘ c) c.source := by
      apply L.contDiff.contMDiff.comp_contMDiffOn
      simpa [c] using (contMDiffOn_extChartAt (I := Iₙ) (n := ∞) (x := y))
    have hvec : ContMDiffOn Iₘ 𝓘(ℝ, Fin d → ℝ) ∞
        (L ∘ c ∘ F) (A ∩ F ⁻¹' c.source) := by
      apply contMDiffOn_pi_space.mpr
      intro i
      exact test c.source (by simp [c, (chartAt (Model d) y).open_source])
        (fun q => L (c q) i) (contMDiffOn_pi_space.mp hcL i)
    exact (L.symm.contDiff.contMDiff.comp_contMDiffOn hvec).congr
      (fun p _ => (L.symm_apply_apply (c (F p))).symm)

theorem diffeomorph_iff (e : M ≃ N) :
    (∃ D : Diffeomorph Iₘ Iₙ M N ∞, D.toEquiv = e) ↔
      ContMDiff Iₘ Iₙ ∞ e ∧ ContMDiff Iₙ Iₘ ∞ e.symm := by
  constructor
  · rintro ⟨D, rfl⟩
    exact ⟨D.contMDiff, D.symm.contMDiff⟩
  · rintro ⟨h, h'⟩
    exact ⟨⟨e, h, h'⟩, rfl⟩

end SmoothMaps
