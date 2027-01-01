import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth manifolds without boundary

Foundations of Riemannian Geometry.
Mathlib c55e6e786f49471c72fbddbec5415808896aec1e, Lean 4.35.0-rc3.
The local chart tests do not require either global topological hypothesis.
-/

open Set
open scoped Manifold ContDiff

namespace SmoothCharts

#check OpenPartialHomeomorph
#check ChartedSpace
#check T2Space
#check SecondCountableTopology
#check IsManifold

variable {M : Type*} [TopologicalSpace M]

section
variable {H : Type*} [TopologicalSpace H]

theorem transition_domain (e f : OpenPartialHomeomorph M H) :
    (e.symm.trans f).source = e '' (e.source ∩ f.source) ∧
    IsOpen (e '' (e.source ∩ f.source)) := by
  have h : (e.symm.trans f).source = e '' (e.source ∩ f.source) :=
    e.symm.trans_source'' f
  exact ⟨h, h ▸ (e.symm.trans f).open_source⟩

theorem open_iff_chart_images (H : Type*) [TopologicalSpace H]
    [ChartedSpace H M] (A : Set M) :
    IsOpen A ↔ ∀ e ∈ atlas H M, IsOpen (e '' (e.source ∩ A)) := by
  constructor
  · intro h e _
    exact e.isOpen_image_source_inter h
  · intro h
    apply (ChartedSpace.isOpen_iff H A).mpr
    exact fun p => h _ (chart_mem_atlas H p)

end

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

section
variable {n : ℕ} [ChartedSpace (Model n) M]

theorem smooth_iff_transitions :
    IsManifold 𝓘(ℝ, Model n) ∞ M ↔
    ∀ e ∈ atlas (Model n) M, ∀ f ∈ atlas (Model n) M,
      ContDiffOn ℝ ∞ (e.symm.trans f) (e.symm.trans f).source := by
  constructor
  · intro h e he f hf
    have hfwd := ((contDiffGroupoid ∞ 𝓘(ℝ, Model n)).compatible he hf).1
    change ContDiffOn ℝ ∞ (id ∘ (e.symm.trans f) ∘ id)
      (id ⁻¹' (e.symm.trans f).source ∩ range id) at hfwd
    simpa using hfwd
  · intro h
    apply isManifold_of_contDiffOn
    intro e f he hf
    simpa using h e he f hf

theorem maximal_charts_compatible
    {e f : OpenPartialHomeomorph M (Model n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Model n) ∞ M)
    (hf : f ∈ IsManifold.maximalAtlas 𝓘(ℝ, Model n) ∞ M) :
    e.symm.trans f ∈ contDiffGroupoid ∞ 𝓘(ℝ, Model n) :=
  IsManifold.compatible_of_mem_maximalAtlas he hf

end

-- The change of parameter in our two circle charts is its own inverse.
theorem reciprocal_on_overlap :
    ContDiffOn ℝ ∞ (fun t : ℝ => t⁻¹) ({0}ᶜ : Set ℝ) ∧
    ∀ t : ℝ, t ≠ 0 → t⁻¹ ≠ 0 ∧ (t⁻¹)⁻¹ = t :=
  ⟨contDiffOn_inv ℝ, fun t ht => ⟨inv_ne_zero ht, inv_inv t⟩⟩

end SmoothCharts
