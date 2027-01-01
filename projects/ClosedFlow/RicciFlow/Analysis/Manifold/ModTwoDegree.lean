/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Topology.Manifold.Sard
import DifferentialGeometry.Topology.Manifold.Coincidences

/-! # Even fibres of smooth maps from closed manifolds to vector spaces

Let `M` be a closed smooth manifold modelled on `E` and `φ : M → F` smooth, with
`dim E = dim F`. Then almost every value of `φ` has a finite fibre of even
cardinality (Milnor, *Topology from the differentiable viewpoint*, §§3–4).

* `ContMDiff.measure_criticalValues_eq_zero`: Sard in equal dimensions, from
  `ContMDiff.sard_of_isCompact`.
* `ContMDiff.finite_preimage_of_isRegularValue`: the fibre over a regular value
  is finite (each point is isolated by the derivative, and the fibre is compact).
* `ModTwoDegreeConstantStatement` (child, posited): the parity of the fibre
  count is the same at all regular values — the mod-2 degree is well defined.
* `ContMDiff.ae_finite_even_preimage_of_modTwoDegree`: the conclusion, using a
  value outside the compact image, where the count is `0`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
universe u uE uF

namespace RicciFlow.Analysis.Manifold

/-- **Child (the mod-2 degree is well defined).** For a smooth map `φ : M → F`
from a closed manifold modelled on `E`, `dim E = dim F`, the parity of
`#φ⁻¹{v}` is the same for all regular values `v` (values at every preimage of
which `mfderiv φ` is surjective; values outside the image are regular).
Source of truth: Milnor, *Topology from the differentiable viewpoint*, §4:
the fibre count mod 2 is unchanged under smooth homotopy (the compact
1-manifold `Φ⁻¹(y) ⊂ M × [0,1]` has an even number of boundary points), and the
homogeneity lemma moves one regular value to another by a diffeomorphism of the
connected target isotopic to the identity. Here `T2Space M` is essential. -/
def ModTwoDegreeConstantStatement : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : Type uF) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (M : Type u) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M],
    Module.finrank ℝ E = Module.finrank ℝ F → ∀ φ : M → F,
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ φ → ∀ v w : F,
    (∀ x, φ x = v → Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ x)) →
    (∀ x, φ x = w → Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ x)) →
    (Even (φ ⁻¹' {v}).ncard ↔ Even (φ ⁻¹' {w}).ncard)

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]

/-- Sard's theorem on a compact manifold: the critical values have Haar measure
zero. -/
theorem _root_.ContMDiff.measure_criticalValues_eq_zero [MeasurableSpace F] [BorelSpace F]
    {φ : M → F} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ φ) (μ : Measure F) [μ.IsAddHaarMeasure] :
    μ (φ '' {x | ¬ Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ x)}) = 0 := by
  simpa using hφ.sard_of_isCompact isCompact_univ μ

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The fibre of a smooth map over a regular value is finite (equal dimensions,
compact source). -/
theorem _root_.ContMDiff.finite_preimage_of_isRegularValue
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {φ : M → F} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ φ) {v : F}
    (hreg : ∀ x, φ x = v → Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ x)) :
    (φ ⁻¹' {v}).Finite := by
  have hmd : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, F) φ := hφ.mdifferentiable (by simp)
  have h := DifferentialGeometry.Topology.finite_coincidences_of_mfderivWithin_sub_surjective
    (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, F)) hdim (f := φ) (g := fun _ => v) (K := univ)
    isCompact_univ hmd.mdifferentiableOn mdifferentiableOn_const (by
      intro x _ hx
      have h0 : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, F) (fun _ : M => v) univ x = 0 := by
        rw [mfderivWithin_univ, mfderiv_const]
      have h1 : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, F) φ univ x = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ x := by
        rw [mfderivWithin_univ]
      dsimp only
      rw [h1, h0]
      intro y
      obtain ⟨z, hz⟩ := hreg x hx y
      exact ⟨z, (sub_zero (G := F) _).trans hz⟩)
  have hset : φ ⁻¹' {v} = {x | x ∈ univ ∧ φ x = v} := by
    ext x
    simp
  rw [hset]
  exact h

/-- **Even fibres.** Over a posited mod-2 degree, a smooth map from a closed
manifold to an equidimensional nonzero vector space has, at almost every value,
a finite fibre of even cardinality. -/
theorem _root_.ContMDiff.ae_finite_even_preimage_of_modTwoDegree
    (hdeg : ModTwoDegreeConstantStatement.{u, uE, uF}) [T2Space M]
    [Nontrivial F] [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {φ : M → F} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ φ) :
    ∀ᵐ v ∂μ, (φ ⁻¹' {v}).Finite ∧ Even (φ ⁻¹' {v}).ncard := by
  obtain ⟨w, hw⟩ : ∃ w, w ∉ range φ :=
    (ne_univ_iff_exists_notMem _).mp (isCompact_range hφ.continuous).ne_univ
  have hwreg : ∀ x, φ x = w → Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ x) :=
    fun x hx => absurd ⟨x, hx⟩ hw
  have hw0 : φ ⁻¹' {w} = ∅ := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
    exact fun hx => hw ⟨x, hx⟩
  have hnull := hφ.measure_criticalValues_eq_zero μ
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with v hv
  have hreg : ∀ x, φ x = v → Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ x) := by
    intro x hx
    by_contra hc
    exact hv ⟨x, hc, hx⟩
  refine ⟨hφ.finite_preimage_of_isRegularValue hdim hreg, ?_⟩
  rw [hdeg E F M hdim φ hφ v w hreg hwreg, hw0, ncard_empty]
  exact ⟨0, rfl⟩

end RicciFlow.Analysis.Manifold
