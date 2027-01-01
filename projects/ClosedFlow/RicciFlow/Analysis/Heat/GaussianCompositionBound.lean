/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.GaussianLocalJets
import RicciFlow.Analysis.Calculus.UniformCompositionJets

/-!
# Uniform Gaussian operator bounds from actual finite input jets

The multiplier and coordinate map are fixed before the scalar input. Compactness
bounds their actual jets, finite composition and product rules preserve the input
order, and Gaussian mass bounds the differentiated integral on its fixed compact
integration set. No rescaling, output estimate or extra input derivative is assumed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set MeasureTheory
open scoped ContDiff Topology
namespace DifferentialGeometry.Analysis
variable {P V E F : Type*} [TopologicalSpace P] [CompactSpace P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Fixed finite-jet geometric data on a compact parameter/integration product
give one Gaussian operator constant before every Cm scalar input. The output
has exactly the same finite spatial regularity, uniformly over all positive gaps. -/
theorem exists_uniform_gaussian_mul_comp_jet_bound
    (m : ℕ) {U : Set E} (hU : IsOpen U) {W : Set F} (hW : IsOpen W)
    {L : Set V} (hL : IsCompact L)
    (A : P → E → V → ℝ) (Y : P → E → V → F)
    (hA : ∀ p v, v ∈ L → ContDiffOn ℝ m (fun x => A p x v) U)
    (hY : ∀ p v, v ∈ L → ContDiffOn ℝ m (fun x => Y p x v) U)
    (hYW : ∀ p v, v ∈ L → MapsTo (fun x => Y p x v) U W)
    (hAj : ∀ q ≤ m, ContinuousOn
      (fun z : (P × V) × E => iteratedFDeriv ℝ q (fun x => A z.1.1 x z.1.2) z.2)
      ((univ ×ˢ L) ×ˢ U))
    (hYj : ∀ q ≤ m, ContinuousOn
      (fun z : (P × V) × E => iteratedFDeriv ℝ q (fun x => Y z.1.1 x z.1.2) z.2)
      ((univ ×ˢ L) ×ˢ U))
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : F → ℝ, ContDiffOn ℝ m φ W →
      (∀ h : ℝ, 0 < h → ∀ p : P,
        ContDiffOn ℝ m (fun x => gaussianSpatialAverage h
          (L.indicator (fun v => A p x v * φ (Y p x v)))) U) ∧
      ∀ B : ℝ, 0 ≤ B →
        (∀ y ∈ (fun z : (P × V) × E => Y z.1.1 z.2 z.1.2) '' ((univ ×ˢ L) ×ˢ K),
          ∀ q : ℕ, q ≤ m → ‖iteratedFDeriv ℝ q φ y‖ ≤ B) →
        ∀ h : ℝ, 0 < h → ∀ p x, x ∈ K → ∀ q : ℕ, q ≤ m →
          ‖iteratedFDeriv ℝ q (fun x => gaussianSpatialAverage h
            (L.indicator (fun v => A p x v * φ (Y p x v)))) x‖ ≤ C * B := by
  let : CompactSpace L := isCompact_iff_compactSpace.mp hL
  let A' (z : P × L) (x : E) := A z.1 x z.2
  let Y' (z : P × L) (x : E) := Y z.1 x z.2
  have hA' (z : P × L) : ContDiffOn ℝ m (A' z) U := hA z.1 z.2 z.2.property
  have hY' (z : P × L) : ContDiffOn ℝ m (Y' z) U := hY z.1 z.2 z.2.property
  have hYW' (z : P × L) : MapsTo (Y' z) U W := hYW z.1 z.2 z.2.property
  have hmap : Continuous (fun z : (P × L) × E => ((z.1.1, (z.1.2 : V)), z.2)) := by
    fun_prop
  have hAj' (q : ℕ) (hq : q ≤ m) : ContinuousOn
      (fun z : (P × L) × E => iteratedFDeriv ℝ q (A' z.1) z.2) (univ ×ˢ U) :=
    (hAj q hq).comp hmap.continuousOn
      (fun z hz => ⟨⟨mem_univ _, z.1.2.property⟩, hz.2⟩)
  have hYj' (q : ℕ) (hq : q ≤ m) : ContinuousOn
      (fun z : (P × L) × E => iteratedFDeriv ℝ q (Y' z.1) z.2) (univ ×ˢ U) :=
    (hYj q hq).comp hmap.continuousOn
      (fun z hz => ⟨⟨mem_univ _, z.1.2.property⟩, hz.2⟩)
  obtain ⟨C, hC, hb⟩ := exists_uniform_mul_comp_jet_bound m hU hW A' Y'
    hA' hY' hYW' hAj' hYj' hK hKU
  refine ⟨C, hC, ?_⟩
  intro φ hφ
  have hf (p : P) (v : V) (hv : v ∈ L) :
      ContDiffOn ℝ m (fun x => A p x v * φ (Y p x v)) U :=
    (hA p v hv).mul (hφ.comp (hY p v hv) (hYW p v hv))
  have hj (p : P) (q : ℕ) (hq : q ≤ m) : ContinuousOn
      (fun z : E × V => iteratedFDeriv ℝ q (fun x => A p x z.2 * φ (Y p x z.2)) z.1)
      (U ×ˢ L) := by
    have hc := continuousOn_iteratedFDeriv_mul_comp_of_le m hU hW A' Y'
      hA' hY' hYW' hAj' hYj' hφ hq
    rw [continuousOn_iff_continuous_domRestrict]
    have hm : Continuous (fun z : U ×ˢ L => ((p, (⟨z.val.2, z.property.2⟩ : L)), z.val.1)) := by
      fun_prop
    exact hc.comp_continuous hm (fun z => ⟨mem_univ _, z.property.1⟩)
  constructor
  · intro h hh p
    exact (gaussianSpatialAverage_indicator_contDiffOn_and_jets hL hU
      (fun x v => A p x v * φ (Y p x v)) (hf p) (hj p) hh).1
  · intro B hB hBj h hh p x hx q hq
    have hinput : ∀ y ∈ (fun z : (P × L) × E => Y' z.1 z.2) '' (univ ×ˢ K),
        ∀ j : ℕ, j ≤ m → ‖iteratedFDeriv ℝ j φ y‖ ≤ B := by
      intro y hy j hj
      obtain ⟨z, hz, rfl⟩ := hy
      exact hBj _ ⟨((z.1.1, (z.1.2 : V)), z.2),
        ⟨⟨mem_univ _, z.1.2.property⟩, hz.2⟩, rfl⟩ j hj
    exact norm_gaussianSpatialAverage_indicator_jet_le hL hU
      (fun x v => A p x v * φ (Y p x v)) (hf p) (hj p) hh hq (hKU hx)
      (mul_nonneg hC hB) (fun v hv => hb φ hφ B hB hinput (p, ⟨v, hv⟩) x hx q hq)

end DifferentialGeometry.Analysis
