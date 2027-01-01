/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.GaussianAnnularJets
import RicciFlow.Analysis.Heat.Parametrix.GaussianDecay
import RicciFlow.Analysis.Calculus.UniformCompositionJets

/-!
# Uniform annular Gaussian operator bounds of any prescribed time order

Actual vanishing on an inner fiber ball is differentiated by locality. The
resulting exponential factor absorbs every real prefactor power on a bounded
time horizon. The operator constant precedes the finite-regularity input, and
no derivative above the requested spatial order is needed.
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

/-- Fixed actual geometry and an inner zero region give a same-order Gaussian
operator bound with any prescribed real time power. The constant is chosen
before the input function, and inverse prefactor powers are allowed. -/
theorem exists_uniform_annular_gaussian_mul_comp_jet_bound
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
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hzero : ∀ p x, x ∈ U → ∀ v ∈ L, ‖v‖ < ρ → A p x v = 0)
    (a b H : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : F → ℝ, ContDiffOn ℝ m φ W →
      (∀ h : ℝ, 0 < h → ∀ p : P,
        ContDiffOn ℝ m (fun x => h ^ a * gaussianSpatialAverage h
          (L.indicator (fun v => A p x v * φ (Y p x v)))) U) ∧
      ∀ B : ℝ, 0 ≤ B →
        (∀ y ∈ (fun z : (P × V) × E => Y z.1.1 z.2 z.1.2) '' ((univ ×ˢ L) ×ˢ K),
          ∀ q : ℕ, q ≤ m → ‖iteratedFDeriv ℝ q φ y‖ ≤ B) →
        ∀ h : ℝ, 0 < h → h ≤ H → ∀ p x, x ∈ K → ∀ q : ℕ, q ≤ m →
          ‖iteratedFDeriv ℝ q (fun x => h ^ a * gaussianSpatialAverage h
            (L.indicator (fun v => A p x v * φ (Y p x v)))) x‖ ≤ C * B * h ^ b := by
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
  obtain ⟨D, hD, hdecay⟩ := HeatParametrix.exists_rpow_mul_exp_neg_div_le
    (c := ρ ^ 2 / 8) (by positivity) a b H
  let cDim : ℝ := (2 : ℝ) ^ ((Module.finrank ℝ V : ℝ) / 2)
  have hd : 0 ≤ cDim := (Real.rpow_pos_of_pos (by norm_num) _).le
  refine ⟨cDim * C * D, by positivity, ?_⟩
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
    exact contDiffOn_const.mul
      (gaussianSpatialAverage_indicator_contDiffOn_and_jets hL hU
        (fun x v => A p x v * φ (Y p x v)) (hf p) (hj p) hh).1
  · intro B hB hBj h hh hH p x hx q hq
    have hinput : ∀ y ∈ (fun z : (P × L) × E => Y' z.1 z.2) '' (univ ×ˢ K),
        ∀ j : ℕ, j ≤ m → ‖iteratedFDeriv ℝ j φ y‖ ≤ B := by
      intro y hy j hj
      obtain ⟨z, hz, rfl⟩ := hy
      exact hBj _ ⟨((z.1.1, (z.1.2 : V)), z.2),
        ⟨⟨mem_univ _, z.1.2.property⟩, hz.2⟩, rfl⟩ j hj
    have hprod : ∀ v ∈ L,
        ‖iteratedFDeriv ℝ q (fun y => A p y v * φ (Y p y v)) x‖ ≤ C * B :=
      fun v hv => hb φ hφ B hB hinput (p, ⟨v, hv⟩) x hx q hq
    have hz : ∀ y ∈ U, ∀ v ∈ L, ‖v‖ < ρ → A p y v * φ (Y p y v) = 0 := by
      intro y hy v hv hr
      rw [hzero p y hy v hv hr, zero_mul]
    have he := norm_gaussianSpatialAverage_indicator_jet_le_of_inner_zero hL hU
      (fun y v => A p y v * φ (Y p y v)) (hf p) (hj p) hρ.le hz hh hq (hKU hx)
      (mul_nonneg hC hB) hprod
    have hc := (gaussianSpatialAverage_indicator_contDiffOn_and_jets hL hU
      (fun y v => A p y v * φ (Y p y v)) (hf p) (hj p) hh).1
    change ‖iteratedFDeriv ℝ q (fun y => h ^ a • gaussianSpatialAverage h
      (L.indicator (fun v => A p y v * φ (Y p y v)))) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply'
      ((hc.contDiffAt (hU.mem_nhds (hKU hx))).of_le (by exact_mod_cast hq)),
      norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hh _)]
    have hphase : -ρ ^ 2 / (8 * h) = -(ρ ^ 2 / 8) / h := by ring
    calc
      _ ≤ h ^ a * (cDim * Real.exp (-ρ ^ 2 / (8 * h)) * (C * B)) :=
        mul_le_mul_of_nonneg_left he (Real.rpow_pos_of_pos hh _).le
      _ = (cDim * C * B) * (h ^ a * Real.exp (-(ρ ^ 2 / 8) / h)) := by
        rw [hphase]
        ring
      _ ≤ (cDim * C * B) * (D * h ^ b) :=
        mul_le_mul_of_nonneg_left (hdecay h hh hH) (by positivity)
      _ = (cDim * C * D) * B * h ^ b := by ring

end DifferentialGeometry.Analysis
