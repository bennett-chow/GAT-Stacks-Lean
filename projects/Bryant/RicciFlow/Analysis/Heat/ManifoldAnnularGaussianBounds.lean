/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.GaussianAnnularJets
import RicciFlow.Analysis.Heat.Parametrix.GaussianDecay
import RicciFlow.Geometry.Manifold.CompositionJetBounds

/-!
# Annular Gaussian estimates with actual manifold inputs

Actual jointly finite-smooth geometry supplies all coordinate jets. A compact
image in one actual chart is covered by the chosen finite input cores. The
resulting Gaussian operator constant is selected before the manifold input and
uses precisely its derivatives through the stated finite order.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.Analysis
variable {P X V E H M : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- The same finite preferred-chart input bound controls actual annular
Gaussian operators with any real gap prefactor and any requested algebraic
order, on bounded positive gaps. The constant precedes the manifold input. -/
theorem exists_uniform_annular_gaussian_manifold_input_jet_bound
    (m : ℕ) {A : Set P} {U : Set X} {W : Set V}
    (hA : IsOpen A) (hU : IsOpen U) (hW : IsOpen W)
    {C : Set P} (hC : IsCompact C) (hCA : C ⊆ A)
    {K : Set X} (hK : IsCompact K) (hKU : K ⊆ U)
    {L : Set V} (hL : IsCompact L) (hLW : L ⊆ W)
    (a : P × (X × V) → ℝ) (Y : P × (X × V) → M)
    (ha : ContDiffOn ℝ m a (A ×ˢ (U ×ˢ W)))
    (hY : ContMDiffOn 𝓘(ℝ, P × (X × V)) I m Y (A ×ˢ (U ×ˢ W)))
    (b : M) (hYb : MapsTo Y (A ×ˢ (U ×ˢ W)) (extChartAt I b).source)
    {ι : Type*} [Finite ι] (centers : ι → M) (cores : ι → Set E)
    (hcores : ∀ i, IsCompact (cores i))
    (hcoreTargets : ∀ i, cores i ⊆ (extChartAt I (centers i)).target)
    (hcover : ∀ p ∈ C, ∀ x ∈ K, ∀ v ∈ L,
      ∃ i, Y (p, x, v) ∈ (extChartAt I (centers i)).symm '' cores i)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hzero : ∀ p ∈ C, ∀ x ∈ U, ∀ v ∈ L, ‖v‖ < ρ → a (p, x, v) = 0)
    (α β H₀ : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) m φ →
      (∀ h : ℝ, 0 < h → ∀ p ∈ C,
        ContDiffOn ℝ m (fun x => h ^ α * gaussianSpatialAverage h
          (L.indicator (fun v => a (p, x, v) * φ (Y (p, x, v))))) U) ∧
      ∀ B : ℝ, 0 ≤ B →
        (∀ i, ∀ y ∈ cores i, ∀ q : ℕ, q ≤ m →
          ‖iteratedFDeriv ℝ q (φ ∘ (extChartAt I (centers i)).symm) y‖ ≤ B) →
        ∀ h : ℝ, 0 < h → h ≤ H₀ → ∀ p ∈ C, ∀ x ∈ K, ∀ q : ℕ, q ≤ m →
          ‖iteratedFDeriv ℝ q (fun x => h ^ α * gaussianSpatialAverage h
            (L.indicator (fun v => a (p, x, v) * φ (Y (p, x, v))))) x‖ ≤ D * B * h ^ β := by
  obtain ⟨D, hD, hprod⟩ := ChartedSpace.exists_uniform_manifold_mul_comp_jet_bound
    m hA hU hW hC hCA hK hKU hL hLW a Y ha hY b hYb centers cores hcores hcoreTargets hcover
  obtain ⟨D₀, hD₀, hdecay⟩ := HeatParametrix.exists_rpow_mul_exp_neg_div_le
    (c := ρ ^ 2 / 8) (by positivity) α β H₀
  let cDim : ℝ := (2 : ℝ) ^ ((Module.finrank ℝ V : ℝ) / 2)
  have hd : 0 ≤ cDim := (Real.rpow_pos_of_pos (by norm_num) _).le
  refine ⟨cDim * D * D₀, by positivity, ?_⟩
  intro φ hφ
  obtain ⟨hf, hbound⟩ := hprod φ hφ
  have hs (p : P) (hp : p ∈ C) (v : V) (hv : v ∈ L) :
      ContDiffOn ℝ m (fun x => a (p, x, v) * φ (Y (p, x, v))) U :=
    contDiffOn_middle_slice hf (hCA hp) (hLW hv)
  have hj (p : P) (hp : p ∈ C) (q : ℕ) (hq : q ≤ m) : ContinuousOn
      (fun z : X × V => iteratedFDeriv ℝ q (fun x => a (p, x, z.2) * φ (Y (p, x, z.2))) z.1)
      (U ×ˢ L) :=
    (continuousOn_iteratedFDeriv_middle hA hU hW hf hq).comp
      ((continuous_const.prodMk continuous_snd).prodMk continuous_fst).continuousOn
      (fun _ hz => ⟨⟨hCA hp, hLW hz.2⟩, hz.1⟩)
  constructor
  · intro h hh p hp
    exact contDiffOn_const.mul
      (gaussianSpatialAverage_indicator_contDiffOn_and_jets hL hU
        (fun x v => a (p, x, v) * φ (Y (p, x, v))) (hs p hp) (hj p hp) hh).1
  · intro B hB hinput h hh hH p hp x hx q hq
    have hz : ∀ y ∈ U, ∀ v ∈ L, ‖v‖ < ρ → a (p, y, v) * φ (Y (p, y, v)) = 0 := by
      intro y hy v hv hr
      rw [hzero p hp y hy v hv hr, zero_mul]
    have he := norm_gaussianSpatialAverage_indicator_jet_le_of_inner_zero hL hU
      (fun y v => a (p, y, v) * φ (Y (p, y, v))) (hs p hp) (hj p hp) hρ.le hz hh hq
      (hKU hx) (mul_nonneg hD hB) (fun v hv => hbound B hB hinput p hp x hx v hv q hq)
    have hc := (gaussianSpatialAverage_indicator_contDiffOn_and_jets hL hU
      (fun y v => a (p, y, v) * φ (Y (p, y, v))) (hs p hp) (hj p hp) hh).1
    change ‖iteratedFDeriv ℝ q (fun y => h ^ α • gaussianSpatialAverage h
      (L.indicator (fun v => a (p, y, v) * φ (Y (p, y, v))))) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply'
      ((hc.contDiffAt (hU.mem_nhds (hKU hx))).of_le (by exact_mod_cast hq)),
      norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hh _)]
    have hphase : -ρ ^ 2 / (8 * h) = -(ρ ^ 2 / 8) / h := by ring
    calc
      _ ≤ h ^ α * (cDim * Real.exp (-ρ ^ 2 / (8 * h)) * (D * B)) :=
        mul_le_mul_of_nonneg_left he (Real.rpow_pos_of_pos hh _).le
      _ = (cDim * D * B) * (h ^ α * Real.exp (-(ρ ^ 2 / 8) / h)) := by
        rw [hphase]
        ring
      _ ≤ (cDim * D * B) * (D₀ * h ^ β) :=
        mul_le_mul_of_nonneg_left (hdecay h hh hH) (by positivity)
      _ = (cDim * D * D₀) * B * h ^ β := by ring

end DifferentialGeometry.Analysis
