/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SplittingWeightedComparisonParameters
import RicciFlow.Bamler.Structure.SplittingMixedTimeTransport
import RicciFlow.Bamler.Structure.DistanceExpansionInitialBand
import RicciFlow.Bamler.Structure.SelfsimilarBounds
import RicciFlow.Bamler.Structure.WeightedKernelComparisonScaled

/-! # Weighted comparison from the literal almost-splitting pole data -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Bamler III, `Cl_dnui_dnuj_splitting`, in the unit-radius compact
connected setting. The original three mixed-time transport bounds give
comparison for arbitrary real exponents eta1<eta2<1, including negative
exponents. Only the source weighted pole supplies additional entropy data;
the target pole does not require a selfsimilarity assumption. -/
theorem IsAlmostSelfsimilar.weighted_kernel_comparison_of_source_transport
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T U V δ Y D θ L η₁ η₂ : ℝ} {p q z : M}
    (h : IsAlmostSelfsimilar S K T δ 1 p) (hU : IsAlmostSelfsimilar S K U δ 1 q)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ 1) (hTb : T ≤ b) (hUb : U ≤ b) (hVb : V ≤ b)
    (hθ : θ ∈ Ioc (0 : ℝ) 1) (hη : η₁ < η₂) (hη₂ : η₂ < 1)
    (hTU : T ≤ U) (hTV : T ≤ V)
    (hgapU : U - T ≤ splittingWeightedComparisonGap (Module.finrank ℝ E) η₁ η₂ * θ)
    (hgapV : V - T ≤ splittingWeightedComparisonGap (Module.finrank ℝ E) η₁ η₂ * θ)
    (hsmall : δ ≤ splittingWeightedComparisonThreshold (Module.finrank ℝ E) Y D θ L η₁ η₂)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - 1) T p)
    (hanchorU : -Y ≤ pointedNashEntropy S.base.metric K (U - 1) U q) :
    let hav : a ≤ T - 10 := by
      have hδ10 : δ ≤ 1 / 10 := hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hinv := inv_anti₀ h.epsilon_pos hδ10
      norm_num at hinv
      have hh : a ≤ T - δ⁻¹ := by simpa only [splittingStart, one_pow, mul_one] using ha
      linarith only [hh, hinv]
    let haw : a ≤ T - 1 := hav.trans (by linarith)
    let hwT : T - 1 ≤ T := by linarith
    let hvT : T - 10 ≤ T := by linarith
    (riemannianWassersteinOne (S.base.metric (T - 1))
      (conjugateKernelProbability S.base.metric K hK haw hwT hTb p)
      (conjugateKernelProbability S.base.metric K hK hav hvT hTb p)).toReal ≤ D →
    (riemannianWassersteinOne (S.base.metric (T - 1))
      (conjugateKernelProbability S.base.metric K hK haw (hwT.trans hTU) hUb q)
      (conjugateKernelProbability S.base.metric K hK hav hvT hTb p)).toReal ≤ D →
    (riemannianWassersteinOne (S.base.metric (T - 1))
      (conjugateKernelProbability S.base.metric K hK haw (hwT.trans hTV) hVb z)
      (conjugateKernelProbability S.base.metric K hK hav hvT hTb p)).toReal ≤ D →
    ∀ s ∈ Icc (T - L) (T - θ),
      (conjugateKernelMeasure S.base.metric K U q s).withDensity
        (fun x => ENNReal.ofReal (Real.exp (η₁ * kernelPotential S.base.metric K s U q x))) ≤
      ENNReal.ofReal (splittingWeightedComparisonBound (Module.finrank ℝ E) Y D θ η₁ η₂) •
        (conjugateKernelMeasure S.base.metric K V z s).withDensity
          (fun x => ENNReal.ofReal (Real.exp (η₂ * kernelPotential S.base.metric K s V z x))) := by
  dsimp only
  intro hD0 hDU hDV s hs
  let n := Module.finrank ℝ E
  let κ := splittingWeightedComparisonGap n η₁ η₂
  let σ := κ * θ
  let v := T - σ
  let Cd := distanceExpansionBound n (Y + 1) (2 * D) σ
  let D' := splittingWeightedComparisonTransport n Y D θ η₁ η₂
  let L' := splittingWeightedComparisonTerminal n η₁ η₂
  have hκ := splittingWeightedComparisonGap_spec n η₁ η₂
  have hσ : 0 < σ := mul_pos hκ.1 hθ.1
  have hσ1 : σ ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hθ.2 hκ.1.le
    dsimp only [σ]
    linarith only [hm, hκ.2.1]
  have hσθ : σ ≤ θ := by
    have hm := mul_le_mul_of_nonneg_right hκ.2.1 hθ.1.le
    dsimp only [σ]
    linarith only [hm, hθ.1]
  have hdist : δ ≤ distanceExpansionThreshold n (Y + 1) (2 * D) σ :=
    hsmall.trans (min_le_left _ _)
  have hδσ := hdist.trans (distanceExpansionThreshold_pos_le n (Y + 1) (2 * D) hσ).2
  have hδθ : δ ≤ θ := by linarith only [hδσ, hσθ, hσ]
  have hδ10 : δ ≤ 1 / 10 := hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hinv10 := inv_anti₀ h.epsilon_pos hδ10
  norm_num at hinv10
  have ha' : a ≤ T - δ⁻¹ := by simpa only [splittingStart, one_pow, mul_one] using ha
  have ha10 : a ≤ T - 10 := by linarith only [ha', hinv10]
  have haw : a ≤ T - 1 := ha10.trans (by linarith)
  have hwT : T - 1 ≤ T := by linarith
  have hvT0 : T - 10 ≤ T := by linarith
  have hδL : δ ≤ 1 / (2 + |L|) :=
    hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hinvL : 2 + |L| ≤ δ⁻¹ := by
    simpa only [one_div, inv_inv] using inv_anti₀ h.epsilon_pos hδL
  have hprod : δ * L ≤ 1 := by
    have hb := (le_div_iff₀ (by positivity : 0 < 2 + |L|)).mp hδL
    have hm := mul_le_mul_of_nonneg_left (le_abs_self L) h.epsilon_pos.le
    nlinarith only [hb, hm, h.epsilon_pos]
  have hsδ : s ∈ Icc (splittingStart T δ 1) (splittingEnd T δ 1) := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one]
    constructor <;> linarith only [hinvL, le_abs_self L, hs.1, hs.2, hδθ]
  have has := ha.trans hsδ.1
  obtain ⟨hhalf, hupper, hsv, hvT, hlateU, hsqrt⟩ :=
    splitting_weighted_comparison_time_budgets ⟨hκ.1, hκ.2.1⟩ hθ.1 hgapU hs
  have hlateV := (splitting_weighted_comparison_time_budgets
    ⟨hκ.1, hκ.2.1⟩ hθ.1 hgapV hs).2.2.2.2.1
  have hav : a ≤ v := has.trans hsv.le
  have hσinv : 1 ≤ σ⁻¹ := (one_le_inv₀ hσ).mpr hσ1
  have hanchor' : -(Y + 1) ≤ pointedNashEntropy S.base.metric K (T - 1) T p := by
    linarith only [hanchor]
  have transport (W : ℝ) (x : M) (hTW : T ≤ W) (hWb : W ≤ b)
      (hgap : W - T ≤ σ)
      (hD : (riemannianWassersteinOne (S.base.metric (T - 1))
        (conjugateKernelProbability S.base.metric K hK haw (hwT.trans hTW) hWb x)
        (conjugateKernelProbability S.base.metric K hK ha10 hvT0 hTb p)).toReal ≤ D) :
      (riemannianWassersteinOne (S.base.metric v)
        (conjugateKernelProbability S.base.metric K hK hav hvT.le hTb p)
        (conjugateKernelProbability S.base.metric K hK hav (hvT.le.trans hTW) hWb x)).toReal ≤
          Cd := by
    have hcommon := kernel_common_time_wasserstein_le_of_mixed_time_bounds hK haw ha10 hwT
      hvT0 (hwT.trans hTW) hTb hWb p x hD0 hD
    have hsep : |T - W| ≤ σ⁻¹ * (1 : ℝ) ^ 2 := by
      rw [abs_of_nonpos (sub_nonpos.mpr hTW), one_pow, mul_one]
      linarith only [hgap, hσ1, hσinv]
    have hwσ : T - 1 ∈ Icc (min T W - σ⁻¹ * (1 : ℝ) ^ 2) (min T W) := by
      simp only [min_eq_left hTW, one_pow, mul_one]
      exact ⟨by linarith only [hσinv], hwT⟩
    have hvσ : v ∈ Icc (min T W - σ⁻¹ * (1 : ℝ) ^ 2)
        (min T W - σ * (1 : ℝ) ^ 2) := by
      simp only [min_eq_left hTW, one_pow, mul_one]
      exact ⟨sub_le_sub_left (hσ1.trans hσinv) T, le_rfl⟩
    have hh := h.wassersteinOne_le_from_terminal_band hS hK hg hflow hcarrier ha hTb hWb
      hσ hdist (by simpa only [one_pow] using hanchor') hsep hwσ hvσ x
      (by simpa only [mul_one, two_mul] using hcommon)
    simpa only [mul_one] using hh
  have hWU := transport U q hTU hUb hgapU hDU
  have hWV := transport V z hTV hVb hgapV hDV
  have htriangle := riemannianWassersteinOne_toReal_triangle (S.base.metric v)
    (conjugateKernelProbability S.base.metric K hK hav (hvT.le.trans hTV) hVb z)
    (conjugateKernelProbability S.base.metric K hK hav hvT.le hTb p)
    (conjugateKernelProbability S.base.metric K hK hav (hvT.le.trans hTU) hUb q)
  rw [riemannianWassersteinOne_comm] at hWV
  have hW : (riemannianWassersteinOne (S.base.metric v)
      (conjugateKernelProbability S.base.metric K hK hav (hvT.le.trans hTV) hVb z)
      (conjugateKernelProbability S.base.metric K hK hav (hvT.le.trans hTU) hUb q)).toReal ≤
        D' * Real.sqrt (v - s) := by
    have hh := htriangle.trans (add_le_add hWV hWU)
    have hCd : 0 ≤ Cd := (distanceExpansionBound_pos _ _ _ _).le
    have hm := mul_le_mul_of_nonneg_left hsqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCd)
    have hb : Cd + Cd ≤ D' * Real.sqrt (v - s) := by
      change Cd + Cd ≤ (4 * Cd / Real.sqrt |θ|) * Real.sqrt (v - s)
      rw [abs_of_pos hθ.1]
      calc
        Cd + Cd = 2 * Cd * 1 := by ring
        _ ≤ 2 * Cd * ((2 / Real.sqrt θ) * Real.sqrt (v - s)) := hm
        _ = _ := by ring
    exact hh.trans hb
  have hR (x : M) : -1 / (v - s) ≤ metricScalarAt (S.base.metric s) x := by
    have hh := h.scalar_lower s hsδ x
    simp only [SolutionOn.family_metric, inv_one, one_pow, mul_one] at hh
    have hm := (mul_le_mul_of_nonneg_left hupper h.epsilon_pos.le).trans hprod
    exact ((div_le_iff₀ (sub_pos.mpr hsv)).mpr (by nlinarith only [hm])).trans hh
  have haU : a ≤ splittingStart U δ 1 := ha.trans (sub_le_sub_right hTU _)
  have hsU : s ∈ Icc (splittingStart U δ 1) (splittingEnd U δ 1) := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one]
    constructor
    · linarith only [hs.1, hinvL, le_abs_self L, hgapU, hσ1]
    · linarith only [hs.2, hδθ, hTU]
  have hN := hU.pointedNashEntropy_ge hS hK hg haU hUb
    (fun t ht => hflow ⟨ht.1, ht.2.trans_le hUb⟩)
    (fun t ht => hcarrier ⟨ht.1, ht.2.trans hUb⟩)
    (by simpa only [one_pow, SolutionOn.family_metric] using hanchorU) hsU
  have hNs : -(Y + 1) ≤ pointedNashEntropy S.base.metric K s U q := by
    have hh : -(Y + δ) ≤ pointedNashEntropy S.base.metric K s U q := hN
    linarith only [hh, h.epsilon_lt_one]
  have hh := weighted_kernel_measure_comparison_bound hη hη₂ (-1) (Y + 1) D' L' L'
    hκ.2.2 S hS hK hg hflow hcarrier has hsv (hvT.le.trans hTV) (hvT.le.trans hTU)
    hVb hUb z q hR hlateV hlateU hW (Or.inr hNs)
  simpa only [SolutionOn.family_metric, splittingWeightedComparisonBound, n, D', L'] using hh

end RicciFlow.Bamler.Structure
