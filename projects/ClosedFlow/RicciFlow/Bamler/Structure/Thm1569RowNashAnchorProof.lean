/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569SelfsimilarConstantProof
import RicciFlow.Bamler.Entropy.NashDoubling

/-! # Theorem 15.69: the uniform floor for the row Nash entropies at scale `r²`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 15.69
(`Thm_limit_from_selfsimilar`, l.5581), first paragraph of the proof (l.5607), with the
converse of `Prop_NN_almost_constant_selfsimilar` (l.2337–2352).

`thm1569RowNashAnchor` proves `Thm1569RowNashAnchorStatement`
(`Thm1569SelfsimilarConstantProof.lean`). The floor holds on every row, not only eventually:

* `r² ≤ 1`: `LimitRow.entropy` gives `𝒩ᵢ(1) ≥ -Y`, and scale monotonicity
  (`pointedNashEntropy_antitoneOn_scale`, kernel on `[Tᵢ - tolᵢ⁻¹, Tᵢ]`, `tolᵢ⁻¹ ≥ 1`) gives
  `𝒩ᵢ(r²) ≥ 𝒩ᵢ(1)`.
* `1 ≤ r²`: on the selfsimilarity window `[Tᵢ - εᵢ⁻¹ r², Tᵢ]` (length `≥ r²` as
  `εᵢ < 1`) the time `Tᵢ - r²` lies in the band `[Tᵢ - εᵢ⁻¹ r², Tᵢ - εᵢ r²]`, so
  `IsAlmostSelfsimilar.scalar_lower` gives `R ≥ -εᵢ r⁻² ≥ -r⁻²` there. The two-scale
  comparison (`pointedNashEntropy_two_scale`, Bamler I Prop 5.2) gives
  `𝒩ᵢ(r²) ≥ 𝒩ᵢ(1) - L` with the fixed loss
  `L = n/2 · log(r² (1 + 2(r² - 1)/(n r²)))`, `n = dim E`.

So `Y' = max Y 0 + |L|` works for every row. This route uses the scalar lower bound of the
almost-selfsimilar hypothesis instead of the `𝒲`-integration sketched in the statement's
docstring; `ε → 0` is not needed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Theorem 15.69, row anchor.** Along limit rows that are `(εᵢ, r)`-selfsimilar at their
poles, `𝒩_{pᵢ,Tᵢ}(r²) ≥ -(max Y 0 + |L|)` on every row, `L` the two-scale loss from `1` to `r²`
at scalar floor `-r⁻²`. -/
theorem thm1569RowNashAnchor : Thm1569RowNashAnchorStatement.{u} E := by
  intro _ Y Z r hr ε _ hss
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  set L : ℝ := (Module.finrank ℝ E : ℝ) / 2 * Real.log (r ^ 2 / 1 *
    (1 - (2 * -(r⁻¹ ^ 2) / (Module.finrank ℝ E : ℝ)) * (r ^ 2 - 1))) with hL
  refine ⟨max Y 0 + |L|, add_nonneg (le_max_right _ _) (abs_nonneg _),
    Eventually.of_forall fun i => ?_⟩
  have hY : -(max Y 0 + |L|) ≤ -Y := by
    linarith only [le_max_left Y 0, abs_nonneg L]
  have hent : -Y ≤ pointedNashEntropy (Z i).S.base.metric (Z i).K ((Z i).T - 1) (Z i).T (Z i).p :=
    (Z i).entropy
  rcases le_total (r ^ 2) 1 with h1 | h1
  · -- small scales: monotonicity from the row's own window
    have htol := (Z i).tolerance_mem
    have hTa : (1 : ℝ) ≤ (Z i).T - splittingStart (Z i).T (Z i).tolerance 1 := by
      simp only [splittingStart, one_pow, mul_one, sub_sub_cancel]
      exact (one_le_inv₀ htol.1).2 htol.2.le
    have hanti := pointedNashEntropy_antitoneOn_scale (Z i).S (Z i).isSolutionOn
      (Z i).heatKernel (Z i).locallySmooth le_rfl (Z i).regularSlab (Z i).window hn (Z i).p
    have hm : pointedNashEntropy (Z i).S.base.metric (Z i).K ((Z i).T - 1) (Z i).T (Z i).p ≤
        pointedNashEntropy (Z i).S.base.metric (Z i).K ((Z i).T - r ^ 2) (Z i).T (Z i).p :=
      hanti ⟨hr2, h1.trans hTa⟩ ⟨one_pos, hTa⟩ h1
    linarith only [hY, hent, hm]
  · -- large scales: the two-scale comparison with the selfsimilar scalar floor
    have h := hss i
    have hε0 := h.epsilon_pos
    have hε1 := h.epsilon_lt_one
    have hord := splitting_time_order (T := (Z i).T) hε0 hε1 h.radius_pos
    have hK := (Z i).kernel _ _ (hord.1.trans hord.2) h.time_domain
    have hg := metricFamilyLocallySmoothOn_of_locallySmoothOn
      (Z i).flow.metric_local_extension h.time_domain
    have hflow : Ioo (splittingStart (Z i).T (ε i) r) (Z i).T ⊆ (Z i).D.regular :=
      ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans h.time_domain)).trans
        (Z i).regular
    have hεinv : 1 < (ε i)⁻¹ := (one_lt_inv₀ hε0).2 hε1
    have hτ₂ : r ^ 2 ≤ (Z i).T - splittingStart (Z i).T (ε i) r := by
      simp only [splittingStart, sub_sub_cancel]
      nlinarith only [hεinv, hr2]
    have hband : (Z i).T - r ^ 2 ∈
        Icc (splittingStart (Z i).T (ε i) r) (splittingEnd (Z i).T (ε i) r) := by
      simp only [splittingStart, splittingEnd, mem_Icc]
      constructor <;> nlinarith only [hεinv, hε1, hr2]
    have hR : ∀ y, -(r⁻¹ ^ 2) ≤ (Z i).S.scalar ((Z i).T - r ^ 2) y := by
      intro y
      have hs := h.scalar_lower _ hband y
      have hq : -(r⁻¹ ^ 2) ≤ -ε i * r⁻¹ ^ 2 := by
        nlinarith only [hε1, sq_nonneg r⁻¹]
      exact hq.trans hs
    have hh := pointedNashEntropy_two_scale (Z i).S (Z i).isSolutionOn hK hg le_rfl hflow
      h.time_domain hn one_pos h1 hτ₂ (Z i).p hR
    have hm : pointedNashEntropy (Z i).S.base.metric (Z i).K ((Z i).T - 1) (Z i).T (Z i).p - L ≤
        pointedNashEntropy (Z i).S.base.metric (Z i).K ((Z i).T - r ^ 2) (Z i).T (Z i).p :=
      hh.2.1
    linarith only [hY, hent, hm, le_abs_self L, le_max_left Y 0]

/-- **Theorem 15.69, case (a) ⇒ case (b), over the pole child only**: the anchor is proved. -/
theorem thm1569SelfsimilarConstant_of_pole
    (hpole : Thm1569PoleNashConvergenceStatement.{u} E) :
    Thm1569SelfsimilarConstantStatement.{u} E :=
  thm1569SelfsimilarConstant_of_leaves thm1569RowNashAnchor hpole

end RicciFlow.Bamler.Structure
