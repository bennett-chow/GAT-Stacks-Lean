import RicciFlow.Bamler.Structure.CentredLimitWindowLinkEarlyDriftChildren

/-! # Refutation checks for (κ1b-1), (κ1b-2-i), (κ1b-2-ii) (Lane C)

Write `uₙ(s)` for the normalized coordinate along the window link at row time `T + s`.

* `endpointToy_earlyDrift`, `endpointToy_not_lipschitz`: **(κ1b-1) is not a consequence of the
  early drift.** `uₙ(s) = max 0 (n (s + 1/2) + 1)` has vanishing early drift on every
  `[-5/8, -1/2 - ε]` (the conclusion of (κ1b-2)) but no uniform Lipschitz bound on
  `[-5/8, -1/2]`. In the rows this profile needs `|Δyₙ| ~ n` at the fixed points near row time
  `zₙ`; it is excluded by the regular endpoint of the link (the chart of `WindowFiberLink` is
  over the closed `[-5/8, -1/2]`, with a curvature-radius floor there), which (κ1b-1) uses.
  So (κ1b-1) is not refuted, and the split is not redundant.
* `rateDecay_derivative_unique`: the quantifier over every `Dr` in (κ1b-2-i) is harmless:
  derivatives within `J_ε = [-5/8, -1/2 - ε]` are unique (`ε < 1/8`).
* `centredLimitWindowLinkRate_check`: **(κ1b-2-ii) holds** (proved here from
  `CentredPastRows.heat` and `CentredPastRows.start_add`); so it is not false.
-/

set_option linter.style.longLine false

namespace RicciFlowToy.WindowLinkDriftCheck

open Set Filter Topology

/-- The endpoint toy profile. -/
noncomputable def u (n : ℕ) (s : ℝ) : ℝ := max 0 (n * (s + 1 / 2) + 1)

theorem endpointToy_earlyDrift (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, u n (-1 / 2 - ε) - u n (-5 / 8) = 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε + 8)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (1 / ε + 8 : ℝ) < n := lt_of_lt_of_le hN (by exact_mod_cast hn)
  have h1 : n * ε > 1 := by
    have : 1 / ε * ε = 1 := by field_simp
    nlinarith
  have h8 : (8 : ℝ) < n := by have := one_div_pos.2 hε; linarith
  have hA : u n (-1 / 2 - ε) = 0 := by
    unfold u; apply max_eq_left; nlinarith
  have hB : u n (-5 / 8) = 0 := by
    unfold u; apply max_eq_left
    have : (n : ℝ) * (-5 / 8 + 1 / 2) + 1 = 1 - n / 8 := by ring
    rw [this]; linarith
  rw [hA, hB, sub_zero]

theorem endpointToy_not_lipschitz :
    ¬ ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, ∀ s ∈ Icc (-5 / 8 : ℝ) (-1 / 2),
      ∀ s' ∈ Icc (-5 / 8 : ℝ) (-1 / 2), |u n s - u n s'| ≤ K * |s - s'| := by
  rintro ⟨K, hK⟩
  obtain ⟨M, hM⟩ := eventually_atTop.1 hK
  set n : ℕ := max M (⌈|K|⌉₊ + 8) with hn
  have hnK : (⌈|K|⌉₊ + 8 : ℝ) ≤ n := by exact_mod_cast le_max_right M (⌈|K|⌉₊ + 8)
  have hcK : |K| ≤ ⌈|K|⌉₊ := Nat.le_ceil _
  have hn8 : (8 : ℝ) ≤ n := by linarith [abs_nonneg K, (Nat.cast_nonneg ⌈|K|⌉₊ : (0 : ℝ) ≤ _)]
  have hn0 : (0 : ℝ) < n := by linarith
  have hinv : 1 / (n : ℝ) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hn8
  have hinv0 : 0 < 1 / (n : ℝ) := by positivity
  have hb := hM n (le_max_left _ _) (-1 / 2) ⟨by norm_num, le_rfl⟩ (-1 / 2 - 1 / n)
    ⟨by linarith, by linarith⟩
  have h1 : u n (-1 / 2) = 1 := by unfold u; norm_num
  have h0 : u n (-1 / 2 - 1 / n) = 0 := by
    unfold u
    have : (n : ℝ) * (-1 / 2 - 1 / n + 1 / 2) + 1 = 0 := by field_simp; ring
    rw [this, max_self]
  rw [h1, h0, show (-1 / 2 : ℝ) - (-1 / 2 - 1 / n) = 1 / n by ring, abs_of_pos hinv0,
    sub_zero, abs_one] at hb
  have : (n : ℝ) ≤ K := by
    have := mul_le_mul_of_nonneg_left hb hn0.le
    rw [show (n : ℝ) * (K * (1 / n)) = K by field_simp] at this
    linarith
  linarith [le_abs_self K]

/-- Derivatives within `J_ε` are unique, so (κ1b-2-i) is about the actual time derivative. -/
theorem rateDecay_derivative_unique {f : ℝ → ℝ} {ε d₁ d₂ s : ℝ} (hε8 : ε < 1 / 8)
    (hs : s ∈ Icc (-5 / 8 : ℝ) (-1 / 2 - ε))
    (h₁ : HasDerivWithinAt f d₁ (Icc (-5 / 8 : ℝ) (-1 / 2 - ε)) s)
    (h₂ : HasDerivWithinAt f d₂ (Icc (-5 / 8 : ℝ) (-1 / 2 - ε)) s) : d₁ = d₂ :=
  UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc (by linarith) s hs) h₁ h₂

end RicciFlowToy.WindowLinkDriftCheck

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection (hessTensorAt)
open DifferentialGeometry.Geometry.Operator (gradientFun)
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure.ClaudeCWindowLinkDriftCheck
open RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] neZero_finrank_euclidean_four

/-- **(κ1b-2-ii) holds**: the heat equation of the rows on the heat window
`[zᵢ - δᵢ⁻¹, zᵢ + 1]`, which contains the row times `T + σ ∈ [zᵢ - 1/8, zᵢ - ε]`. -/
theorem centredLimitWindowLinkRate_check : CentredLimitWindowLinkRateStatement.{u} E := by
  intro _ hEps hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hflat κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hp κ' hκ' c q hq yinf hcd hci hcq hsm hid hy0 hconv hcpt hext Lc hreach ψ hψ yS hcoord
    hgram hhess Φ hΦ hΦ0 hadd hvec x q' hlink a ε hε hε8
  refine ⟨fun n s => ∑ j, B (φ ((κ ∘ κ' ∘ ψ) n)) a j *
      sliceLaplacian (X (φ ((κ ∘ κ' ∘ ψ) n))).data.S.base.metric
        ((h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + s)
        (y (φ ((κ ∘ κ' ∘ ψ) n)) j ((h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + s))
        (Lc.chart ((κ ∘ κ' ∘ ψ) n) x), Eventually.of_forall fun n s hs => ?_⟩
  set i := φ ((κ ∘ κ' ∘ ψ) n) with hi
  have hsub : ∀ σ ∈ Icc (-5 / 8 : ℝ) (-1 / 2 - ε), (h.limitRow Y hent i).T + σ ∈
      Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1) := by
    intro σ hσ
    have h100 := h.start_add i
    change (z i).time + 1 / 2 + σ ∈ _
    exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hterm : ∀ j : Fin 2, HasDerivWithinAt
      (fun σ => B i a j * (y i j ((h.limitRow Y hent i).T + σ) (Lc.chart ((κ ∘ κ' ∘ ψ) n) x) -
        y i j (z i).time (p i)))
      (B i a j * sliceLaplacian (X i).data.S.base.metric ((h.limitRow Y hent i).T + s)
        (y i j ((h.limitRow Y hent i).T + s)) (Lc.chart ((κ ∘ κ' ∘ ψ) n) x))
      (Icc (-5 / 8 : ℝ) (-1 / 2 - ε)) s := by
    intro j
    have hh := h.heat i j _ (hsub s hs) (Lc.chart ((κ ∘ κ' ∘ ψ) n) x)
    have hc := hh.comp s ((hasDerivAt_id s).const_add ((h.limitRow Y hent i).T)).hasDerivWithinAt
      (fun σ hσ => hsub σ hσ)
    rw [mul_one] at hc
    exact (hc.sub_const _).const_mul _
  have hsum := HasDerivWithinAt.sum (u := Finset.univ) fun j _ => hterm j
  convert hsum using 1
  funext σ
  simp only [Finset.sum_apply, centredPoleCoords, splittingLinearAction, poleShiftedCoordinates]
  rfl

end RicciFlow.Bamler.Structure.ClaudeCWindowLinkDriftCheck
