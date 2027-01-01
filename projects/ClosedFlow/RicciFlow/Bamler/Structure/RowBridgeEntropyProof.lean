/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitRowBridge
import RicciFlow.Bamler.Entropy.BasicProperties
import RicciFlow.Geometry.Flow.RicciFlow.ScalarLowerBoundOn

/-! # The entropy bound at scale `1` for the row bridge (child (e))

Bamler III, arXiv:2009.03243v2, §19 (the row bridge, `T_∞ = ∞`): `RowBridgeEntropyStatement`,
closed over the named child `RowBridgeNashGapStatement` (the Nash-entropy sentence of Thm 2.14,
in difference form).

* `pointedNash_scale_one_ge`: on a compact Ricci flow over `(-T, 0)` with `T > max 1 τ₀ + 3`,
  at a pole time `t ∈ (-1, 0)`, `𝒩_{x,t}(1) ≥ 𝒩_{x,t}(τ₀) - (n/2) |log (2/τ₀)|`. This uses
  Bamler I, Prop 5.2 / (5.7) (`PointedNashBasicProperties.two_scale`: monotonicity, and
  Cor 5.11 for `τ₀ < 1`) and the scalar bound `R ≥ -n/2` on `[t - max 1 τ₀, t]` (Bamler I,
  `Lem_lower_scal`, applied on the subinterval `(-(max 1 τ₀ + 2), 0)`).
* `rowBridgeEntropy`: the frozen child (e), from `RowBridgeNashGapStatement`, with
  `Y = Y₀ + 1 + (n/2) |log (2/τ₀)|`.
* `rowBridgeNashGap_of_thm214Nash`: the child follows from `L.Thm214Nash` for every `L`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-! ## The child -/

/-- **Child: the Nash-entropy sentence of Thm 2.14, difference form** (Bamler III,
arXiv:2009.03243v2, Thm 2.14, last sentence, l.669–671, `T_∞ = ∞`). For row points
`(x'ᵢ, t'ᵢ) → x_∞` within `L.C` and every `τ > 0`,
`𝒩_{x'ᵢ,t'ᵢ}(τ) - 𝒩_{(μ_{i,t})}(τ) → 0` (lower time `t'ᵢ - τ`, as in `Thm214Nash`).
*Why true:* both sequences converge to `𝒩_{x_∞}(τ)` by Thm 2.14 ((N1): Thm 2.10 with
`x'_∞ = x_∞`; (N2): `𝒩_{(μ_{i,t})}(τ) → 𝒩_{x_∞}(τ)`); it is implied by `L.Thm214Nash`
(`rowBridgeNashGap_of_thm214Nash`), but does not depend on the formal reading of `limitNash`. -/
def RowBridgeNashGapStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ (Y₀ τ₀ : ℝ) (L : NoncollapsedRFLimit n Y₀ τ₀ ⊤)
    (t' : ∀ i, limitTimes (L.toSmoothSeq.T i))
    (x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t' i)),
    L.ConvergesToFinal t' x' → ∀ τ : ℝ, 0 < τ →
      Tendsto (fun i => pointedNashEntropy (L.g i) (L.K i) ((t' i : ℝ) - τ) (t' i) (x' i).val -
        L.toSmoothSeq.rowNash i τ) atTop (𝓝 0)

/-- The child follows from the Nash-entropy sentence `Thm214Nash` of Theorem 2.14. -/
theorem rowBridgeNashGap_of_thm214Nash {n : ℕ} [NeZero n]
    (h : ∀ (Y₀ τ₀ : ℝ) (L : NoncollapsedRFLimit n Y₀ τ₀ ⊤), L.Thm214Nash) :
    RowBridgeNashGapStatement n := by
  intro Y₀ τ₀ L t' x' hconv τ hτ
  have h1 := (h Y₀ τ₀ L).1 t' x' hconv τ hτ ENNReal.ofReal_lt_top
  have h2 := (h Y₀ τ₀ L).2 τ hτ ENNReal.ofReal_lt_top
  simpa using h1.sub h2

/-! ## One row -/

section Row

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

/-- **`R ≥ -n/2` near the top of a long row** (Bamler I, `Lem_lower_scal`, on the subinterval
`(-(b + 2), 0)` of `(-T, 0)`): for `s ∈ (-(b + 1), 0)`, `R(g_s) ≥ -n/2`. -/
theorem scalar_ge_neg_half_dim {g : ℝ → SmoothRiemannianMetric I M} {T : ℝ≥0∞}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g (limitTimes T)) {b : ℝ} (hb : 0 ≤ b)
    (hT : ENNReal.ofReal (b + 2) < T) {s : ℝ} (hs : s ∈ Ioo (-(b + 1)) 0) (y : M) :
    -((Module.finrank ℝ E : ℝ) / 2) ≤ metricScalarAt (g s) y := by
  have : Nonempty M := ⟨y⟩
  have hsub : Ioo (-(b + 2)) 0 ⊆ limitTimes T := fun r hr =>
    ⟨hr.2, (ENNReal.ofReal_le_ofReal (by linarith [hr.1])).trans_lt hT⟩
  have hlo : -(b + 2) < (0 : ℝ) := by linarith
  have h := (hflow.mono hsub).scalar_lower_bound_csInf ordConnected_Ioo bddBelow_Ioo
    ⟨by linarith [hs.1], hs.2⟩ (by rw [csInf_Ioo hlo]; linarith [hs.1]) y
  rw [csInf_Ioo hlo] at h
  have hn : (0 : ℝ) < Module.finrank ℝ E := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hd : 1 ≤ s - -(b + 2) := by linarith [hs.1]
  refine le_trans ?_ h
  rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ (by linarith [hs.1]) (by norm_num)]
  nlinarith

/-- **Scale `1` from scale `τ₀` on one row** (Bamler I, Prop 5.2, the two-scale bound (5.7):
monotonicity for `τ₀ ≥ 1`, Cor 5.11 with `R ≥ -n/2` for `τ₀ < 1`). -/
theorem pointedNash_scale_one_ge {g : ℝ → SmoothRiemannianMetric I M} {T : ℝ≥0∞}
    {K : KernelFunction M} (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g (limitTimes T))
    (hK : IsEvolvingHeatKernelOn g (limitTimes T) K) {τ₀ t : ℝ} (hτ₀ : 0 < τ₀)
    (hT : ENNReal.ofReal (max 1 τ₀ + 2) < T) (ht : t ∈ Ioo (-1) 0) (x : M) :
    pointedNashEntropy g K (t - τ₀) t x -
        (Module.finrank ℝ E : ℝ) / 2 * |Real.log (2 / τ₀)| ≤
      pointedNashEntropy g K (t - 1) t x := by
  set b := max 1 τ₀ with hb
  have hb1 : 1 ≤ b := le_max_left _ _
  have hbτ : τ₀ ≤ b := le_max_right _ _
  have hwin : Icc (t - b) t ⊆ limitTimes T := Icc_subset_limitTimes
    ((ENNReal.ofReal_le_ofReal (by linarith [ht.1])).trans_lt hT) ht.2
  have P := pointedNashBasicProperties_on_interval hflow hK (by linarith) hwin x
  have hn : (0 : ℝ) < Module.finrank ℝ E := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hloss : 0 ≤ (Module.finrank ℝ E : ℝ) / 2 * |Real.log (2 / τ₀)| := by positivity
  have hR : ∀ τ₁ τ₂ : ℝ, τ₂ ≤ b → ∀ s ∈ Icc (t - τ₂) (t - τ₁), 0 < τ₁ → ∀ y,
      -((Module.finrank ℝ E : ℝ) / 2) ≤ metricScalarAt (g s) y :=
    fun τ₁ τ₂ h2 s hs h1 y => scalar_ge_neg_half_dim hflow (by linarith) hT
      ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩ y
  rcases le_or_gt 1 τ₀ with h1 | h1
  · have h := (P.two_scale 1 τ₀ _ one_pos h1 (by linarith)
      fun s hs => hR 1 τ₀ hbτ s hs one_pos).2.2
    linarith
  · have h := P.two_scale τ₀ 1 _ hτ₀ h1.le (by linarith)
      fun s hs => hR τ₀ 1 hb1 s hs hτ₀
    have heq : 2 * -((Module.finrank ℝ E : ℝ) / 2) / (Module.finrank ℝ E : ℝ) = -1 := by
      field_simp
    rw [heq] at h
    have harg : 1 / τ₀ * (1 - -1 * (1 - τ₀)) ≤ 2 / τ₀ := by
      rw [div_mul_eq_mul_div, one_mul]
      exact div_le_div_of_nonneg_right (by linarith) hτ₀.le
    have hlog : Real.log (1 / τ₀ * (1 - -1 * (1 - τ₀))) ≤ |Real.log (2 / τ₀)| :=
      (Real.log_le_log h.1 harg).trans (le_abs_self _)
    have := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤
      (Module.finrank ℝ E : ℝ) / 2)
    linarith [h.2.1]

end Row

/-! ## The headline -/

/-- **(e) The entropy bound at scale `1`, over the child `RowBridgeNashGapStatement`**
(Bamler III §19 row bridge, `T_∞ = ∞`), with `Y = Y₀ + 1 + (n/2) |log (2/τ₀)|`. -/
theorem rowBridgeEntropy {n : ℕ} [NeZero n] (hgap : RowBridgeNashGapStatement n) :
    RowBridgeEntropyStatement n := by
  intro Y₀ τ₀ L t' x' hconv
  have hτ₀ := L.τ₀_pos
  refine ⟨Y₀ + 1 + (n : ℝ) / 2 * |Real.log (2 / τ₀)|, ?_⟩
  have hg := (hgap Y₀ τ₀ L t' x' hconv τ₀ hτ₀).eventually (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
    (by norm_num : (0 : ℝ) < 1))
  have hT : ∀ᶠ i in atTop, ENNReal.ofReal (max 1 τ₀ + 2) < L.toSmoothSeq.T i :=
    L.T_tendsto.eventually (lt_mem_nhds ENNReal.ofReal_lt_top)
  have ht : ∀ᶠ i in atTop, -1 < (t' i : ℝ) := hconv.1.eventually (lt_mem_nhds (by norm_num))
  filter_upwards [hg, hT, ht] with i hgi hTi hti
  have hrow := pointedNash_scale_one_ge (L.toSmoothSeq.isRicciFlowOn i)
    (L.toSmoothSeq.isKernel i) hτ₀ hTi ⟨hti, (t' i).2.1⟩ (x' i).val
  rw [finrank_euclideanSpace_fin] at hrow
  have hnc := L.noncollapsed i
  linarith [hgi.1]

/-- **(e) from Theorem 2.14**: `RowBridgeEntropyStatement` from `Thm214Nash` for every `L`. -/
theorem rowBridgeEntropy_of_thm214Nash {n : ℕ} [NeZero n]
    (h : ∀ (Y₀ τ₀ : ℝ) (L : NoncollapsedRFLimit n Y₀ τ₀ ⊤), L.Thm214Nash) :
    RowBridgeEntropyStatement n :=
  rowBridgeEntropy (rowBridgeNashGap_of_thm214Nash h)

end RicciFlow.Bamler.Structure
