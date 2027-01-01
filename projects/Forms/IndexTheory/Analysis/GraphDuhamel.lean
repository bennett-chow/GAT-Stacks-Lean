import IndexTheory.Analysis.VolterraLeibnizBanach
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Duhamel integrals in a closed graph

`𝒢 ⊆ 𝔅 × 𝔅` is a closed subspace of pairs `(h, Lh)` (for instance the closure of the graph of
`D²` on a core of smooth sections with the boundary condition). We show:

* closed subspaces contain Bochner integrals (Hille's theorem for closed operators, in graph form);
* **(R2, abstract)** a solution of the Volterra equation `c_t = −r_t − ∫₀ᵗ R_{t−s} c_s ds` lies in
  `𝒢` when `r_t` and the `R_τ g` do;
* **(R3, abstract)** for an operator family `Q_τ` with an `x`-side identity
  `∂_τ Q_τ g = R_τ g − L Q_τ g` and a `y`-side identity `∂_τ Q_τ g = −Q_τ (Lg) + R′_τ g` for
  `(g, Lg) ∈ 𝒢`, the Levi column `q_t + ∫₀ᵗ Q_{t−s} c_s ds` lies in `𝒢`, solves the heat equation
  strongly (in the norm of `𝔅`), and its `L`-value is continuous in `t`.

No operator bound on `R′` is assumed: `R′` only enters through `R′_τ c_s` for the Volterra column
`c`, and only a weakly singular bound `‖R′_τ c_s‖ ≤ B τ^{−β}` on these vectors is required.
-/

noncomputable section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval

namespace IndexTheory

namespace GraphDuhamel

section Closed

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A closed subspace contains the integrals (for a finite measure) of functions valued in it. -/
theorem integral_mem {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    (W : Submodule ℝ F) (hW : IsClosed (W : Set F)) {f : α → F} (hf : ∀ᵐ a ∂ν, f a ∈ W) :
    ∫ a, f a ∂ν ∈ W := by
  by_cases hfi : Integrable f ν
  · rcases eq_zero_or_neZero ν with h0 | h0
    · rw [h0, integral_zero_measure]
      exact W.zero_mem
    · rw [← measure_smul_average]
      exact W.smul_mem _ (W.convex.average_mem hW hf hfi)
  · rw [integral_undef hfi]
    exact W.zero_mem

/-- **Hille's theorem in graph form**: if `(u(a), w(a)) ∈ 𝒢` a.e., then `(∫ u, ∫ w) ∈ 𝒢`. -/
theorem integral_prod_mem {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    (𝒢 : Submodule ℝ (F × F)) (hG : IsClosed (𝒢 : Set (F × F))) {u w : α → F}
    (hu : Integrable u ν) (hw : Integrable w ν) (huw : ∀ᵐ a ∂ν, (u a, w a) ∈ 𝒢) :
    (∫ a, u a ∂ν, ∫ a, w a ∂ν) ∈ 𝒢 := by
  rw [← integral_pair hu hw]
  exact integral_mem 𝒢 hG huw

/-- Interval version of `integral_prod_mem`. -/
theorem intervalIntegral_prod_mem (𝒢 : Submodule ℝ (F × F)) (hG : IsClosed (𝒢 : Set (F × F)))
    {u w : ℝ → F} {t : ℝ} (ht : 0 ≤ t) (hu : IntervalIntegrable u volume 0 t)
    (hw : IntervalIntegrable w volume 0 t) (huw : ∀ s ∈ Ioo 0 t, (u s, w s) ∈ 𝒢) :
    (∫ s in (0 : ℝ)..t, u s, ∫ s in (0 : ℝ)..t, w s) ∈ 𝒢 := by
  rw [integral_of_le ht, integral_of_le ht]
  refine integral_prod_mem 𝒢 hG ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hu)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hw) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    VolterraLeibnizBanach.ae_ne_restrict (Ioc (0 : ℝ) t) t] with s hs hst
  exact huw s ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩

end Closed

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {χ : ℝ → ℝ → E} {B β T : ℝ}

omit [NormedSpace ℝ E] in
/-- Integrability of a weakly singular convolution integrand `s ↦ χ(t − s, s)`. -/
theorem intervalIntegrable_conv (hβ : β < 1)
    (hχb : ∀ s ∈ Icc 0 T, ∀ τ ∈ Ioo 0 T, ‖χ τ s‖ ≤ B * τ ^ (-β))
    (hχc : ContinuousOn (fun p : ℝ × ℝ => χ p.1 p.2) (Ioo 0 T ×ˢ Icc 0 T))
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    IntervalIntegrable (fun s => χ (t - s) s) volume 0 t := by
  have h1 : IntervalIntegrable (fun r => χ r (t - r)) volume 0 t := by
    have hb : IntervalIntegrable (fun r : ℝ => B * r ^ (-β)) volume 0 t :=
      (intervalIntegrable_rpow' (by linarith)).const_mul B
    refine hb.mono_fun' ?_ ?_
    · rw [uIoc_of_le ht.1.le]
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      exact hχc.comp (continuousOn_id.prodMk (continuousOn_const.sub continuousOn_id))
        (fun r hr => ⟨⟨hr.1, hr.2.trans_lt ht.2⟩, ⟨show (0 : ℝ) ≤ t - r by linarith [hr.2],
          show t - r ≤ T by linarith [hr.1, ht.2]⟩⟩)
    · rw [uIoc_of_le ht.1.le]
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun r hr => ?_)
      exact hχb (t - r) ⟨by linarith [hr.2], by linarith [hr.1, ht.2]⟩ r ⟨hr.1, hr.2.trans_lt ht.2⟩
  have h2 := h1.comp_sub_left t
  simp only [sub_sub_cancel, sub_self, sub_zero] at h2
  exact h2.symm

end Slice

section Duhamel

variable {𝔅 : Type*} [NormedAddCommGroup 𝔅] [NormedSpace ℝ 𝔅] [CompleteSpace 𝔅]

/-- Hypotheses on the parametrix operators `Q_τ` (R1 in operator form): `Q_τ g` lies in the graph
with `L`-value `QL_τ g`; the `x`-side identity `∂_τ Q_τ g = R_τ g − QL_τ g`; the `y`-side identity
`∂_τ Q_τ g = −Q_τ (Lg) + R′_τ g` for `(g, Lg) ∈ 𝒢`; weakly singular bounds for `Q` and `R`, and norm
continuity (no bound on `R′`). -/
structure Hyp (𝒢 : Submodule ℝ (𝔅 × 𝔅)) (𝒬 ℛ ℛ' : ℝ → 𝔅 →L[ℝ] 𝔅) (𝒬L : ℝ → 𝔅 → 𝔅)
    (T A β : ℝ) : Prop where
  hT : 0 < T
  hA : 0 ≤ A
  hβ : β < 1
  hG : IsClosed (𝒢 : Set (𝔅 × 𝔅))
  hQG : ∀ τ ∈ Ioo 0 T, ∀ g, (𝒬 τ g, 𝒬L τ g) ∈ 𝒢
  hx : ∀ τ ∈ Ioo 0 T, ∀ g, HasDerivAt (fun τ => 𝒬 τ g) (ℛ τ g - 𝒬L τ g) τ
  hy : ∀ τ ∈ Ioo 0 T, ∀ p ∈ 𝒢, HasDerivAt (fun τ => 𝒬 τ p.1) (-𝒬 τ p.2 + ℛ' τ p.1) τ
  hQb : ∀ τ ∈ Ioo 0 T, ‖𝒬 τ‖ ≤ A * τ ^ (-β)
  hRb : ∀ τ ∈ Ioo 0 T, ‖ℛ τ‖ ≤ A * τ ^ (-β)
  hQc : ContinuousOn 𝒬 (Ioo 0 T)
  hRc : ContinuousOn ℛ (Ioo 0 T)
  hR'c : ContinuousOn ℛ' (Ioo 0 T)

/-- The Duhamel integral `∫₀ᵗ Q_{t−s} c_s ds`. -/
def duh (𝒬 : ℝ → 𝔅 →L[ℝ] 𝔅) (c : ℝ → 𝔅) (t : ℝ) : 𝔅 :=
  ∫ s in (0 : ℝ)..t, 𝒬 (t - s) (c s)

/-- Its `L`-value `∫₀ᵗ (R_{t−s} c_s + Q_{t−s} w_s − R′_{t−s} c_s) ds`. -/
def duhL (𝒬 ℛ ℛ' : ℝ → 𝔅 →L[ℝ] 𝔅) (c w : ℝ → 𝔅) (t : ℝ) : 𝔅 :=
  ∫ s in (0 : ℝ)..t, (ℛ (t - s) (c s) + 𝒬 (t - s) (w s) - ℛ' (t - s) (c s))

omit [CompleteSpace 𝔅] in
/-- Weakly singular bound for an applied family. -/
theorem norm_apply_le {𝒦 : ℝ → 𝔅 →L[ℝ] 𝔅} {v : ℝ → 𝔅} {A β T M : ℝ}
    (h𝒦 : ∀ τ ∈ Ioo 0 T, ‖𝒦 τ‖ ≤ A * τ ^ (-β)) (hA : 0 ≤ A) (hv : ∀ s ∈ Icc 0 T, ‖v s‖ ≤ M) :
    ∀ s ∈ Icc 0 T, ∀ τ ∈ Ioo 0 T, ‖𝒦 τ (v s)‖ ≤ (A * M) * τ ^ (-β) := by
  intro s hs τ hτ
  have hM : 0 ≤ M := (norm_nonneg _).trans (hv s hs)
  calc ‖𝒦 τ (v s)‖ ≤ ‖𝒦 τ‖ * ‖v s‖ := (𝒦 τ).le_opNorm _
    _ ≤ (A * τ ^ (-β)) * M :=
        mul_le_mul (h𝒦 τ hτ) (hv s hs) (norm_nonneg _) (mul_nonneg hA (Real.rpow_nonneg hτ.1.le _))
    _ = (A * M) * τ ^ (-β) := by ring

omit [CompleteSpace 𝔅] in
/-- Joint continuity of an applied family. -/
theorem continuousOn_apply {𝒦 : ℝ → 𝔅 →L[ℝ] 𝔅} {v : ℝ → 𝔅} {T : ℝ}
    (h𝒦 : ContinuousOn 𝒦 (Ioo 0 T)) (hv : ContinuousOn v (Icc 0 T)) :
    ContinuousOn (fun p : ℝ × ℝ => 𝒦 p.1 (v p.2)) (Ioo 0 T ×ˢ Icc 0 T) :=
  (h𝒦.comp continuous_fst.continuousOn (fun _ hp => hp.1)).clm_apply
    (hv.comp continuous_snd.continuousOn (fun _ hp => hp.2))

variable {𝒢 : Submodule ℝ (𝔅 × 𝔅)} {𝒬 ℛ ℛ' : ℝ → 𝔅 →L[ℝ] 𝔅} {𝒬L : ℝ → 𝔅 → 𝔅} {T A β : ℝ}

omit [CompleteSpace 𝔅] in
/-- The two identities determine `L Q_τ g = R_τ g + Q_τ (Lg) − R′_τ g` for `(g, Lg) ∈ 𝒢`. -/
theorem Hyp.QL_eq (H : Hyp 𝒢 𝒬 ℛ ℛ' 𝒬L T A β) {τ : ℝ} (hτ : τ ∈ Ioo 0 T) {p : 𝔅 × 𝔅}
    (hp : p ∈ 𝒢) : 𝒬L τ p.1 = ℛ τ p.1 + 𝒬 τ p.2 - ℛ' τ p.1 := by
  have h := (H.hx τ hτ p.1).unique (H.hy τ hτ p hp)
  calc 𝒬L τ p.1 = ℛ τ p.1 - (ℛ τ p.1 - 𝒬L τ p.1) := by abel
    _ = ℛ τ p.1 + 𝒬 τ p.2 - ℛ' τ p.1 := by rw [h]; abel

/-- **R2, abstract form.** If `c_t = −r_t − ∫₀ᵗ R_{t−s} c_s ds`, `(r_t, rL_t) ∈ 𝒢` and
`(R_τ g, RL_τ g) ∈ 𝒢`, then `(c_t, −rL_t − ∫₀ᵗ RL_{t−s} c_s ds) ∈ 𝒢`. -/
theorem volterra_mem (hG : IsClosed (𝒢 : Set (𝔅 × 𝔅))) {ℛL : ℝ → 𝔅 → 𝔅} {c r rL : ℝ → 𝔅}
    {t : ℝ} (ht : 0 ≤ t) (hr : (r t, rL t) ∈ 𝒢) (hRG : ∀ τ ∈ Ioo 0 t, ∀ g, (ℛ τ g, ℛL τ g) ∈ 𝒢)
    (hi1 : IntervalIntegrable (fun s => ℛ (t - s) (c s)) volume 0 t)
    (hi2 : IntervalIntegrable (fun s => ℛL (t - s) (c s)) volume 0 t)
    (hvolt : c t = -r t - ∫ s in (0 : ℝ)..t, ℛ (t - s) (c s)) :
    (c t, -rL t - ∫ s in (0 : ℝ)..t, ℛL (t - s) (c s)) ∈ 𝒢 := by
  have hmem := intervalIntegral_prod_mem 𝒢 hG ht hi1 hi2
    (fun s hs => hRG (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ (c s))
  rw [hvolt]
  exact 𝒢.sub_mem (𝒢.neg_mem hr) hmem

section Main

variable {c w : ℝ → 𝔅}

/-- The `y`-side derivative `ψ(τ, s) = −Q_τ w_s + R′_τ c_s`. -/
abbrev ψy (𝒬 ℛ' : ℝ → 𝔅 →L[ℝ] 𝔅) (c w : ℝ → 𝔅) : ℝ → ℝ → 𝔅 :=
  fun τ s => -𝒬 τ (w s) + ℛ' τ (c s)

/-- The `L`-value integrand `χ(τ, s) = R_τ c_s + Q_τ w_s − R′_τ c_s`. -/
abbrev χL (𝒬 ℛ ℛ' : ℝ → 𝔅 →L[ℝ] 𝔅) (c w : ℝ → 𝔅) : ℝ → ℝ → 𝔅 :=
  fun τ s => ℛ τ (c s) + 𝒬 τ (w s) - ℛ' τ (c s)

variable (H : Hyp 𝒢 𝒬 ℛ ℛ' 𝒬L T A β) (hc : ContinuousOn c (Icc 0 T))
  (hw : ContinuousOn w (Icc 0 T))
  (hR'v : ∃ B', ∀ s ∈ Icc 0 T, ∀ τ ∈ Ioo 0 T, ‖ℛ' τ (c s)‖ ≤ B' * τ ^ (-β))
include H hc hw hR'v

omit [CompleteSpace 𝔅] in
theorem exists_bounds : ∃ B : ℝ, 0 ≤ B ∧
    (∀ s ∈ Icc 0 T, ∀ τ ∈ Ioo 0 T, ‖𝒬 τ (c s)‖ ≤ B * τ ^ (-β)) ∧
    (∀ s ∈ Icc 0 T, ∀ τ ∈ Ioo 0 T, ‖ℛ τ (c s)‖ ≤ B * τ ^ (-β)) ∧
    (∀ s ∈ Icc 0 T, ∀ τ ∈ Ioo 0 T, ‖ψy 𝒬 ℛ' c w τ s‖ ≤ B * τ ^ (-β)) ∧
    (∀ s ∈ Icc 0 T, ∀ τ ∈ Ioo 0 T, ‖χL 𝒬 ℛ ℛ' c w τ s‖ ≤ B * τ ^ (-β)) := by
  obtain ⟨Mc, hMc⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  have hMc' : ∀ s ∈ Icc 0 T, ‖c s‖ ≤ max Mc 0 := fun s hs => (hMc s hs).trans (le_max_left _ _)
  have hMw' : ∀ s ∈ Icc 0 T, ‖w s‖ ≤ max Mw 0 := fun s hs => (hMw s hs).trans (le_max_left _ _)
  have hA := H.hA
  have b1 := norm_apply_le H.hQb hA hMc'
  have b2 := norm_apply_le H.hRb hA hMc'
  have b3 := norm_apply_le H.hQb hA hMw'
  obtain ⟨B', hB'⟩ := hR'v
  have b4 : ∀ s ∈ Icc 0 T, ∀ τ ∈ Ioo 0 T, ‖ℛ' τ (c s)‖ ≤ max B' 0 * τ ^ (-β) :=
    fun s hs τ hτ => (hB' s hs τ hτ).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hτ.1.le _))
  set B := A * max Mc 0 + A * max Mc 0 + A * max Mw 0 + max B' 0 with hB
  have hB'0 : 0 ≤ max B' 0 := le_max_right _ _
  have hB0 : 0 ≤ B := by
    have : 0 ≤ A * max Mc 0 := mul_nonneg hA (le_max_right _ _)
    have : 0 ≤ A * max Mw 0 := mul_nonneg hA (le_max_right _ _)
    rw [hB]; linarith
  have hpow : ∀ τ ∈ Ioo 0 T, 0 ≤ τ ^ (-β) := fun τ hτ => Real.rpow_nonneg hτ.1.le _
  have hAc : 0 ≤ A * max Mc 0 := by positivity
  have hAw : 0 ≤ A * max Mw 0 := by positivity
  refine ⟨B, hB0, fun s hs τ hτ => ?_, fun s hs τ hτ => ?_, fun s hs τ hτ => ?_,
    fun s hs τ hτ => ?_⟩
  · refine (b1 s hs τ hτ).trans (mul_le_mul_of_nonneg_right ?_ (hpow τ hτ))
    rw [hB]; linarith
  · refine (b2 s hs τ hτ).trans (mul_le_mul_of_nonneg_right ?_ (hpow τ hτ))
    rw [hB]; linarith
  · refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    have := add_le_add (b3 s hs τ hτ) (b4 s hs τ hτ)
    refine this.trans ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hpow τ hτ)
    rw [hB]; linarith
  · have e1 : ‖χL 𝒬 ℛ ℛ' c w τ s‖ ≤ ‖ℛ τ (c s)‖ + ‖𝒬 τ (w s)‖ + ‖ℛ' τ (c s)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    refine e1.trans ?_
    have := add_le_add (add_le_add (b2 s hs τ hτ) (b3 s hs τ hτ)) (b4 s hs τ hτ)
    refine this.trans ?_
    rw [← add_mul, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hpow τ hτ)
    rw [hB]; linarith

omit hR'v [CompleteSpace 𝔅] in
theorem continuousOn_ψy : ContinuousOn (fun p : ℝ × ℝ => ψy 𝒬 ℛ' c w p.1 p.2) (Ioo 0 T ×ˢ Icc 0 T) :=
  (continuousOn_apply H.hQc hw).neg.add (continuousOn_apply H.hR'c hc)

omit hR'v [CompleteSpace 𝔅] in
theorem continuousOn_χL : ContinuousOn (fun p : ℝ × ℝ => χL 𝒬 ℛ ℛ' c w p.1 p.2)
    (Ioo 0 T ×ˢ Icc 0 T) :=
  ((continuousOn_apply H.hRc hc).add (continuousOn_apply H.hQc hw)).sub
    (continuousOn_apply H.hR'c hc)

omit hw hR'v [CompleteSpace 𝔅] in
theorem continuousOn_Qc : ContinuousOn (fun p : ℝ × ℝ => 𝒬 p.1 (c p.2)) (Ioo 0 T ×ˢ Icc 0 T) :=
  continuousOn_apply H.hQc hc

omit hw hR'v [CompleteSpace 𝔅] in
theorem continuousOn_Rc : ContinuousOn (fun p : ℝ × ℝ => ℛ p.1 (c p.2)) (Ioo 0 T ×ˢ Icc 0 T) :=
  continuousOn_apply H.hRc hc

/-- **Membership of the Duhamel integral in the graph.** -/
theorem duh_mem (hcw : ∀ s ∈ Icc 0 T, (c s, w s) ∈ 𝒢) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    (duh 𝒬 c t, duhL 𝒬 ℛ ℛ' c w t) ∈ 𝒢 := by
  obtain ⟨B, hB0, b1, -, -, b4⟩ := exists_bounds H hc hw hR'v
  have hI1 : IntervalIntegrable (fun s => 𝒬 (t - s) (c s)) volume 0 t :=
    intervalIntegrable_conv (χ := fun τ s => 𝒬 τ (c s)) H.hβ b1 (continuousOn_Qc H hc) ht
  have hIχ : IntervalIntegrable (fun s => χL 𝒬 ℛ ℛ' c w (t - s) s) volume 0 t :=
    intervalIntegrable_conv H.hβ b4 (continuousOn_χL H hc hw) ht
  have hpt : ∀ s ∈ Ioo 0 t, 𝒬L (t - s) (c s) = χL 𝒬 ℛ ℛ' c w (t - s) s := fun s hs =>
    H.QL_eq ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
      (p := (c s, w s)) (hcw s ⟨hs.1.le, by linarith [hs.2, ht.2]⟩)
  have hae : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ι (0 : ℝ) t →
      χL 𝒬 ℛ ℛ' c w (t - s) s = 𝒬L (t - s) (c s) := by
    filter_upwards [show ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t by rw [ae_iff]; simp] with s hst hs
    rw [uIoc_of_le ht.1.le] at hs
    exact (hpt s ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩).symm
  have hI2 : IntervalIntegrable (fun s => 𝒬L (t - s) (c s)) volume 0 t := by
    exact intervalIntegrable_iff.mpr (Integrable.congr (intervalIntegrable_iff.mp hIχ)
      ((ae_restrict_iff' measurableSet_uIoc).mpr hae))
  have hmem := intervalIntegral_prod_mem 𝒢 H.hG ht.1.le hI1 hI2
    (fun s hs => H.hQG (t - s) ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩ (c s))
  have heq : ∫ s in (0 : ℝ)..t, 𝒬L (t - s) (c s) = duhL 𝒬 ℛ ℛ' c w t :=
    (intervalIntegral.integral_congr_ae (hae.mono fun s hs hs' => (hs hs').symm))
  rw [heq] at hmem
  exact hmem

omit [CompleteSpace 𝔅] in
/-- **Continuity of the `L`-value** on `(0, T)`. -/
theorem continuousOn_duhL : ContinuousOn (duhL 𝒬 ℛ ℛ' c w) (Ioo 0 T) := by
  obtain ⟨B, hB0, -, -, -, b4⟩ := exists_bounds H hc hw hR'v
  have e : duhL 𝒬 ℛ ℛ' c w = VolterraLeibnizBanach.Ψ (χL 𝒬 ℛ ℛ' c w) := rfl
  rw [e]
  exact fun u hu =>
    (VolterraLeibnizBanach.continuousAt_Ψ H.hβ hB0 b4 (continuousOn_χL H hc hw) hu).continuousWithinAt

/-- **Strong derivative of the Duhamel integral**:
`∂_t ∫₀ᵗ Q_{t−s} c_s ds = c_t − L(…) + ∫₀ᵗ R_{t−s} c_s ds`. -/
theorem hasDerivAt_duh (hcw : ∀ s ∈ Icc 0 T, (c s, w s) ∈ 𝒢)
    (h0 : ∀ s ∈ Icc 0 T, Tendsto (fun τ => 𝒬 τ (c s)) (𝓝[>] 0) (𝓝 (c s))) {t : ℝ}
    (ht : t ∈ Ioo 0 T) :
    HasDerivAt (duh 𝒬 c)
      (c t - duhL 𝒬 ℛ ℛ' c w t + ∫ s in (0 : ℝ)..t, ℛ (t - s) (c s)) t := by
  obtain ⟨B, hB0, -, b2, b3, -⟩ := exists_bounds H hc hw hR'v
  have hd : ∀ s ∈ Icc 0 T, ∀ τ ∈ Ioo 0 T,
      HasDerivAt (fun τ => 𝒬 τ (c s)) (ψy 𝒬 ℛ' c w τ s) τ := fun s hs τ hτ =>
    H.hy τ hτ (c s, w s) (hcw s hs)
  have hL := VolterraLeibnizBanach.hasDerivAt_integral (φ := fun τ s => 𝒬 τ (c s))
    (ψ := ψy 𝒬 ℛ' c w) (φ₀ := c) H.hβ hB0 hd h0 b3 (continuousOn_ψy H hc hw) hc ht
  have hIR : IntervalIntegrable (fun s => ℛ (t - s) (c s)) volume 0 t :=
    intervalIntegrable_conv (χ := fun τ s => ℛ τ (c s)) H.hβ b2 (continuousOn_Rc H hc) ht
  have hIψ : IntervalIntegrable (fun s => ψy 𝒬 ℛ' c w (t - s) s) volume 0 t :=
    intervalIntegrable_conv H.hβ b3 (continuousOn_ψy H hc hw) ht
  have e : duhL 𝒬 ℛ ℛ' c w t = (∫ s in (0 : ℝ)..t, ℛ (t - s) (c s)) -
      ∫ s in (0 : ℝ)..t, ψy 𝒬 ℛ' c w (t - s) s := by
    rw [← intervalIntegral.integral_sub hIR hIψ, duhL]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [ψy]
    abel
  refine hL.congr_deriv ?_
  rw [e]
  abel

/-- **R3, abstract form.** If the parametrix column `q_t` lies in the graph with `L`-value `qL_t`,
solves `∂_t q = r_t − qL_t` strongly, and `c` solves the Volterra equation
`c_t = −r_t − ∫₀ᵗ R_{t−s} c_s ds`, then the Levi column `e_t = q_t + ∫₀ᵗ Q_{t−s} c_s ds` lies in the
graph with `L`-value `qL_t + duhL_t` and solves `∂_t e = −L e` strongly. -/
theorem levi_col (hcw : ∀ s ∈ Icc 0 T, (c s, w s) ∈ 𝒢)
    (h0 : ∀ s ∈ Icc 0 T, Tendsto (fun τ => 𝒬 τ (c s)) (𝓝[>] 0) (𝓝 (c s)))
    {q qL r : ℝ → 𝔅} (hq : ∀ t ∈ Ioo 0 T, (q t, qL t) ∈ 𝒢)
    (hqd : ∀ t ∈ Ioo 0 T, HasDerivAt q (r t - qL t) t)
    (hvolt : ∀ t ∈ Ioo 0 T, c t = -r t - ∫ s in (0 : ℝ)..t, ℛ (t - s) (c s))
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    (q t + duh 𝒬 c t, qL t + duhL 𝒬 ℛ ℛ' c w t) ∈ 𝒢 ∧
      HasDerivAt (fun t => q t + duh 𝒬 c t) (-(qL t + duhL 𝒬 ℛ ℛ' c w t)) t := by
  refine ⟨?_, ?_⟩
  · rw [← Prod.mk_add_mk]
    exact 𝒢.add_mem (hq t ht) (duh_mem H hc hw hR'v hcw ht)
  · refine ((hqd t ht).add (hasDerivAt_duh H hc hw hR'v hcw h0 ht)).congr_deriv ?_
    rw [hvolt t ht]
    abel

omit [CompleteSpace 𝔅] in
/-- Continuity of the `L`-value of the Levi column. -/
theorem continuousOn_levi_L {qL : ℝ → 𝔅} (hqL : ContinuousOn qL (Ioo 0 T)) :
    ContinuousOn (fun t => qL t + duhL 𝒬 ℛ ℛ' c w t) (Ioo 0 T) :=
  hqL.add (continuousOn_duhL H hc hw hR'v)

end Main

end Duhamel

end GraphDuhamel

end IndexTheory
