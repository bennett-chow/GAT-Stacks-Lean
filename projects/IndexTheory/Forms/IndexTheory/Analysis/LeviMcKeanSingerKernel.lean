import IndexTheory.Analysis.LeviHeatSmallTime
import IndexTheory.Analysis.McKeanSingerKernel

/-!
# McKean–Singer for the Levi heat kernels, without `L²` density

The versions of `LeviMcKeanSinger.mckean_singer`, `mckean_singer_dyadic` and `indHeat_eq_limit`
with no density hypothesis on the cores. The heat operators need not be injective: their kernels
add `0` to the trace and are not fixed vectors (`AbstractMSKer.trace_sub_eq_of_finrank_eq`).
This covers degenerate fibre data, e.g. kernels that vanish on a subbundle.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped BoundedContinuousFunction InnerProductSpace

namespace IndexTheory

namespace LeviMSKer

open FibreTransport LeviL2
open LeviMcKeanSinger (Intertwiners indHeat pow_mem hasSum_heatOp' indHeat_dyadic eq_of_dyadic
  tendsto_trace_levi_sub_trace_parametrix)

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  {P₁ : X → V₁ →L[ℝ] V₁ →L[ℝ] ℝ} {P₂ : X → V₂ →L[ℝ] V₂ →L[ℝ] ℝ}
  {Q₁ R₁ QL₁ R'₁ RL₁ : ℝ → X → X → (V₁ →L[ℝ] V₁)} {Q₂ R₂ QL₂ R'₂ RL₂ : ℝ → X → X → (V₂ →L[ℝ] V₂)}
  {T₁ A₁ a₁ β₁ A'₁ T₂ A₂ a₂ β₂ A'₂ : ℝ}
  {S₁ : Set ((X →ᵇ V₁) × (X →ᵇ V₁))} {S₂ : Set ((X →ᵇ V₂) × (X →ᵇ V₂))}

/-- **McKean–Singer for the Levi heat kernels**, with no density or injectivity hypothesis. -/
theorem mckean_singer (hP₁ : PosPairing P₁) (hP₂ : PosPairing P₂)
    (H₁ : Volterra.ParametrixHyp μ Q₁ R₁ T₁ A₁ a₁ β₁)
    (D₁ : LeviHeat.CoreHyp μ H₁ P₁ QL₁ R'₁ RL₁ S₁ A'₁)
    (H₂ : Volterra.ParametrixHyp μ Q₂ R₂ T₂ A₂ a₂ β₂)
    (D₂ : LeviHeat.CoreHyp μ H₂ P₂ QL₂ R'₂ RL₂ S₂ A'₂)
    {τ : ℝ} (hτ₁ : τ ∈ Ioo 0 (T₁ / 2)) (hτ₂ : τ ∈ Ioo 0 (T₂ / 2))
    (hτT₁ : τ ∈ Ioo 0 T₁) (hτT₂ : τ ∈ Ioo 0 T₂)
    (hint : Intertwiners (heatOp μ hP₁ H₁ hτT₁) (heatOp μ hP₂ H₂ hτT₂)) :
    (∫ x, LinearMap.trace ℝ V₁ (Volterra.levi μ Q₁ R₁ H₁.hRc τ x x).toLinearMap ∂μ) -
      ∫ x, LinearMap.trace ℝ V₂ (Volterra.levi μ Q₂ R₂ H₂.hRc τ x x).toLinearMap ∂μ =
      (indHeat (heatOp μ hP₁ H₁ hτT₁) (heatOp μ hP₂ H₂ hτT₂) : ℝ) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have h := AbstractMSKer.trace_sub_eq_of_intertwiners (heatOp_isCompact μ hP₁ H₁ hτT₁)
    (heatOp_isSelfAdjoint μ hP₁ H₁ D₁ hτ₁ hτT₁) (heatOp_isCompact μ hP₂ H₂ hτT₂)
    (heatOp_isSelfAdjoint μ hP₂ H₂ D₂ hτ₂ hτT₂)
    (fun ι _ e => hasSum_heatOp' μ hP₁ H₁ D₁ hτ₁ hτT₁ ι e)
    (fun ι _ e => hasSum_heatOp' μ hP₂ H₂ D₂ hτ₂ hτT₂ ι e) hint.fwd hint.bwd
  simp only [h, indHeat, Int.cast_sub, Int.cast_natCast]

/-- **McKean–Singer along the dyadic times `τ/2ⁿ`**, with no density hypothesis. -/
theorem mckean_singer_dyadic (hP₁ : PosPairing P₁) (hP₂ : PosPairing P₂)
    (H₁ : Volterra.ParametrixHyp μ Q₁ R₁ T₁ A₁ a₁ β₁)
    (D₁ : LeviHeat.CoreHyp μ H₁ P₁ QL₁ R'₁ RL₁ S₁ A'₁)
    (H₂ : Volterra.ParametrixHyp μ Q₂ R₂ T₂ A₂ a₂ β₂)
    (D₂ : LeviHeat.CoreHyp μ H₂ P₂ QL₂ R'₂ RL₂ S₂ A'₂)
    {τ : ℝ} (hτ₁ : τ ∈ Ioo 0 (T₁ / 2)) (hτ₂ : τ ∈ Ioo 0 (T₂ / 2)) (hτT₁ : τ ∈ Ioo 0 T₁)
    (hτT₂ : τ ∈ Ioo 0 T₂)
    (hint : ∀ n : ℕ, Intertwiners (heatOp μ hP₁ H₁ (pow_mem hτT₁ n))
      (heatOp μ hP₂ H₂ (pow_mem hτT₂ n)))
    (n : ℕ) :
    (∫ x, LinearMap.trace ℝ V₁ (Volterra.levi μ Q₁ R₁ H₁.hRc (τ / 2 ^ n) x x).toLinearMap ∂μ) -
      ∫ x, LinearMap.trace ℝ V₂ (Volterra.levi μ Q₂ R₂ H₂.hRc (τ / 2 ^ n) x x).toLinearMap ∂μ =
      (indHeat (heatOp μ hP₁ H₁ hτT₁) (heatOp μ hP₂ H₂ hτT₂) : ℝ) := by
  rw [mckean_singer μ hP₁ hP₂ H₁ D₁ H₂ D₂ (pow_mem hτ₁ n) (pow_mem hτ₂ n)
    (pow_mem hτT₁ n) (pow_mem hτT₂ n) (hint n),
    indHeat_dyadic μ hP₁ hP₂ H₁ D₁ H₂ D₂ hτ₁ hτ₂ hτT₁ hτT₂ n]

/-- **The A4 link**, with no density hypothesis: if the parametrix trace difference tends to `L`
as `t → 0⁺`, then the heat index is `L`. -/
theorem indHeat_eq_limit (hP₁ : PosPairing P₁) (hP₂ : PosPairing P₂)
    (H₁ : Volterra.ParametrixHyp μ Q₁ R₁ T₁ A₁ a₁ β₁)
    (D₁ : LeviHeat.CoreHyp μ H₁ P₁ QL₁ R'₁ RL₁ S₁ A'₁)
    (H₂ : Volterra.ParametrixHyp μ Q₂ R₂ T₂ A₂ a₂ β₂)
    (D₂ : LeviHeat.CoreHyp μ H₂ P₂ QL₂ R'₂ RL₂ S₂ A'₂)
    {τ : ℝ} (hτ₁ : τ ∈ Ioo 0 (T₁ / 2)) (hτ₂ : τ ∈ Ioo 0 (T₂ / 2)) (hτT₁ : τ ∈ Ioo 0 T₁)
    (hτT₂ : τ ∈ Ioo 0 T₂)
    (hint : ∀ n : ℕ, Intertwiners (heatOp μ hP₁ H₁ (pow_mem hτT₁ n))
      (heatOp μ hP₂ H₂ (pow_mem hτT₂ n)))
    {L : ℝ}
    (hQlim : Tendsto (fun t => (∫ x, LinearMap.trace ℝ V₁ (Q₁ t x x).toLinearMap ∂μ) -
      ∫ x, LinearMap.trace ℝ V₂ (Q₂ t x x).toLinearMap ∂μ) (𝓝[>] 0) (𝓝 L)) :
    (indHeat (heatOp μ hP₁ H₁ hτT₁) (heatOp μ hP₂ H₂ hτT₂) : ℝ) = L := by
  set F : ℝ → ℝ := fun t =>
    (∫ x, LinearMap.trace ℝ V₁ (Volterra.levi μ Q₁ R₁ H₁.hRc t x x).toLinearMap ∂μ) -
      ∫ x, LinearMap.trace ℝ V₂ (Volterra.levi μ Q₂ R₂ H₂.hRc t x x).toLinearMap ∂μ with hF
  have hFlim : Tendsto F (𝓝[>] 0) (𝓝 L) := by
    have h := ((tendsto_trace_levi_sub_trace_parametrix μ H₁).sub
      (tendsto_trace_levi_sub_trace_parametrix μ H₂)).add hQlim
    rw [sub_zero, zero_add] at h
    refine h.congr fun t => ?_
    rw [hF]
    ring
  exact eq_of_dyadic hτT₁.1 (fun n => mckean_singer_dyadic μ hP₁ hP₂ H₁ D₁ H₂ D₂
    hτ₁ hτ₂ hτT₁ hτT₂ hint n) hFlim

end LeviMSKer

end IndexTheory
