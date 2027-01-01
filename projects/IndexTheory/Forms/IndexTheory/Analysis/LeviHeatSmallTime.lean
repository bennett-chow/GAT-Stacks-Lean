import IndexTheory.Analysis.LeviHeatIndexScale

/-!
# The small-time interface (A4) for the Levi heat index

`‖E_t − Q_t‖ ≤ C t^(1+a−β)` (`ParametrixHyp.exists_norm_levi_sub_le`) makes the diagonal trace
integrals of the Levi kernel and of the parametrix agree as `t → 0⁺`. Combined with McKean–Singer
along the dyadic times `τ/2ⁿ` (`mckean_singer_dyadic`), the heat index is the small-time limit of the
**parametrix** trace difference:
`ind_heat = lim_{t→0⁺} (∫ tr Q⁺_t(x, x) dμ − ∫ tr Q⁻_t(x, x) dμ)`, whenever that limit exists. The value of
the limit (interior and collar pieces) is the input A4 supplies.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped BoundedContinuousFunction InnerProductSpace

namespace IndexTheory

namespace LeviMcKeanSinger

open FibreTransport LeviL2

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- The trace as a continuous linear functional on `V →L V`. -/
def traceCLM (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    (V →L[ℝ] V) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ V).comp (ContinuousLinearMap.coeLM ℝ (M := V) (N₃ := V)))

theorem traceCLM_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (f : V →L[ℝ] V) : traceCLM V f = LinearMap.trace ℝ V f.toLinearMap := rfl

/-- **The Levi and parametrix diagonal trace integrals agree as `t → 0⁺`.** -/
theorem tendsto_trace_levi_sub_trace_parametrix {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {Q R : ℝ → X → X → (V →L[ℝ] V)} {T A a β : ℝ}
    (H : Volterra.ParametrixHyp μ Q R T A a β) :
    Tendsto (fun t => (∫ x, LinearMap.trace ℝ V (Volterra.levi μ Q R H.hRc t x x).toLinearMap ∂μ) -
      ∫ x, LinearMap.trace ℝ V (Q t x x).toLinearMap ∂μ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := H.exists_norm_levi_sub_le μ
  have hT := H.hT
  have hβ1 := H.hβ1
  have ha := H.ha
  set K := μ.real univ * ‖traceCLM V‖ * C with hK
  have hpow : Tendsto (fun t : ℝ => t ^ (1 + a - β)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 + a - β) (Or.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith)] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hbd : Tendsto (fun t : ℝ => K * t ^ (1 + a - β)) (𝓝[>] 0) (𝓝 0) := by
    have := hpow.const_mul K
    rwa [mul_zero] at this
  refine squeeze_zero_norm' ?_ hbd
  filter_upwards [Ioo_mem_nhdsGT hT] with t ht
  have htI : t ∈ Ioc 0 T := ⟨ht.1, ht.2.le⟩
  have hEc : Continuous fun x => Volterra.levi μ Q R H.hRc t x x :=
    (H.continuousOn_levi μ).comp_continuous (f := fun x : X => ((t, x, x) : ℝ × X × X))
      (continuous_const.prodMk (continuous_id.prodMk continuous_id)) (fun _ => ⟨ht, mem_univ _⟩)
  have hQc : Continuous fun x => Q t x x :=
    H.hQc.comp_continuous (f := fun x : X => ((t, x, x) : ℝ × X × X))
      (continuous_const.prodMk (continuous_id.prodMk continuous_id)) (fun _ => ⟨ht.1, mem_univ _⟩)
  have hi1 : Integrable (fun x => LinearMap.trace ℝ V (Volterra.levi μ Q R H.hRc t x x).toLinearMap)
      μ := integrable_of_continuous'' μ ((traceCLM V).continuous.comp hEc)
  have hi2 : Integrable (fun x => LinearMap.trace ℝ V (Q t x x).toLinearMap) μ :=
    integrable_of_continuous'' μ ((traceCLM V).continuous.comp hQc)
  have e : (∫ x, LinearMap.trace ℝ V (Volterra.levi μ Q R H.hRc t x x).toLinearMap ∂μ) -
      ∫ x, LinearMap.trace ℝ V (Q t x x).toLinearMap ∂μ =
      ∫ x, traceCLM V (Volterra.levi μ Q R H.hRc t x x - Q t x x) ∂μ := by
    rw [← integral_sub hi1 hi2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [map_sub, traceCLM_apply]
  rw [e]
  refine (norm_integral_le_of_norm_le_const (C := ‖traceCLM V‖ * (C * t ^ (1 + a - β)))
    (Eventually.of_forall fun x => ?_)).trans (le_of_eq (by rw [hK]; ring))
  exact ((traceCLM V).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hC t htI x x) (norm_nonneg _))

/-- A constant along `τ/2ⁿ` that equals a function with a limit at `0⁺` is that limit. -/
theorem eq_of_dyadic {τ c L : ℝ} (hτ : 0 < τ) {F : ℝ → ℝ} (hF : ∀ n : ℕ, F (τ / 2 ^ n) = c)
    (hlim : Tendsto F (𝓝[>] 0) (𝓝 L)) : c = L := by
  have hs : Tendsto (fun n : ℕ => τ / 2 ^ n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n =>
      div_pos hτ (pow_pos two_pos n)⟩
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul τ
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    rw [one_div_pow, mul_one_div]
  have h := hlim.comp hs
  have h' : Tendsto (fun n : ℕ => F (τ / 2 ^ n)) atTop (𝓝 c) := by
    simp only [hF]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique h' h

variable {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  {P₁ : X → V₁ →L[ℝ] V₁ →L[ℝ] ℝ} {P₂ : X → V₂ →L[ℝ] V₂ →L[ℝ] ℝ}
  {Q₁ R₁ QL₁ R'₁ RL₁ : ℝ → X → X → (V₁ →L[ℝ] V₁)} {Q₂ R₂ QL₂ R'₂ RL₂ : ℝ → X → X → (V₂ →L[ℝ] V₂)}
  {T₁ A₁ a₁ β₁ A'₁ T₂ A₂ a₂ β₂ A'₂ : ℝ}
  {S₁ : Set ((X →ᵇ V₁) × (X →ᵇ V₁))} {S₂ : Set ((X →ᵇ V₂) × (X →ᵇ V₂))}

/-- **The A4 link**: if the parametrix trace difference has a limit `L` as `t → 0⁺`, then the heat index
is `L`. -/
theorem indHeat_eq_limit (hP₁ : PosPairing P₁) (hP₂ : PosPairing P₂)
    (H₁ : Volterra.ParametrixHyp μ Q₁ R₁ T₁ A₁ a₁ β₁)
    (D₁ : LeviHeat.CoreHyp μ H₁ P₁ QL₁ R'₁ RL₁ S₁ A'₁)
    (H₂ : Volterra.ParametrixHyp μ Q₂ R₂ T₂ A₂ a₂ β₂)
    (D₂ : LeviHeat.CoreHyp μ H₂ P₂ QL₂ R'₂ RL₂ S₂ A'₂)
    (hdense₁ : ∀ f : Lp (Fib V₁) 2 μ, (∀ p ∈ S₁,
      ⟪f, BoundedContinuousFunction.toLp (E := Fib V₁) 2 μ ℝ (bcfB hP₁ p.1)⟫_ℝ = 0) → f = 0)
    (hdense₂ : ∀ f : Lp (Fib V₂) 2 μ, (∀ p ∈ S₂,
      ⟪f, BoundedContinuousFunction.toLp (E := Fib V₂) 2 μ ℝ (bcfB hP₂ p.1)⟫_ℝ = 0) → f = 0)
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
  exact eq_of_dyadic hτT₁.1 (fun n => mckean_singer_dyadic μ hP₁ hP₂ H₁ D₁ H₂ D₂ hdense₁ hdense₂
    hτ₁ hτ₂ hτT₁ hτT₂ hint n) hFlim
end LeviMcKeanSinger

end IndexTheory
