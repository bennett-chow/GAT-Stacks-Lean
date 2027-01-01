import IndexTheory.Analysis.LeviL2
import IndexTheory.Analysis.McKeanSingerMultiplicity
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# McKean–Singer for the Levi heat kernels

Two Levi heat kernels `E⁺`, `E⁻` (for instance on `Ω⁺`, `Ω⁻` over `K`) with their concrete inputs
(`LeviHeat.CoreHyp`, positive-definite fibre pairings, `L²`-dense cores) define injective compact
self-adjoint heat operators `P^±_τ` on `L²` for `0 < τ < T/2`. If `P⁺_τ` and `P⁻_τ` admit injective
intertwiners between their eigenspaces for eigenvalues `μ ∉ {0, 1}` (`Intertwiners`, the output of S6),
then
`∫ tr E⁺_τ(x, x) dμ − ∫ tr E⁻_τ(x, x) dμ = ind_heat := dim {P⁺_τ f = f} − dim {P⁻_τ f = f}`.
-/

noncomputable section

open Set Filter Topology MeasureTheory Module.End
open scoped BoundedContinuousFunction InnerProductSpace

namespace IndexTheory

namespace LeviMcKeanSinger

open FibreTransport LeviL2

/-- **The S6 interface**: injective linear maps between the eigenspaces of two operators, in both
directions, for every eigenvalue `μ ∉ {0, 1}`. -/
structure Intertwiners {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] (T₁ : H₁ →L[ℝ] H₁) (T₂ : H₂ →L[ℝ] H₂) :
    Prop where
  fwd : ∀ μ : ℝ, μ ≠ 0 → μ ≠ 1 → ∃ D : eigenspace T₁.toLinearMap μ →ₗ[ℝ] eigenspace T₂.toLinearMap μ,
    Function.Injective D
  bwd : ∀ μ : ℝ, μ ≠ 0 → μ ≠ 1 → ∃ D : eigenspace T₂.toLinearMap μ →ₗ[ℝ] eigenspace T₁.toLinearMap μ,
    Function.Injective D

/-- The heat index `dim {T₁ f = f} − dim {T₂ f = f}`. -/
def indHeat {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] (T₁ : H₁ →L[ℝ] H₁) (T₂ : H₂ →L[ℝ] H₂) : ℤ :=
  (Module.finrank ℝ (eigenspace T₁.toLinearMap 1) : ℤ) - Module.finrank ℝ (eigenspace T₂.toLinearMap 1)

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

omit [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X] in
/-- `L²` density of the core gives the separation field `hsep` of `LeviHeat.CoreHyp`. -/
theorem hsep_of_dense [μ.IsOpenPosMeasure] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {P : X → V →L[ℝ] V →L[ℝ] ℝ} (hP : PosPairing P)
    {S : Set ((X →ᵇ V) × (X →ᵇ V))}
    (hdense : ∀ f : Lp (Fib V) 2 μ, (∀ p ∈ S,
      ⟪f, BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ (bcfB hP p.1)⟫_ℝ = 0) → f = 0) :
    ∀ v : X →ᵇ V, (∀ p ∈ S, ∫ x, P x (v x) (p.1 x) ∂μ = 0) → v = 0 := by
  intro v hv
  have h0 : BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ (bcfB hP v) = 0 := by
    refine hdense _ fun p hp => ?_
    rw [MeasureTheory.L2.inner_def, ← hv p hp]
    refine integral_congr_ae ?_
    filter_upwards [BoundedContinuousFunction.coeFn_toLp (E := Fib V) 2 μ ℝ (bcfB hP v),
      BoundedContinuousFunction.coeFn_toLp (E := Fib V) 2 μ ℝ (bcfB hP p.1)] with x h1 h2
    rw [h1, h2, bcfB_apply, bcfB_apply]
    exact inner_B hP x _ _
  have h1 : bcfB hP v = 0 := by
    have := (BoundedContinuousFunction.toLp_inj (E := Fib V) (p := 2) μ (𝕜 := ℝ)
      (f := bcfB hP v) (g := 0)).mp (by rw [h0, map_zero])
    exact this
  refine BoundedContinuousFunction.ext fun x => ?_
  have h2 : B hP x (v x) = B hP x 0 := by
    rw [map_zero]
    exact congrArg (fun F : X →ᵇ Fib V => F x) h1
  exact B_injective hP x h2

variable {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  {P₁ : X → V₁ →L[ℝ] V₁ →L[ℝ] ℝ} {P₂ : X → V₂ →L[ℝ] V₂ →L[ℝ] ℝ}
  {Q₁ R₁ QL₁ R'₁ RL₁ : ℝ → X → X → (V₁ →L[ℝ] V₁)} {Q₂ R₂ QL₂ R'₂ RL₂ : ℝ → X → X → (V₂ →L[ℝ] V₂)}
  {T₁ A₁ a₁ β₁ A'₁ T₂ A₂ a₂ β₂ A'₂ : ℝ}
  {S₁ : Set ((X →ᵇ V₁) × (X →ᵇ V₁))} {S₂ : Set ((X →ᵇ V₂) × (X →ᵇ V₂))}

/-- The diagonal sums of a heat operator over every countable Hilbert basis. -/
theorem hasSum_heatOp' {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {P : X → V →L[ℝ] V →L[ℝ] ℝ} (hP : PosPairing P) {Q R QL R' RL : ℝ → X → X → (V →L[ℝ] V)}
    {T A a β A' : ℝ} {S : Set ((X →ᵇ V) × (X →ᵇ V))}
    (H : Volterra.ParametrixHyp μ Q R T A a β) (D : LeviHeat.CoreHyp μ H P QL R' RL S A')
    {τ : ℝ} (hτ : τ ∈ Ioo 0 (T / 2)) (hτT : τ ∈ Ioo 0 T)
    (ι : Type) [Countable ι] (e : HilbertBasis ι ℝ (Lp (Fib V) 2 μ)) :
    HasSum (fun i => ⟪heatOp μ hP H hτT (e i), e i⟫_ℝ)
      (∫ x, LinearMap.trace ℝ V (Volterra.levi μ Q R H.hRc τ x x).toLinearMap ∂μ) := by
  have hhalf : τ / 2 + τ / 2 = τ := add_halves τ
  have h2 : τ / 2 + τ / 2 ∈ Ioo 0 T := by rw [hhalf]; exact hτT
  have h := hasSum_heatOp μ hP H D (half_pos hτ.1) (by rw [hhalf]; exact hτ.2) h2 e
  rw [heatOp_congr μ hP H hhalf h2 hτT] at h
  simp only [hhalf] at h
  exact h

/-- **McKean–Singer for the Levi heat kernels.** -/
theorem mckean_singer (hP₁ : PosPairing P₁) (hP₂ : PosPairing P₂)
    (H₁ : Volterra.ParametrixHyp μ Q₁ R₁ T₁ A₁ a₁ β₁) (D₁ : LeviHeat.CoreHyp μ H₁ P₁ QL₁ R'₁ RL₁ S₁ A'₁)
    (H₂ : Volterra.ParametrixHyp μ Q₂ R₂ T₂ A₂ a₂ β₂) (D₂ : LeviHeat.CoreHyp μ H₂ P₂ QL₂ R'₂ RL₂ S₂ A'₂)
    (hdense₁ : ∀ f : Lp (Fib V₁) 2 μ, (∀ p ∈ S₁,
      ⟪f, BoundedContinuousFunction.toLp (E := Fib V₁) 2 μ ℝ (bcfB hP₁ p.1)⟫_ℝ = 0) → f = 0)
    (hdense₂ : ∀ f : Lp (Fib V₂) 2 μ, (∀ p ∈ S₂,
      ⟪f, BoundedContinuousFunction.toLp (E := Fib V₂) 2 μ ℝ (bcfB hP₂ p.1)⟫_ℝ = 0) → f = 0)
    {τ : ℝ} (hτ₁ : τ ∈ Ioo 0 (T₁ / 2)) (hτ₂ : τ ∈ Ioo 0 (T₂ / 2))
    (hτT₁ : τ ∈ Ioo 0 T₁) (hτT₂ : τ ∈ Ioo 0 T₂)
    (hint : Intertwiners (heatOp μ hP₁ H₁ hτT₁) (heatOp μ hP₂ H₂ hτT₂)) :
    (∫ x, LinearMap.trace ℝ V₁ (Volterra.levi μ Q₁ R₁ H₁.hRc τ x x).toLinearMap ∂μ) -
      ∫ x, LinearMap.trace ℝ V₂ (Volterra.levi μ Q₂ R₂ H₂.hRc τ x x).toLinearMap ∂μ =
      (indHeat (heatOp μ hP₁ H₁ hτT₁) (heatOp μ hP₂ H₂ hτT₂) : ℝ) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have hc₁ := heatOp_isCompact μ hP₁ H₁ hτT₁
  have hc₂ := heatOp_isCompact μ hP₂ H₂ hτT₂
  have hi₁ := heatOp_injective μ hP₁ H₁ D₁ hdense₁ hτ₁ hτT₁
  have hi₂ := heatOp_injective μ hP₂ H₂ D₂ hdense₂ hτ₂ hτT₂
  have h := AbstractMSMult.trace_sub_eq_of_finrank_eq hc₁
    (heatOp_isSelfAdjoint μ hP₁ H₁ D₁ hτ₁ hτT₁) hi₁ hc₂
    (heatOp_isSelfAdjoint μ hP₂ H₂ D₂ hτ₂ hτT₂) hi₂
    (fun ι _ e => hasSum_heatOp' μ hP₁ H₁ D₁ hτ₁ hτT₁ ι e)
    (fun ι _ e => hasSum_heatOp' μ hP₂ H₂ D₂ hτ₂ hτT₂ ι e) ?_
  · simp only [h, indHeat, Int.cast_sub, Int.cast_natCast]
  · intro m hm1
    by_cases h0 : m = 0
    · subst h0
      rw [eigenspace_zero, eigenspace_zero, LinearMap.ker_eq_bot.mpr hi₁,
        LinearMap.ker_eq_bot.mpr hi₂, finrank_bot, finrank_bot]
    · have := ContinuousLinearMap.finite_dimensional_eigenspace hc₁ m h0
      have := ContinuousLinearMap.finite_dimensional_eigenspace hc₂ m h0
      obtain ⟨D, hD⟩ := hint.fwd m h0 hm1
      obtain ⟨D', hD'⟩ := hint.bwd m h0 hm1
      exact le_antisymm (LinearMap.finrank_le_finrank_of_injective hD)
        (LinearMap.finrank_le_finrank_of_injective hD')

end LeviMcKeanSinger

end IndexTheory
