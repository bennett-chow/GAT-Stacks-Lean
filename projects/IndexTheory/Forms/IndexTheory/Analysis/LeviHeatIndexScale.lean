import IndexTheory.Analysis.LeviMcKeanSinger

/-!
# The heat index does not change when the time is halved

For the Levi heat operators, `{P_τ f = f} = {P_{τ/2} f = f}`: if `P_τ f = f` then `g = P_{τ/2} f − f`
satisfies `P_{τ/2} g = −g`, and `P_{τ/2} = P_{τ/4}²` is positive, so `g = 0`. Hence `ind_heat` is the
same at `τ` and `τ/2ⁿ`, and the McKean–Singer identity holds along `τ/2ⁿ → 0` with a constant right
side. This is the form the small-time limit (A4) consumes.
-/

noncomputable section

open Set Filter Topology MeasureTheory Module.End
open scoped BoundedContinuousFunction InnerProductSpace

namespace IndexTheory

namespace LeviMcKeanSinger

open FibreTransport LeviL2

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {P : X → V →L[ℝ] V →L[ℝ] ℝ} (hP : PosPairing P) {Q R QL R' RL : ℝ → X → X → (V →L[ℝ] V)}
  {T A a β A' : ℝ} {S : Set ((X →ᵇ V) × (X →ᵇ V))}

theorem mem_Ioo_half {τ T : ℝ} (hτ : τ ∈ Ioo 0 T) : τ / 2 ∈ Ioo 0 T :=
  ⟨half_pos hτ.1, (half_lt_self hτ.1).trans hτ.2⟩

/-- The heat operators are positive. -/
theorem heatOp_inner_self_nonneg (H : Volterra.ParametrixHyp μ Q R T A a β)
    (D : LeviHeat.CoreHyp μ H P QL R' RL S A') {σ : ℝ} (hσ : σ ∈ Ioo 0 (T / 2))
    (hσT : σ ∈ Ioo 0 T) (g : Lp (Fib V) 2 μ) : 0 ≤ ⟪heatOp μ hP H hσT g, g⟫_ℝ := by
  have hT := H.hT
  have hq : σ / 2 ∈ Ioo 0 T := mem_Ioo_half hσT
  have hq2 : σ / 2 ∈ Ioo 0 (T / 2) := mem_Ioo_half hσ
  have hhalf : σ / 2 + σ / 2 = σ := add_halves σ
  have h2 : σ / 2 + σ / 2 ∈ Ioo 0 T := by rw [hhalf]; exact hσT
  rw [← heatOp_congr μ hP H hhalf h2 hσT,
    heatOp_double μ hP H D (half_pos hσ.1) (by rw [hhalf]; exact hσ.2) hq h2,
    ContinuousLinearMap.comp_apply]
  have hsym := KernelOp.kernelOp_isSymmetric μ (continuous_kE μ hP H hq) (kE_symm μ hP H D hq2)
  have e : ⟪heatOp μ hP H hq (heatOp μ hP H hq g), g⟫_ℝ =
      ⟪heatOp μ hP H hq g, heatOp μ hP H hq g⟫_ℝ := hsym _ _
  rw [e]
  exact real_inner_self_nonneg

/-- **Fixed vectors at time `τ` are fixed at time `τ/2`, and conversely.** -/
theorem fixed_iff_half (H : Volterra.ParametrixHyp μ Q R T A a β)
    (D : LeviHeat.CoreHyp μ H P QL R' RL S A') {τ : ℝ} (hτ : τ ∈ Ioo 0 (T / 2))
    (hτT : τ ∈ Ioo 0 T) (f : Lp (Fib V) 2 μ) :
    heatOp μ hP H hτT f = f ↔ heatOp μ hP H (mem_Ioo_half hτT) f = f := by
  have hhalf : τ / 2 + τ / 2 = τ := add_halves τ
  have h2 : τ / 2 + τ / 2 ∈ Ioo 0 T := by rw [hhalf]; exact hτT
  have hd : heatOp μ hP H hτT = (heatOp μ hP H (mem_Ioo_half hτT)).comp
      (heatOp μ hP H (mem_Ioo_half hτT)) := by
    rw [← heatOp_congr μ hP H hhalf h2 hτT]
    exact heatOp_double μ hP H D (half_pos hτ.1) (by rw [hhalf]; exact hτ.2) _ h2
  set U := heatOp μ hP H (mem_Ioo_half hτT) with hU
  rw [hd, ContinuousLinearMap.comp_apply]
  constructor
  · intro hf
    set g := U f - f with hg
    have hUg : U g = -g := by
      rw [hg, map_sub, hf]
      abel
    have hnn := heatOp_inner_self_nonneg μ hP H D (mem_Ioo_half hτ) (mem_Ioo_half hτT) g
    rw [← hU, hUg, inner_neg_left, real_inner_self_eq_norm_sq] at hnn
    have h0 : ‖g‖ = 0 := by nlinarith [norm_nonneg g]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  · intro hf
    rw [hf, hf]

/-- The fixed spaces at `τ` and `τ/2` coincide. -/
theorem eigenspace_one_half (H : Volterra.ParametrixHyp μ Q R T A a β)
    (D : LeviHeat.CoreHyp μ H P QL R' RL S A') {τ : ℝ} (hτ : τ ∈ Ioo 0 (T / 2))
    (hτT : τ ∈ Ioo 0 T) :
    eigenspace (heatOp μ hP H hτT).toLinearMap 1 =
      eigenspace (heatOp μ hP H (mem_Ioo_half hτT)).toLinearMap 1 := by
  ext f
  rw [mem_eigenspace_iff, mem_eigenspace_iff, one_smul]
  exact fixed_iff_half μ hP H D hτ hτT f

variable {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  {P₂ : X → V₂ →L[ℝ] V₂ →L[ℝ] ℝ} (hP₂ : PosPairing P₂) {Q₂ R₂ QL₂ R'₂ RL₂ : ℝ → X → X → (V₂ →L[ℝ] V₂)}
  {T₂ A₂ a₂ β₂ A'₂ : ℝ} {S₂ : Set ((X →ᵇ V₂) × (X →ᵇ V₂))}

/-- **`ind_heat` is unchanged when the time is halved.** -/
theorem indHeat_half (H : Volterra.ParametrixHyp μ Q R T A a β)
    (D : LeviHeat.CoreHyp μ H P QL R' RL S A')
    (H₂ : Volterra.ParametrixHyp μ Q₂ R₂ T₂ A₂ a₂ β₂)
    (D₂ : LeviHeat.CoreHyp μ H₂ P₂ QL₂ R'₂ RL₂ S₂ A'₂) {τ : ℝ}
    (hτ : τ ∈ Ioo 0 (T / 2)) (hτ₂ : τ ∈ Ioo 0 (T₂ / 2)) (hτT : τ ∈ Ioo 0 T)
    (hτT₂ : τ ∈ Ioo 0 T₂) :
    indHeat (heatOp μ hP H hτT) (heatOp μ hP₂ H₂ hτT₂) =
      indHeat (heatOp μ hP H (mem_Ioo_half hτT)) (heatOp μ hP₂ H₂ (mem_Ioo_half hτT₂)) := by
  rw [indHeat, indHeat, eigenspace_one_half μ hP H D hτ hτT,
    eigenspace_one_half μ hP₂ H₂ D₂ hτ₂ hτT₂]

theorem pow_mem {τ T : ℝ} (hτ : τ ∈ Ioo 0 T) (n : ℕ) : τ / 2 ^ n ∈ Ioo 0 T :=
  ⟨div_pos hτ.1 (pow_pos two_pos n),
    (div_le_self hτ.1.le (one_le_pow₀ one_le_two)).trans_lt hτ.2⟩

/-- **`ind_heat` is the same at all dyadic times `τ/2ⁿ`.** -/
theorem indHeat_dyadic (H : Volterra.ParametrixHyp μ Q R T A a β)
    (D : LeviHeat.CoreHyp μ H P QL R' RL S A')
    (H₂ : Volterra.ParametrixHyp μ Q₂ R₂ T₂ A₂ a₂ β₂)
    (D₂ : LeviHeat.CoreHyp μ H₂ P₂ QL₂ R'₂ RL₂ S₂ A'₂) {τ : ℝ}
    (hτ : τ ∈ Ioo 0 (T / 2)) (hτ₂ : τ ∈ Ioo 0 (T₂ / 2)) (hτT : τ ∈ Ioo 0 T)
    (hτT₂ : τ ∈ Ioo 0 T₂) (n : ℕ) :
    indHeat (heatOp μ hP H (pow_mem hτT n)) (heatOp μ hP₂ H₂ (pow_mem hτT₂ n)) =
      indHeat (heatOp μ hP H hτT) (heatOp μ hP₂ H₂ hτT₂) := by
  induction n with
  | zero =>
    rw [heatOp_congr μ hP H (by simp : τ / 2 ^ 0 = τ) _ hτT,
      heatOp_congr μ hP₂ H₂ (by simp : τ / 2 ^ 0 = τ) _ hτT₂]
  | succ n ih =>
    have e : τ / 2 ^ (n + 1) = τ / 2 ^ n / 2 := by rw [pow_succ, div_div]
    rw [heatOp_congr μ hP H e _ (mem_Ioo_half (pow_mem hτT n)),
      heatOp_congr μ hP₂ H₂ e _ (mem_Ioo_half (pow_mem hτT₂ n)),
      ← indHeat_half μ hP hP₂ H D H₂ D₂ (pow_mem hτ n) (pow_mem hτ₂ n) (pow_mem hτT n)
        (pow_mem hτT₂ n), ih]

/-- **McKean–Singer along the dyadic times `τ/2ⁿ`, with a constant right side.** -/
theorem mckean_singer_dyadic (H : Volterra.ParametrixHyp μ Q R T A a β)
    (D : LeviHeat.CoreHyp μ H P QL R' RL S A')
    (H₂ : Volterra.ParametrixHyp μ Q₂ R₂ T₂ A₂ a₂ β₂)
    (D₂ : LeviHeat.CoreHyp μ H₂ P₂ QL₂ R'₂ RL₂ S₂ A'₂)
    (hdense : ∀ f : Lp (Fib V) 2 μ, (∀ p ∈ S,
      ⟪f, BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ (bcfB hP p.1)⟫_ℝ = 0) → f = 0)
    (hdense₂ : ∀ f : Lp (Fib V₂) 2 μ, (∀ p ∈ S₂,
      ⟪f, BoundedContinuousFunction.toLp (E := Fib V₂) 2 μ ℝ (bcfB hP₂ p.1)⟫_ℝ = 0) → f = 0)
    {τ : ℝ} (hτ : τ ∈ Ioo 0 (T / 2)) (hτ₂ : τ ∈ Ioo 0 (T₂ / 2)) (hτT : τ ∈ Ioo 0 T)
    (hτT₂ : τ ∈ Ioo 0 T₂)
    (hint : ∀ n : ℕ, Intertwiners (heatOp μ hP H (pow_mem hτT n)) (heatOp μ hP₂ H₂ (pow_mem hτT₂ n)))
    (n : ℕ) :
    (∫ x, LinearMap.trace ℝ V (Volterra.levi μ Q R H.hRc (τ / 2 ^ n) x x).toLinearMap ∂μ) -
      ∫ x, LinearMap.trace ℝ V₂ (Volterra.levi μ Q₂ R₂ H₂.hRc (τ / 2 ^ n) x x).toLinearMap ∂μ =
      (indHeat (heatOp μ hP H hτT) (heatOp μ hP₂ H₂ hτT₂) : ℝ) := by
  rw [mckean_singer μ hP hP₂ H D H₂ D₂ hdense hdense₂ (pow_mem hτ n) (pow_mem hτ₂ n)
    (pow_mem hτT n) (pow_mem hτT₂ n) (hint n), indHeat_dyadic μ hP hP₂ H D H₂ D₂ hτ hτ₂ hτT hτT₂ n]

end LeviMcKeanSinger

end IndexTheory
