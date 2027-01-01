import IndexTheory.Analysis.LeviHeatSymmetry

/-!
# Closed linear conditions pass from the core to the heat-kernel columns

Every continuous linear condition `ℓ(h) = 0` (sup norm) that holds on the first components of the
core `S` holds on the columns `x ↦ E_t(x, y) b` of the Levi heat kernel. For instance the mode-wise
slice condition `⟨ξ_i, h|_{∂K}⟩ = 0` of the APS boundary problem.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped BoundedContinuousFunction

namespace IndexTheory

namespace LeviHeat

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {P : X → V →L[ℝ] V →L[ℝ] ℝ} {Q R : ℝ → X → X → (V →L[ℝ] V)} {T A a β : ℝ}

omit [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ V] in
/-- A continuous linear condition on first components passes to the closed span. -/
theorem fst_eq_zero_of_mem_closure (ℓ : (X →ᵇ V) →L[ℝ] ℝ) {S : Set ((X →ᵇ V) × (X →ᵇ V))}
    (hℓ : ∀ p ∈ S, ℓ p.1 = 0) {p : (X →ᵇ V) × (X →ᵇ V)}
    (hp : p ∈ (Submodule.span ℝ S).topologicalClosure) : ℓ p.1 = 0 := by
  have h := Submodule.topologicalClosure_minimal (Submodule.span ℝ S)
    (t := LinearMap.ker (ℓ.comp (ContinuousLinearMap.fst ℝ (X →ᵇ V) (X →ᵇ V))).toLinearMap)
    (Submodule.span_le.mpr fun q hq => by
      show ℓ.comp (ContinuousLinearMap.fst ℝ (X →ᵇ V) (X →ᵇ V)) q = 0
      exact hℓ q hq)
    (ContinuousLinearMap.isClosed_ker _) hp
  exact h

/-- **Closed linear conditions of the core hold for the heat-kernel columns.** -/
theorem col_eq_zero_of_core (H : Volterra.ParametrixHyp μ Q R T A a β)
    {QL R' RL : ℝ → X → X → (V →L[ℝ] V)} {S : Set ((X →ᵇ V) × (X →ᵇ V))} {A' : ℝ}
    (D : CoreHyp μ H P QL R' RL S A') (ℓ : (X →ᵇ V) →L[ℝ] ℝ) (hℓ : ∀ p ∈ S, ℓ p.1 = 0)
    {τ : ℝ} (hτ : τ ∈ Ioo 0 (T / 2)) (y : X) (b : V) :
    ℓ (HeatSymmetry.col (continuousOn_leviT μ H) τ y b) = 0 := by
  obtain ⟨C, Λ, HH⟩ := exists_heatHyp_closure μ H D
  exact fst_eq_zero_of_mem_closure ℓ hℓ (HH.hmem y b τ hτ)

theorem col_leviT_apply (H : Volterra.ParametrixHyp μ Q R T A a β) {τ : ℝ}
    (hτ : τ ∈ Ioo 0 (T / 2)) (y : X) (b : V) (x : X) :
    HeatSymmetry.col (continuousOn_leviT μ H) τ y b x = Volterra.levi μ Q R H.hRc τ x y b := by
  rw [HeatSymmetry.col_apply hτ.1, leviT_eq μ H hτ.2.le]

end LeviHeat

end IndexTheory
