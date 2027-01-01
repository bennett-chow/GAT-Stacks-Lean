import IndexTheory.Analysis.KernelOperatorBCF

/-!
# Bump tests separate points

If `P` is a continuous positive-definite pairing and `μ` charges every nonempty open set, then a family
of tests containing bumps `φ • u` (`φ ≥ 0` continuous, `φ(x₀) > 0`, supported in any prescribed
neighbourhood of `x₀`, for `x₀` in a dense set and every `u`) separates bounded continuous sections:
`∫ P_x(v(x), h(x)) dμ(x) = 0` for all tests `h` forces `v = 0`. This is the field `hsep` of
`LeviHeat.CoreHyp`.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped BoundedContinuousFunction

namespace IndexTheory

namespace KernelBCF

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Bump tests separate points.** -/
theorem eq_zero_of_bumps {P : X → V →L[ℝ] V →L[ℝ] ℝ} (hP : Continuous P)
    (hPpos : ∀ x u, u ≠ 0 → 0 < P x u u) {D : Set X} (hD : Dense D) {𝒯 : Set (X → V)}
    (hbump : ∀ x₀ ∈ D, ∀ u : V, ∀ N ∈ 𝓝 x₀, ∃ φ : X → ℝ, Continuous φ ∧ (∀ x, 0 ≤ φ x) ∧
      0 < φ x₀ ∧ (∀ x ∉ N, φ x = 0) ∧ (fun x => φ x • u) ∈ 𝒯)
    (v : X →ᵇ V) (hv : ∀ h ∈ 𝒯, ∫ x, P x (v x) (h x) ∂μ = 0) : v = 0 := by
  by_contra hne
  have hex : ∃ x, v x ≠ 0 := by
    by_contra h
    exact hne (BoundedContinuousFunction.ext fun x => by
      by_contra hx
      exact h ⟨x, by simpa using hx⟩)
  have hO : IsOpen {x | v x ≠ 0} := isOpen_ne_fun v.continuous continuous_const
  obtain ⟨x₀, hx₀O, hx₀D⟩ := hD.inter_open_nonempty _ hO hex
  set u := v x₀ with hu
  set g : X → ℝ := fun x => P x (v x) u with hg
  have hgc : Continuous g := (hP.clm_apply v.continuous).clm_apply continuous_const
  have hg0 : 0 < g x₀ := hPpos x₀ u hx₀O
  have hN : {x | 0 < g x} ∈ 𝓝 x₀ := (isOpen_lt continuous_const hgc).mem_nhds hg0
  obtain ⟨φ, hφc, hφ0, hφx₀, hφN, hφT⟩ := hbump x₀ hx₀D u _ hN
  set f : X → ℝ := fun x => φ x * g x with hf
  have hfc : Continuous f := hφc.mul hgc
  have hfnn : ∀ x, 0 ≤ f x := by
    intro x
    by_cases hx : x ∈ {x | 0 < g x}
    · exact mul_nonneg (hφ0 x) (le_of_lt hx)
    · simp only [hf, hφN x hx, zero_mul, le_refl]
  have hint : ∫ x, f x ∂μ = 0 := by
    rw [← hv _ hφT]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hf, hg, map_smul, smul_eq_mul]
  have hfi : Integrable f μ := integrable_of_continuous' μ hfc
  have hpos : 0 < ∫ x, f x ∂μ := by
    rw [integral_pos_iff_support_of_nonneg hfnn hfi]
    exact (hfc.isOpen_support).measure_pos μ ⟨x₀, (mul_pos hφx₀ hg0).ne'⟩
  linarith

/-- The separation field of `LeviHeat.CoreHyp` from bump tests in the core. -/
theorem sep_of_bumps {P : X → V →L[ℝ] V →L[ℝ] ℝ} (hP : Continuous P)
    (hPpos : ∀ x u, u ≠ 0 → 0 < P x u u) {D : Set X} (hD : Dense D)
    {S : Set ((X →ᵇ V) × (X →ᵇ V))}
    (hbump : ∀ x₀ ∈ D, ∀ u : V, ∀ N ∈ 𝓝 x₀, ∃ φ : X → ℝ, Continuous φ ∧ (∀ x, 0 ≤ φ x) ∧
      0 < φ x₀ ∧ (∀ x ∉ N, φ x = 0) ∧ ∃ p ∈ S, ⇑p.1 = fun x => φ x • u) :
    ∀ v : X →ᵇ V, (∀ p ∈ S, ∫ x, P x (v x) (p.1 x) ∂μ = 0) → v = 0 := by
  intro v hv
  refine eq_zero_of_bumps μ hP hPpos hD (𝒯 := {h | ∃ p ∈ S, ⇑p.1 = h}) ?_ v ?_
  · intro x₀ hx₀ u N hN
    obtain ⟨φ, h1, h2, h3, h4, p, hp, hpe⟩ := hbump x₀ hx₀ u N hN
    exact ⟨φ, h1, h2, h3, h4, p, hp, hpe⟩
  · rintro h ⟨p, hp, rfl⟩
    exact hv p hp

end KernelBCF

end IndexTheory
