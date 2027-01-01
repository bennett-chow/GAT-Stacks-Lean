import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.LocalMeasureExt

/-! Detecting the order of Radon measures using nonnegative compact smooth tests. -/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An inequality on the cone of nonnegative compact smooth test functions
orders the two actual Radon measures on a smooth manifold. -/
theorem measure_le_of_integral_le_nonneg_smooth_compact
    {μ ν : Measure M} [μ.Regular] [ν.Regular]
    (h : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      (∀ x, 0 ≤ φ x) → (∫ x, φ x ∂μ) ≤ ∫ x, φ x ∂ν) : μ ≤ ν := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have hKU (K U : Set M) (hK : IsCompact K) (hU : IsOpen U) (hsub : K ⊆ U) : μ K ≤ ν U := by
    obtain ⟨η, hη, hc, hone, hs, hb⟩ := Analysis.exists_mfd_bump (I := I) hK hU hsub
    let φ : C^∞⟮I, M; ℝ⟯ := ⟨η, hη⟩
    have h0 x : 0 ≤ η x := (hb (mem_range_self x)).1
    have ht := ENNReal.ofReal_le_ofReal (h φ hc h0)
    change ENNReal.ofReal (∫ x, η x ∂μ) ≤ ENNReal.ofReal (∫ x, η x ∂ν) at ht
    rw [ofReal_integral_eq_lintegral_ofReal (hη.continuous.integrable_of_hasCompactSupport hc)
        (Eventually.of_forall h0),
      ofReal_integral_eq_lintegral_ofReal (hη.continuous.integrable_of_hasCompactSupport hc)
        (Eventually.of_forall h0)] at ht
    calc
      μ K = ∫⁻ x, K.indicator 1 x ∂μ := (lintegral_indicator_one hK.measurableSet).symm
      _ ≤ ∫⁻ x, ENNReal.ofReal (η x) ∂μ := by
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ K
        · simp only [indicator_of_mem hx, Pi.one_apply, hone.self_of_nhdsSet hx, ENNReal.ofReal_one]
          exact le_rfl
        · simp [hx]
      _ ≤ ∫⁻ x, ENNReal.ofReal (η x) ∂ν := ht
      _ ≤ ∫⁻ x, U.indicator 1 x ∂ν := by
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ U
        · simpa only [indicator_of_mem hx, Pi.one_apply, ENNReal.ofReal_le_one] using
            (hb (mem_range_self x)).2
        · simp [hx, image_eq_zero_of_notMem_tsupport (fun hy => hx (hs hy))]
      _ = ν U := lintegral_indicator_one hU.measurableSet
  have hopen (U : Set M) (hU : IsOpen U) : μ U ≤ ν U := by
    rw [Measure.Regular.innerRegular.measure_eq_iSup hU]
    exact iSup_le fun K => iSup_le fun hsub => iSup_le fun hK => hKU K U hK hU hsub
  apply Measure.le_iff'.mpr
  intro A
  rw [A.measure_eq_iInf_isOpen ν]
  exact le_iInf fun U => le_iInf fun hAU => le_iInf fun hU => (measure_mono hAU).trans (hopen U hU)

end DifferentialGeometry
