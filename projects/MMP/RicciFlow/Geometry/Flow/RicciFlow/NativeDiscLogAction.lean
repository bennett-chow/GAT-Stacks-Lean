/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeScalarAction
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLogGrowth

/-! # Exceptional energy on moving time intervals -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.ConvexLogCutoff
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Connection

/-- Compact translates of the logarithm suffice for the
entire moving action. The bound retains the duration. -/
def nativeDiscLogActionContract : Prop :=
  ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (a T B : ℝ) (L : C^∞⟮I, M; ℝ⟯),
    IsSolutionOn S → 0 ≤ T → (∀ r ∈ Icc 0 T, a + r ∈ D.regular) →
    (∀ z : ℝ, IsCompact {x | L x ≤ z}) →
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    let g := fun r => S.family.metric (a + r)
    let μ := fun r => riemannianVolumeMeasure I M (g r)
    (∀ j : ℕ, ∀ r ∈ Icc 0 T,
      (∫ x, normGradSqFun (g r) (fun y => rho ((j : ℝ) + 1 - L y)) x ∂μ r) ≤ B) →
    slabAction S a T (fun t => normGradSqFun (S.family.metric t) L) ∧
      (∫ r, ∫ x, normGradSqFun (g r) L x ∂μ r ∂timeMeasure T) ≤ T * B

open private action_time from RicciFlow.Geometry.Flow.RicciFlow.NativeScalarAction
open private compact_weight from RicciFlow.Geometry.Flow.RicciFlow.NativeRowDissipation
open private exhaustion from RicciFlow.Geometry.Flow.RicciFlow.NativeRowFisher

/-- The transition is the derivative of the convex primitive.
Its square localizes the original energy exactly. Use compact
time integration before removing this localization. -/
theorem native_disc_log_action : nativeDiscLogActionContract := by
  intro E H M _ _ _ _ I _ _ _ _ _ _ D S a T B L hS hT hreg hk g μ hB
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let χ : ℕ → C^∞⟮I, M; ℝ⟯ := fun j =>
    ⟨fun x => Real.smoothTransition ((j : ℝ) + 1 - L x),
      Real.smoothTransition.contDiff.contMDiff.comp (contMDiff_const.sub L.contMDiff)⟩
  have hs (j : ℕ) : HasCompactSupport (χ j) := by
    apply HasCompactSupport.of_support_subset_isCompact (hk (j + 1))
    intro x hx
    by_contra h
    have hlt : (j : ℝ) + 1 < L x := lt_of_not_ge h
    exact hx (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hlt.le))
  let η := fun j x => χ j x ^ 2
  have hη (j) (x) : η j x ∈ Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg _, pow_le_one₀ (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩
  have ht (x : M) : Tendsto (fun j => η j x) atTop (𝓝 1) := by
    obtain ⟨k, hk'⟩ := exists_nat_ge (L x)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop k] with j hj
    have h : L x ≤ (j : ℝ) := hk'.trans (by exact_mod_cast hj)
    have he : χ j x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp only [η, he, one_pow]
  let Q := fun r => normGradSqFun (g r) L
  have he (j : ℕ) (r : ℝ) (x : M) :
      normGradSqFun (g r) (fun y => rho ((j : ℝ) + 1 - L y)) x = η j x * Q r x := by
    let f := fun z : ℝ => rho ((j : ℝ) + 1 - z)
    have hd : HasDerivAt f (-(χ j x)) (L x) := by
      have h := (rho_spec.1.differentiable (by simp) _).hasDerivAt.comp (L x)
        ((hasDerivAt_id' (L x)).const_sub ((j : ℝ) + 1))
      rw [rho_spec.2.2.2.1, mul_neg_one] at h
      exact h
    change normGradSqFun (g r) (fun y => f (L y)) x = χ j x ^ 2 * normGradSqFun (g r) L x
    rw [normGradSqFun_def, gradFun_comp (g r) hd.differentiableAt
      (L.contMDiff.mdifferentiable (by simp) x), hd.deriv, normGradSqFun_def]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have hf : ∀ᵐ r ∂timeMeasure T, Measurable (Q r) ∧ (∀ x, 0 ≤ Q r x) ∧
      ∀ j, Integrable (fun x => η j x * Q r x) (μ r) := by
    filter_upwards [] with r
    have hc := normGradSqFun_continuous (g r) L.contMDiff
    exact ⟨hc.measurable, normGradSqFun_nonneg (g r) L,
      fun j => compact_weight (g r) (χ j) (hs j) hc⟩
  have hx (j : ℕ) :
      let A := fun r => ∫ x, η j x * Q r x ∂μ r
      Integrable A (timeMeasure T) ∧ (∫ r, A r ∂timeMeasure T) ≤ T * B := by
    intro A
    have ha : Integrable A (timeMeasure T) :=
      action_time S hS hreg (fun _ => L)
        (L.contMDiff.comp contMDiff_snd).contMDiffOn (χ j) (hs j)
    refine ⟨ha, ?_⟩
    have hle : ∀ᵐ r ∂timeMeasure T, A r ≤ B := by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := T))]
        with r hr
      simpa only [he] using hB j r hr
    have hh := integral_mono_ae ha (integrable_const B) hle
    rwa [integral_const, timeMeasure_real_univ hT, smul_eq_mul] at hh
  have h := exhaustion (timeMeasure T) μ Q η hη ht hf
    (tendsto_const_nhds (x := T * B)) hx
  exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

end DifferentialGeometry.PDE.RicciFlow
end
