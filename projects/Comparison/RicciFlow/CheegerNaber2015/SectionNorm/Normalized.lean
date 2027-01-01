import RicciFlow.CheegerNaber2015.SectionNorm.Measure
import RicciFlow.CheegerNaber2015.SectionNorm.Cutoff

/-! The corrected two-volume estimate with the infimum over all centering constants. -/

noncomputable section
open Bundle Manifold CovariantDerivative MeasureTheory Filter Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem normalized_bound_of_forall_center {V₁ V₂ M D Q : ℝ} {S : ℝ → ℝ}
    (hV₁ : 0 < V₁) (hV₂ : 0 < V₂) (hD : 0 < D) (h : ∀ c, M ≤ D * S c + 2 * Q) :
    M / V₁ ≤ V₂ / V₁ * (D * (⨅ c, S c / V₂) + 2 * (Q / V₂)) := by
  have hi : (M - 2 * Q) / (D * V₂) ≤ ⨅ c, S c / V₂ := by
    apply le_ciInf
    intro c
    apply (div_le_div_iff₀ (mul_pos hD hV₂) hV₂).mpr
    have hh := mul_le_mul_of_nonneg_right (h c) hV₂.le
    linarith only [hh]
  have hh := (div_le_iff₀ (mul_pos hD hV₂)).mp hi
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hV₁]
  field_simp [hV₂.ne']
  nlinarith only [hh]

/-- The corrected version of (3.10) for an actual cutoff and the norm of an
arbitrary smooth section. The outer-to-inner volume ratio multiplies both averages.
The input Jordan pair can be obtained from `exists_jordan_bundle_norm_laplacian`. -/
theorem normalized_jordan_bundle_norm_variation_le
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible)
    (W : Cₛ^∞⟮I; F, V⟯) {P N : Measure M} [P.Regular] [N.Regular] (hPN : P ⟂ₘ N)
    (hpair : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      (∫ x, ‖W x‖ * ΔG g φ x ∂riemannianVolumeMeasure I M g) =
        (∫ x, φ x ∂P) - ∫ x, φ x ∂N)
    (η : C^∞⟮I, M; ℝ⟯) {A B : Set M} (hA : MeasurableSet A) (hBc : IsCompact (closure B))
    (hηc : HasCompactSupport (η : M → ℝ)) (hηB : tsupport (η : M → ℝ) ⊆ B)
    (hηA : EqOn (η : M → ℝ) (fun _ => 1) A) (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    {D : ℝ} (hD : 0 < D) (hΔ : ∀ x ∈ B, |ΔG g η x| ≤ D)
    (hApos : 0 < (riemannianVolumeMeasure I M g).real A)
    (hBpos : 0 < (riemannianVolumeMeasure I M g).real B) :
    let μ := riemannianVolumeMeasure I M g
    (P + N).real A / μ.real A ≤ μ.real B / μ.real A *
      (D * (⨅ c : ℝ, (∫ x in B, |‖W x‖ - c| ∂μ) / μ.real B) +
        2 * ((∫ x in B, sectionNormNegativeForcing g cov W x ∂μ) / μ.real B)) := by
  intro μ
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hq : Continuous (fun x => ‖W x‖) := by
    simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using
      (W.contMDiff.inner_bundle W.contMDiff).continuous.sqrt
  let b := sectionNormNegativeForcing g cov W
  have hb0 (x : M) : 0 ≤ b x := le_max_left _ _
  have hw := neg_bundle_norm_isLaplacianLEDistributionalOn_negativeForcing g cov hcov W
  have hbi := (locallyIntegrableOn_univ.mp hw.bound_locallyIntegrableOn).integrableOn_isCompact hBc
  apply normalized_bound_of_forall_center hApos hBpos hD
  intro c
  have hK := jordan_variation_real_le_cutoff_oscillation g hq hb0 hw hPN hpair η hηc
    Subset.rfl hA hηA hη0 hη1 (fun x hx => hΔ x (hηB hx)) c
  have hosci : IntegrableOn (fun x => |‖W x‖ - c|) (closure B) μ :=
    (hq.sub continuous_const).abs.continuousOn.integrableOn_compact hBc
  have hbnd := setIntegral_mono_set (hbi.mono_set subset_closure) (Eventually.of_forall hb0)
    (Eventually.of_forall hηB)
  have hcnd := setIntegral_mono_set (hosci.mono_set subset_closure)
    (Eventually.of_forall (fun x => abs_nonneg (‖W x‖ - c))) (Eventually.of_forall hηB)
  exact hK.trans (add_le_add (mul_le_mul_of_nonneg_left hcnd hD.le)
    (mul_le_mul_of_nonneg_left hbnd (by norm_num)))

end DifferentialGeometry
