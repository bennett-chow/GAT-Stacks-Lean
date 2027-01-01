/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.LevelComparison
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.ProductNorm
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.RoundCylinder

/-! # Applying the round-cylinder estimate to actual normalized limits -/

noncomputable section
open Manifold Filter Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Two" => Tensor0SField (I := I₄) (M := M) ∞ 2

local notation "P" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
local notation "Φ" => logPolarCylinderDiffeomorph

/-- A dimensional constant in Brendle's estimate for the shrinking three-sphere cylinder. -/
def roundEstimateConstant : ℝ := exists_round_cylinder_lichnerowicz_estimate.choose

theorem tendsto_unit_slice_map (t : ℝ) (θ : RoundLink) :
    Tendsto (fun q : ℕ × RoundLink => (q.1,(t,(q.2 : Cart))))
      (atTop ×ˢ 𝓝 θ) (atTop ×ˢ 𝓝 (t,(θ : Cart))) :=
  tendsto_fst.prodMk (tendsto_const_nhds.prodMk_nhds
    (continuous_subtype_val.continuousAt.tendsto.comp tendsto_snd))

private theorem unit_image (θ : RoundLink) : (Φ (θ,0) : Cart) = θ := by
  rw [logPolarCylinderDiffeomorph_apply,Real.exp_zero,one_smul]

omit [T3Space M] in
private theorem sphere_gram_limit (C : NormalEndChart g f) (hrd : C.UniformRoundLimit)
    (hscalar : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x))
      (comap (norm : Cart → ℝ) atTop) (𝓝 (3 / 2 : ℝ)))
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {t : ℝ} (ht : t < 1) (θ : RoundLink) :
    Tendsto (fun q : ℕ × RoundLink => polarGramModel C (R q.1) t q.2)
      (atTop ×ˢ 𝓝 θ) (𝓝 (polarCylinderMetricForm t θ)) := by
  have hy : (θ : Cart) ≠ 0 := norm_ne_zero_iff.mp ((norm_eq_of_mem_sphere θ).trans_ne one_ne_zero)
  apply tendsto_bilinear_of_pairs
  intro v w
  simp_rw [polarGramModel_apply,polarCylinderMetricForm_apply ht hy]
  exact tendsto_logPolarGram C hrd hscalar (hR.comp tendsto_fst) tendsto_const_nhds
    (continuous_subtype_val.continuousAt.tendsto.comp tendsto_snd) tendsto_const_nhds
    tendsto_const_nhds
    ht hy

/-- A normalized blow-down limit at the reference time has intrinsic norm at most
the exact annular ratio to the power of the weight on the full zero axial slice. -/
theorem limit_half_time_bound (C : NormalEndChart g f) (H : Two) (hrd : C.UniformRoundLimit)
    (hscalar : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x))
      (comap (norm : Cart → ℝ) atTop) (𝓝 (3 / 2 : ℝ)))
    (n : ℕ) {a : ℝ} (ha : C.start < a)
    (hmax : ∀ s ≥ a, ∀ c : ℝ, ∀ r ∈ Icc a s,
      r ^ n * ‖onLevel C H r - c • onLevel C (metricRicci g) r‖ ≤
        max (a ^ n * ‖onLevel C H a - c • onLevel C (metricRicci g) a‖)
          (s ^ n * ‖onLevel C H s - c • onLevel C (metricRicci g) s‖))
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (U : ℝ → Cart → CartesianBilinear)
    (hs : ContDiffOn ℝ ∞ (U (1 / 2)) (puncturedBlowdown : Set Cart))
    (hout : ∀ i, let c := bestCoefficient (onLevel C H (R i)) (onLevel C (metricRicci g) (R i))
      a ^ n * ‖onLevel C H a - c • onLevel C (metricRicci g) a‖ <
        R i ^ n * modeError (onLevel C H (R i)) (onLevel C (metricRicci g) (R i)))
    (hv : ∀ θ : RoundLink,
      Tendsto (fun i =>
        let c := bestCoefficient (onLevel C H (R i)) (onLevel C (metricRicci g) (R i))
        let d := modeError (onLevel C H (R i)) (onLevel C (metricRicci g) (R i))
        normalMovingForm C (R i) (R i*d)⁻¹ (1 / 2) (correctedStrain g H c) θ)
        atTop (𝓝 (U (1 / 2) θ))) (θ : RoundLink) :
    let g₀ := roundShrinkingMetric (1 / 2) (by norm_num)
    let A := fromPuncturedTensor (puncturedTensorAt U (1 / 2))
    √(normSq0S g₀ (θ,0) 2 (A (θ,0))) ≤ (2 : ℝ)^n := by
  have hT : (1 / 2 : ℝ) < 1 := by norm_num
  have hY := norm_ne_zero_iff.mp ((norm_eq_of_mem_sphere θ).trans_ne one_ne_zero)
  have hg := (sphere_gram_limit C hrd hscalar hR hT θ).comp (tendsto_id.prodMk tendsto_const_nhds)
  have hM := (matrixTensorNormSq_tendsto (formMatrix_tendsto hg) (formMatrix_tendsto (hv θ))
    (polarCylinderMetricForm_det_ne hT hY)).sqrt
  have eqn := product_normSq_matrix U hT hs (θ,0) 0
  simp only [zero_smul,sub_zero,unit_image] at eqn
  dsimp only
  rw [eqn]
  apply le_of_tendsto hM
  have hhalf := (hR.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually
    (eventually_ge_atTop a)
  filter_upwards [hhalf,hR.eventually (eventually_ge_atTop a)] with i hi hi'
  exact outer_dominant_half_time_norm C H n ha hi (hmax _ hi') (hout i) (norm_eq_of_mem_sphere θ)

/-- Once the geometric limit solves the product equation and is invariant in the
axial direction, the round estimate yields the two-level inequality on the sequence. -/
theorem level_comparison_of_product_solution (C : NormalEndChart g f) (H : Two)
    (hrd : C.UniformRoundLimit) (hscalar : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x))
      (comap (norm : Cart → ℝ) atTop) (𝓝 (3 / 2 : ℝ)))
    {R c d : ℕ → ℝ} (hR : Tendsto R atTop atTop) (hd : ∀ i, 0 < d i)
    {τ : ℝ} (hτ : 0 < τ) (htau : τ < 1 / 2) (U : ℝ → Cart → CartesianBilinear)
    (hs : ContDiffOn ℝ ∞ (U (1 - τ)) (puncturedBlowdown : Set Cart))
    (hconv : ∀ θ : RoundLink, Tendsto (fun q : ℕ × RoundLink =>
      normalMovingForm C (R q.1) (R q.1*d q.1)⁻¹ (1 - τ) (correctedStrain g H (c q.1)) q.2)
      (atTop ×ˢ 𝓝 θ) (𝓝 (U (1 - τ) θ)))
    (hric : ∀ θ : RoundLink, Tendsto (fun q : ℕ × RoundLink =>
      normalMovingForm C (R q.1) 1 (1 - τ) (metricRicci g) q.2) (atTop ×ˢ 𝓝 θ)
      (𝓝 (polarCylinderRicciForm (1 - τ) (by linarith) (Φ (θ,0)))))
    (n : ℕ)
    (hsol : SolvesShrinkingCylinderLichnerowicz
      (fun t => fromPuncturedTensor (puncturedTensorAt U t)) (1 / 2) (1 - τ))
    (hcont : tensor0SFamilyContinuousOnSet (I := P) 2 (Icc (1 / 2) (1 - τ))
      (fun t x => fromPuncturedTensor (puncturedTensorAt U t) x))
    (hax : ∀ t ∈ Icc (1 / 2) (1 - τ),
      AxiallyInvariant (fromPuncturedTensor (puncturedTensorAt U t)))
    (hinit : ∀ θ : RoundLink, √(normSq0S (roundShrinkingMetric (1 / 2) (by norm_num)) (θ,0) 2
      (fromPuncturedTensor (puncturedTensorAt U (1 / 2)) (θ,0))) ≤ (2 : ℝ)^n) :
    ∀ᶠ i in atTop, modeError (onLevel C H (τ*R i)) (onLevel C (metricRicci g) (τ*R i)) ≤
      (roundEstimateConstant * (2 : ℝ)^n * τ ^ (-1/4 : ℝ) + 1)*d i := by
  let A := fun t => fromPuncturedTensor (puncturedTensorAt U t)
  let b := roundCylinderCoefficient (A (1 / 2))
  have ht : 1 - τ < 1 := by linarith
  obtain ⟨_,hB⟩ := exists_round_cylinder_lichnerowicz_estimate.choose_spec.2 A _ _ (by linarith) ht
    (by positivity : 0 ≤ (2 : ℝ)^n) hsol hcont hax hinit
  apply level_comparison_of_directional_limits C H hR hd hτ (b₀ := b) (c := c)
  intro θ
  have hY := norm_ne_zero_iff.mp ((norm_eq_of_mem_sphere θ).trans_ne one_ne_zero)
  have hg := sphere_gram_limit C hrd hscalar hR ht θ
  have hc := (hconv θ).sub ((hric θ).const_smul b)
  have hM := (matrixTensorNormSq_tendsto (formMatrix_tendsto hg) (formMatrix_tendsto hc)
    (polarCylinderMetricForm_det_ne ht hY)).sqrt
  refine ⟨_,?_,hM⟩
  have he := product_normSq_matrix U ht hs (θ,0) b
  simp only [unit_image] at he
  have h := hB θ 0
  rw [he] at h
  have he' : 1 - (1 - τ) = τ := by ring
  rw [he'] at h
  exact h.trans_lt (lt_add_one _)

end BryantLaw
