import RicciFlow.VolumeDichotomy.WeightedProduct
import RicciFlow.VolumeDichotomy.HighPowerEstimates

/-! # The intrinsic scalar density and the normalized high-power identity of §3 -/
noncomputable section
open Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)

/-- The smooth scalar weight a = S/2. -/
def halfScalarWeight (g : SmoothRiemannianMetric I M) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x => (1 / 2 : ℝ) * metricScalarAt g x, contMDiff_const.mul (metricScalar_smooth g)⟩

omit [I.Boundaryless] in
theorem halfScalarWeight_apply (x : M) : halfScalarWeight g x = metricScalarAt g x / 2 := by
  change (1 / 2 : ℝ) * metricScalarAt g x = _
  ring

/-- The coefficient of the first derivative of the scalar multiplier. -/
def scalarWeightH (T : ℝ) (x : M) : ℝ :=
  laplacian (LeviCivita g) g (metricScalarAt g) x +
    (1 - 2/T) * g.inner x (gradientFun g f x) (gradientFun g (metricScalarAt g) x)

/-- The manuscript density B_T[h,a], with the intrinsic operator applied to a = S/2. -/
def scalarWeightDensity (h : ℝ → ℝ) (T : ℝ) (x : M) : ℝ :=
  let S := metricScalarAt g x
  h S * calibrationOperator g f (halfScalarWeight g) x + (S / 2) *
    (deriv h S * scalarWeightH g f T x +
      deriv (deriv h) S * normGradSqFun g (metricScalarAt g) x)

variable {g f} [SigmaCompactSpace M]

theorem calibrationOperator_halfScalarWeight (hn : normalizedGradientRicciSoliton g f) (x : M) :
    calibrationOperator g f (halfScalarWeight g) x =
      (2 * normSq0S g x 2 (metricRicciAt g x) - metricScalarAt g x ^ 2) / 2 := by
  let S : C^∞⟮I, M; ℝ⟯ := ⟨metricScalarAt g, metricScalar_smooth g⟩
  have ha : halfScalarWeight g = (1 / 2 : ℝ) • S := rfl
  rw [calibrationOperator, halfScalarWeight_apply, ha, weightedLaplacian_const_smul,
    gradientRicciSoliton_weightedLaplacian_scalar hn.2.1]
  ring

theorem scalarWeightH_eq_laplacian_ricci (hn : normalizedGradientRicciSoliton g f)
    (T : ℝ) (x : M) : scalarWeightH g f T x =
      (2-2/T) * laplacian (LeviCivita g) g (metricScalarAt g) x +
        (1-2/T) * (2 * normSq0S g x 2 (metricRicciAt g x) - metricScalarAt g x) := by
  let S : C^∞⟮I, M; ℝ⟯ := ⟨metricScalarAt g, metricScalar_smooth g⟩
  have h := calibrationOperator_eq_intrinsic g f S x
  rw [calibrationOperator, gradientRicciSoliton_weightedLaplacian_scalar hn.2.1] at h
  change (1 - metricScalarAt g x) * metricScalarAt g x - _ =
    -laplacian (LeviCivita g) g (metricScalarAt g) x +
    g.inner x (gradientFun g f x) (gradientFun g (metricScalarAt g) x) + _ at h
  dsimp only [scalarWeightH]
  linear_combination -(1-2/T) * h

theorem scalarWeightH_div_eq_normalizedHighPowerH (hn : normalizedGradientRicciSoliton g f)
    (T : ℝ) (x : M) (hS : 0 < metricScalarAt g x) :
    scalarWeightH g f T x / metricScalarAt g x ^ 2 =
      normalizedHighPowerH T (metricScalarAt g x)
        (laplacian (LeviCivita g) g (metricScalarAt g) x / metricScalarAt g x ^ 2)
        (2 * normSq0S g x 2 (metricRicciAt g x) / metricScalarAt g x ^ 2) := by
  rw [scalarWeightH_eq_laplacian_ricci hn, normalizedHighPowerH]
  generalize (2 / T) = t
  field_simp [hS.ne']

/-- On the power-law range the density is exactly the normalized reaction in (high-power).
Agreement of h with its power law is needed only near the scalar value at x. -/
theorem scalarWeightDensity_div_eq_highPowerReaction (hn : normalizedGradientRicciSoliton g f)
    (h : ℝ → ℝ) {C p : ℝ} (T : ℝ) (x : M) (hS : 0 < metricScalarAt g x)
    (hC : 0 < C) (hpow : h =ᶠ[𝓝 (metricScalarAt g x)] fun s => C * s ^ (-p)) :
    let S := metricScalarAt g x
    scalarWeightDensity g f h T x / (h S * (S/2) * S) = highPowerReaction p
      ((2 * normSq0S g x 2 (metricRicciAt g x) - S^2)/S^2)
      (scalarWeightH g f T x / S^2) (normGradSqFun g (metricScalarAt g) x / S^3) := by
  intro S
  have hg : h =ᶠ[𝓝 S] fun s => C * s ^ (-p) := hpow
  have hd : deriv h =ᶠ[𝓝 S] fun s => C * (-p) * s ^ (-p-1) := by
    filter_upwards [hg.deriv] with s hs
    rw [hs, deriv_const_mul_field, Real.deriv_rpow_const]
    ring
  have hdd := hd.deriv_eq
  rw [deriv_const_mul_field, Real.deriv_rpow_const] at hdd
  have h₁ : S ^ (-p-1) = S ^ (-p) / S := by rw [Real.rpow_sub hS, Real.rpow_one]
  have h₂ : S ^ (-p-1-1) = S ^ (-p) / S / S := by rw [Real.rpow_sub hS, Real.rpow_one, h₁]
  unfold scalarWeightDensity
  rw [calibrationOperator_halfScalarWeight hn]
  change (h S * ((_ - S^2)/2) + S/2 * (deriv h S * _ + deriv (deriv h) S * _)) / _ = _
  rw [hg.eq_of_nhds, hd.eq_of_nhds, hdd, h₁, h₂, highPowerReaction]
  have hr : 0 < S ^ (-p) := Real.rpow_pos_of_pos hS _
  have hS' : S ≠ 0 := hS.ne'
  field_simp [hS', hC.ne', hr.ne']
  ring

end RicciFlow.VolumeDichotomy
