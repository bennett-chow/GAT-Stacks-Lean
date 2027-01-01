import Continuation.SignatureDensityDivergence.ParametricDivergence
import Continuation.DiracRadialDensity.ParametricRegularity
import Continuation.DiracNormalDensity.NormalizedDensity

/-! The radial equation for the actual density divided by its actual center value. -/
noncomputable section
open Bundle Set TauCeti.Manifold DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The normalized density obeys the same radial equation; its denominator is the original
center density. The identity does not divide by the radial parameter or by the current density. -/
theorem fderiv_normalizedParamDensity_radial (g : SmoothRiemannianMetric I M)
    (Φ : OpenPartialHomeomorph E M)
    (hΦ : ContMDiffOn 𝓘(ℝ, E) I 2 Φ Φ.source)
    (hinv : ContMDiffOn I 𝓘(ℝ, E) 1 Φ.symm Φ.target)
    (Y : ∀ y : M, TangentSpace I y)
    (hY : ∀ w ∈ Φ.source, Y (Φ w) = mfderiv 𝓘(ℝ, E) I Φ w w)
    {x : E} (hx : x ∈ Φ.source) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    fderiv ℝ (normalizedParamDensity g Φ) x x =
      (divergence I Y (Φ x) - (Module.finrank ℝ E : ℝ)) *
        normalizedParamDensity g Φ x := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1 := {
    Φ with
    contMDiffOn_toFun := hΦ.of_le (by norm_num)
    contMDiffOn_invFun := hinv }
  have hl : IsLocalDiffeomorphAt 𝓘(ℝ, E) I 1 (Φ : E → M) x :=
    ψ.isLocalDiffeomorphAt 𝓘(ℝ, E) I 1 hx
  have hi : Function.Injective (mfderiv 𝓘(ℝ, E) I Φ x) :=
    (hl.mfderivToContinuousLinearEquiv one_ne_zero).injective
  have hd : DifferentiableAt ℝ (paramDensity g Φ) x :=
    (contDiffAt_paramDensity_of_injective g (Φ := Φ) (x := x) (n := 1)
      (by
        convert hΦ.contMDiffAt (Φ.open_source.mem_nhds hx) using 1
        norm_num) hi).differentiableAt
      one_ne_zero
  have hraw := paramDensity_mul_divergence_of_radial g Φ hΦ hinv Y hY hx
  change paramDensity g Φ x * divergence I Y (Φ x) =
    (Module.finrank ℝ E : ℝ) * paramDensity g Φ x +
      fderiv ℝ (paramDensity g Φ) x x at hraw
  have hD : fderiv ℝ (paramDensity g Φ) x x =
      (divergence I Y (Φ x) - (Module.finrank ℝ E : ℝ)) * paramDensity g Φ x := by
    nlinarith only [hraw]
  change fderiv ℝ (fun w => paramDensity g Φ w / paramDensity g Φ 0) x x = _
  simp_rw [div_eq_mul_inv]
  rw [(hd.hasFDerivAt.mul_const (paramDensity g Φ 0)⁻¹).fderiv]
  change (paramDensity g Φ 0)⁻¹ * fderiv ℝ (paramDensity g Φ) x x = _
  rw [hD]
  simp only [normalizedParamDensity_apply, div_eq_mul_inv]
  ring

end DifferentialGeometry.Integral.Measure
