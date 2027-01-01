import Continuation.DiracRadialDensity.ParametricDivergence
import Continuation.DiracRadialDensity.ParametricRegularity
import Continuation.DiracNormalDensity.NormalizedDensity

/-! The radial equation for the actual density divided by its actual center value. -/
noncomputable section
open Bundle Set TauCeti.Manifold DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The normalized density obeys the same radial equation; its denominator is the original
center density. The identity does not divide by the radial parameter or by the current density. -/
theorem fderiv_normalizedParamDensity_radial (s : TangentSpinLift I M)
    (Φ : OpenPartialHomeomorph E M)
    (hΦ : ContMDiffOn 𝓘(ℝ, E) I 2 Φ Φ.source)
    (hinv : ContMDiffOn I 𝓘(ℝ, E) 1 Φ.symm Φ.target)
    (Y : ∀ y : M, TangentSpace I y)
    (hY : ∀ w ∈ Φ.source, Y (Φ w) = mfderiv 𝓘(ℝ, E) I Φ w w)
    {x : E} (hx : x ∈ Φ.source) :
    let _ : FiniteDimensional ℝ E := .of_finrank_pos (by rw [s.modelRank]; decide)
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    fderiv ℝ (normalizedParamDensity s.metric Φ) x x =
      (divergence I Y (Φ x) - (Module.finrank ℝ E : ℝ)) *
        normalizedParamDensity s.metric Φ x := by
  let _ : FiniteDimensional ℝ E := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1 := {
    Φ with
    contMDiffOn_toFun := hΦ.of_le (by norm_num)
    contMDiffOn_invFun := hinv }
  have hl : IsLocalDiffeomorphAt 𝓘(ℝ, E) I 1 (Φ : E → M) x :=
    ψ.isLocalDiffeomorphAt 𝓘(ℝ, E) I 1 hx
  have hi : Function.Injective (mfderiv 𝓘(ℝ, E) I Φ x) :=
    (hl.mfderivToContinuousLinearEquiv one_ne_zero).injective
  have hd : DifferentiableAt ℝ (paramDensity s.metric Φ) x :=
    (contDiffAt_paramDensity_of_injective s.metric (Φ := Φ) (x := x) (n := 1)
      (by
        convert hΦ.contMDiffAt (Φ.open_source.mem_nhds hx) using 1
        norm_num) hi).differentiableAt
      one_ne_zero
  have hraw := s.paramDensity_mul_divergence_of_radial Φ hΦ hinv Y hY hx
  change paramDensity s.metric Φ x * divergence I Y (Φ x) =
    (Module.finrank ℝ E : ℝ) * paramDensity s.metric Φ x +
      fderiv ℝ (paramDensity s.metric Φ) x x at hraw
  have hD : fderiv ℝ (paramDensity s.metric Φ) x x =
      (divergence I Y (Φ x) - (Module.finrank ℝ E : ℝ)) * paramDensity s.metric Φ x := by
    nlinarith only [hraw]
  change fderiv ℝ (fun w => paramDensity s.metric Φ w / paramDensity s.metric Φ 0) x x = _
  simp_rw [div_eq_mul_inv]
  rw [(hd.hasFDerivAt.mul_const (paramDensity s.metric Φ 0)⁻¹).fderiv]
  change (paramDensity s.metric Φ 0)⁻¹ * fderiv ℝ (paramDensity s.metric Φ) x x = _
  rw [hD]
  simp only [normalizedParamDensity_apply, div_eq_mul_inv]
  ring

end Smoothability.TangentSpinLift
