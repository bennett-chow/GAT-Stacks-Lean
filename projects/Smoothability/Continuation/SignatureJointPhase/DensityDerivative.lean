import Continuation.SignatureDensityDivergence.NormalizedDivergence

/-! The unrestricted time-one derivative of the actual normalized metric density. -/
noncomputable section
open Bundle Set TauCeti.Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The radial density derivative at time one is an unrestricted derivative, derived
from the actual smooth inverse chart and radial vector field. No time extension is assumed. -/
theorem hasDerivAt_normalizedParamDensity_radial_one (g : SmoothRiemannianMetric I M)
    (Φ : OpenPartialHomeomorph E M)
    (hΦ : ContMDiffOn 𝓘(ℝ, E) I 2 Φ Φ.source)
    (hinv : ContMDiffOn I 𝓘(ℝ, E) 1 Φ.symm Φ.target)
    (Y : ∀ y : M, TangentSpace I y)
    (hY : ∀ w ∈ Φ.source, Y (Φ w) = mfderiv 𝓘(ℝ, E) I Φ w w)
    {v : E} (hv : v ∈ Φ.source) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    HasDerivAt (fun t : ℝ => normalizedParamDensity g Φ (t • v))
      ((divergence I Y (Φ v) - (Module.finrank ℝ E : ℝ)) * normalizedParamDensity g Φ v) 1 := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  let ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1 := {
    Φ with contMDiffOn_toFun := hΦ.of_le (by norm_num), contMDiffOn_invFun := hinv }
  have hl := ψ.isLocalDiffeomorphAt 𝓘(ℝ, E) I 1 hv
  have hd : DifferentiableAt ℝ (paramDensity g Φ) v :=
    (contDiffAt_paramDensity_of_injective g (Φ := Φ) (x := v) (n := 1)
      (by
        convert hΦ.contMDiffAt (Φ.open_source.mem_nhds hv) using 1
        norm_num) (hl.mfderivToContinuousLinearEquiv one_ne_zero).injective).differentiableAt
      one_ne_zero
  have hJ : DifferentiableAt ℝ (normalizedParamDensity g Φ) v := by
    change DifferentiableAt ℝ (fun w => paramDensity g Φ w / paramDensity g Φ 0) v
    simp only [div_eq_mul_inv]
    exact hd.mul_const (paramDensity g Φ 0)⁻¹
  have hJone : DifferentiableAt ℝ (normalizedParamDensity g Φ) ((1 : ℝ) • v) := by
    simpa only [one_smul] using hJ
  have ht : HasDerivAt (fun t : ℝ => t • v) v 1 := by
    have h := (hasDerivAt_id (1 : ℝ)).smul_const v
    rw [one_smul] at h
    exact h
  have h := hJone.hasFDerivAt.comp_hasDerivAt 1 ht
  rw [one_smul, fderiv_normalizedParamDensity_radial g Φ hΦ hinv Y hY hv] at h
  exact h

end DifferentialGeometry.Integral.Measure
