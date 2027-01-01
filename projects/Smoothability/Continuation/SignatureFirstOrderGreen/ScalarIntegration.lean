import Continuation.SignatureFirstOrderGreen.GlobalDivergence

/-! Integration of scalar directional derivatives for the actual metric volume. -/
noncomputable section
open Bundle MeasureTheory TauCeti.Manifold
open scoped Manifold ContDiff Topology
namespace TauCeti
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ F (TangentSpace I : M → Type _)]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M]
private local instance : IsContinuousRiemannianBundle F (TangentSpace I : M → Type _) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

/-- The directional derivative and actual metric divergence are formal adjoints
on a compact manifold without boundary. -/
theorem integral_mvfderiv_eq_neg_integral_mul_divergence
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (X : ∀ x : M, TangentSpace I x)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun x => TotalSpace.mk' F x (X x))) :
    (∫ x, mvfderiv I f x (X x) ∂riemannianVolume I M) =
      -(∫ x, f x * divergence I X x ∂riemannianVolume I M) := by
  have hprod := hf.smul_section hX
  have hz := integral_divergence_eq_zero_of_compact (f • X) hprod
  have he (x : M) : divergence I (f • X) x =
      f x * divergence I X x + mvfderiv I f x (X x) :=
    divergence_smul_function I f X x (hf.mdifferentiableAt (by simp))
      (hX.mdifferentiableAt (by simp))
  have hdiv : Continuous (divergence I X) :=
    (contMDiff_divergence (I := I) (n := 0) (m := ∞) (k := ∞)
      (by simp) (by simp) (hX.of_le (by simp))).continuous
  have hdivprod : Continuous (divergence I (f • X)) :=
    (contMDiff_divergence (I := I) (n := 0) (m := ∞) (k := ∞)
      (by simp) (by simp) (hprod.of_le (by simp))).continuous
  have hfi : Integrable (fun x => f x * divergence I X x) (riemannianVolume I M) :=
    (hf.continuous.mul hdiv).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hdc : Continuous (fun x => mvfderiv I f x (X x)) := by
    have heq : (fun x => mvfderiv I f x (X x)) =
        fun x => divergence I (f • X) x - f x * divergence I X x := by
      funext x
      linarith [he x]
    rw [heq]
    exact hdivprod.sub (hf.continuous.mul hdiv)
  have hdi : Integrable (fun x => mvfderiv I f x (X x)) (riemannianVolume I M) :=
    hdc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_congr_ae (Filter.Eventually.of_forall he), integral_add hfi hdi] at hz
  linarith

end TauCeti
