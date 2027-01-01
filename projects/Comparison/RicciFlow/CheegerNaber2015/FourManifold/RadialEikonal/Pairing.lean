import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.CompactLipschitzStrongH1

/-! Polarization of gradient energy for compact intrinsic Lipschitz functions. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure
  Geometry.Operator Analysis.Sobolev.IntrinsicLp Analysis.Sobolev.Chart
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The derivative pairing of the H¹ lifts of compact Lipschitz functions is the integral
of the pairing of their actual almost-everywhere classical Riemannian gradients. -/
theorem tensorH1_compact_lipschitz_mixed_energy (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} {L K : ℝ≥0}
    (hf : ∀ x y, edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hh : ∀ x y, edist (h x) (h y) ≤ (K : ℝ≥0∞) * riemannianEDistOf g x y)
    (hfc : HasCompactSupport f) (hhc : HasCompactSupport h)
    (z w : TensorH1Compl g 0 0)
    (hz : (tensorH1ScalarLpNoncompact g z : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] f)
    (hw : (tensorH1ScalarLpNoncompact g w : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] h) :
    ⟪tensorCovGradL2Compl g 0 0 z, tensorCovGradL2Compl g 0 0 w⟫_ℝ =
      ∫ x, g.inner x (gradFun g f x) (gradFun g h x) ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let J := tensorH1ScalarLpNoncompact g
  have hs (x y : M) : edist ((f+h) x) ((f+h) y) ≤ ((L+K : ℝ≥0) : ℝ≥0∞) *
      riemannianEDistOf g x y := by
    rw [ENNReal.coe_add, add_mul]
    exact (edist_add_add_le _ _ _ _).trans (add_le_add (hf x y) (hh x y))
  have hsum : (J (z+w) : M → ℝ) =ᵐ[μ] f+h := by
    rw [map_add]
    filter_upwards [Lp.coeFn_add (J z) (J w), hz, hw] with x hx h₁ h₂
    exact hx.trans (congrArg₂ (·+·) h₁ h₂)
  let e := fun (u : M → ℝ) => normGradSqFun g u
  have he : (fun x => g.inner x (gradFun g f x) (gradFun g h x)) =ᵐ[μ]
      (fun x => (e (f+h) x - e f x - e h x) / 2) := by
    filter_upwards [ae_mdiff_of_lip g hf, ae_mdiff_of_lip g hh] with x h₁ h₂
    change _ = (g.inner x (gradFun g (f+h) x) (gradFun g (f+h) x) - _ - _) / 2
    rw [Geometry.Operator.gradFun_add g h₁ h₂]
    simp only [map_add, add_apply]
    rw [g.symm x (gradFun g h x) (gradFun g f x)]
    change _ = (_ - g.inner x (gradFun g f x) (gradFun g f x) -
      g.inner x (gradFun g h x) (gradFun g h x)) / 2
    ring
  have hi := (integrable_normGradSq_compact_lipschitz g hs (hfc.add hhc)).sub
    (integrable_normGradSq_compact_lipschitz g hf hfc)
  change Integrable (fun x => e (f+h) x - e f x) μ at hi
  rw [integral_congr_ae he, integral_div, integral_sub hi
    (integrable_normGradSq_compact_lipschitz g hh hhc), integral_sub
    (integrable_normGradSq_compact_lipschitz g hs (hfc.add hhc))
    (integrable_normGradSq_compact_lipschitz g hf hfc)]
  change _ = ((∫ x, normGradSqFun g (f+h) x ∂μ) -
    (∫ x, normGradSqFun g f x ∂μ) - ∫ x, normGradSqFun g h x ∂μ) / 2
  rw [← tensorH1_compact_lipschitz_self_energy g hs (hfc.add hhc) (z+w) hsum,
    ← tensorH1_compact_lipschitz_self_energy g hf hfc z hz,
    ← tensorH1_compact_lipschitz_self_energy g hh hhc w hw, map_add, norm_add_sq_real]
  ring

end DifferentialGeometry
