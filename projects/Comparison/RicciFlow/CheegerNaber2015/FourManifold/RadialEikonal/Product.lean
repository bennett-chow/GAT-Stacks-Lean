import RicciFlow.CheegerNaber2015.FourManifold.RadialEikonal.Pairing
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.LipschitzGreen
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.TentIntegral
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.CompactLipschitzProduct

/-! Signed zero-boundary tests and the weighted Dirichlet product rule. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure
  Geometry.Operator Geometry.Connection Analysis.Sobolev.IntrinsicLp Analysis.Sobolev.Chart
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A signed compact intrinsic Lipschitz function which vanishes off a set has its H¹
lift in the closure of compact smooth tests on that set. -/
theorem mem_scalarH10_of_compact_lipschitz (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} {L : ℝ≥0} {U : Set M}
    (hf : ∀ x y, edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hc : HasCompactSupport f) (hout : ∀ x ∉ U, f x = 0)
    (v : TensorH1Compl g 0 0)
    (hv : (tensorH1ScalarLpNoncompact g v : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] f) :
    v ∈ scalarH10 g U := by
  let μ := riemannianVolumeMeasure I M g
  let J := tensorH1ScalarLpNoncompact g
  have ha (x y : M) : edist |f x| |f y| ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y := by
    have hn := lipschitzWith_one_norm (f x) (f y)
    simpa only [Real.norm_eq_abs, ENNReal.coe_one,one_mul] using
      hn.trans (by simpa only [ENNReal.coe_one,one_mul] using hf x y)
  obtain ⟨w,hw⟩ := exists_tensorH1_of_compact_lipschitz g ha hc.abs
  have hwU := mem_scalarH10_of_nonnegative_compact_lipschitz g ha hc.abs
    (fun x => abs_nonneg (f x)) (fun x hx => by rw [hout x hx,abs_zero]) w hw
  have hp (x y : M) : edist (f x + |f x|) (f y + |f y|) ≤
      ((L+L : ℝ≥0) : ℝ≥0∞) * riemannianEDistOf g x y := by
    rw [ENNReal.coe_add,add_mul]
    exact (edist_add_add_le _ _ _ _).trans (add_le_add (hf x y) (ha x y))
  have hrep : (J (v+w) : M → ℝ) =ᵐ[μ] fun x => f x + |f x| := by
    rw [map_add]
    filter_upwards [Lp.coeFn_add (J v) (J w),hv,hw] with x hx hy hz
    exact hx.trans (congrArg₂ (·+·) hy hz)
  have hs := mem_scalarH10_of_nonnegative_compact_lipschitz g hp (hc.add hc.abs)
    (fun x => by linarith [neg_abs_le (f x)]) (fun x hx => by rw [hout x hx]; simp) (v+w) hrep
  simpa only [add_sub_cancel_right] using (scalarH10 g U).sub_mem hs hwU

/-- Green's product rule with a possibly nonsmooth compact Lipschitz factor. The second
term differentiates the smooth test twice, so the square of the Lipschitz factor needs
only its values when one passes to a varying harmonic chart. -/
theorem tensorH1_compact_lipschitz_product_energy [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {L : ℝ≥0}
    (hf : ∀ x y, edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hc : HasCompactSupport f) (P : compactlySupportedSmoothFunctions I M)
    (z w : TensorH1Compl g 0 0)
    (hz : (tensorH1ScalarLpNoncompact g z : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] f)
    (hw : (tensorH1ScalarLpNoncompact g w : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
      (fun y => P.val y * f y)) :
    let μ := riemannianVolumeMeasure I M g
    ⟪tensorCovGradL2Compl g 0 0 z, tensorCovGradL2Compl g 0 0 w⟫_ℝ =
      (∫ x, P.val x * normGradSqFun g f x ∂μ) -
      (∫ x, f x ^ 2 * laplacian (LeviCivita g) g P.val x ∂μ) / 2 := by
  intro μ
  obtain ⟨K,hK,hc'⟩ := exists_intrinsic_lipschitz_compact_mul g P.val.contMDiff P.property hf
  rw [tensorH1_compact_lipschitz_mixed_energy g hf hK hc hc' z w hz hw]
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuous (intrinsic_lip_cont g hf)
  have hb x : ‖f x‖ ≤ (Real.toNNReal A : ℝ) := (hA x).trans (Real.le_coe_toNNReal A)
  have hsq := lipschitzWith_mul_of_support_bound (show LipschitzWith L f from hf)
    (show LipschitzWith L f from hf) hb (fun x _ => hb x)
  have hgreen := integral_inner_gradFun_eq_neg_integral_lipschitz_test_laplacian g
    P.val.contMDiff hsq hc.mul_right
  let J := fun x => g.inner x (gradFun g (fun y => f y * f y) x) (gradFun g P.val x)
  have eqn : (fun x => g.inner x (gradFun g f x) (gradFun g (fun y => P.val y * f y) x)) =ᵐ[μ]
      (fun x => P.val x * normGradSqFun g f x + J x / 2) := by
    filter_upwards [ae_mdiff_of_lip g hf] with x hx
    have hP := P.val.contMDiff.mdifferentiable (by simp) x
    change g.inner x (gradientFun g f x) (gradientFun g _ x) =
      P.val x * g.inner x (gradientFun g f x) (gradientFun g f x) +
      g.inner x (gradientFun g _ x) (gradientFun g P.val x) / 2
    rw [gradientFun_mul g hP hx,gradientFun_mul_self g hx]
    simp only [map_add,map_smul,smul_apply,smul_eq_mul]
    ring
  obtain ⟨B,hB⟩ := P.property.exists_bound_of_continuous P.val.contMDiff.continuous
  have hi := (integrable_normGradSq_compact_lipschitz g hf hc).bdd_mul
    P.val.contMDiff.continuous.aestronglyMeasurable (Eventually.of_forall hB)
  rw [integral_congr_ae eqn, integral_add hi (hgreen.1.div_const 2), integral_div]
  change _ + (∫ x, g.inner x (gradFun g _ x) (gradFun g _ x) ∂μ) / 2 = _
  rw [hgreen.2]
  simp only [pow_two, laplacian_levi_eq g P.val.contMDiff, neg_div, sub_eq_add_neg]
  rfl

end DifferentialGeometry
