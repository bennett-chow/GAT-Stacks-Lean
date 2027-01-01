import RicciFlow.VolumeDichotomy.SignedNormalFrame
import RicciFlow.VolumeDichotomy.SignedNormalProduct
import RicciFlow.VolumeDichotomy.SignedNormalRadial
import RicciFlow.VolumeDichotomy.SignedPotentialGradientDrift
import DifferentialGeometry.Geometry.Curvature.Bochner.WeitzenbockIdentity

/-! # Quadratic decay of the drift of the unit potential normal -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

private theorem inverse_length_bound {F S : ℝ} (hF : 11 ≤ F) (hS : S ≤ 5) :
    (Real.sqrt (F-S))⁻¹ ≤ 2 * signedBandError F := by
  have hp : 0 < F-S := by linarith
  have hq : 0 < 1+F := by linarith
  have h := Real.sqrt_le_sqrt (show (1+F)/4 ≤ F-S by linarith)
  rw [Real.sqrt_div hq.le, show Real.sqrt (4 : ℝ) = 2 by norm_num] at h
  have hi := (inv_le_inv₀ (Real.sqrt_pos.mpr hp)
    (div_pos (Real.sqrt_pos.mpr hq) (by norm_num : (0:ℝ)<2))).mpr h
  simpa [signedBandError, div_eq_mul_inv] using hi

private theorem unit_hess_estimate [NeZero (Module.finrank ℝ E)]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : gradientRicciSoliton g f 1) (hdim : Module.finrank ℝ E = 4) (x : M)
    (v w : TangentSpace I x) (hv : g.inner x v v = 1) (hw : g.inner x w w = 1)
    {K : ℝ} (hK : Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤ K) :
    |hessFun g f x v w| ≤ 1/2+4*K := by
  have h := hn x v w
  have hi := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic g x v w
  rw [hv,hw,Real.sqrt_one,one_mul] at hi
  have hr := ricciTensor_abs_le_dim_mul_rmNorm_of_unit g x v w hv hw
  rw [hdim] at hr
  norm_num at hr
  change |ricciTensor g x v w| ≤ 4 * Real.sqrt (normSq0S g x 4 (metricRm04 g x)) at hr
  have he : hessFun g f x v w = (1/2:ℝ)*g.inner x v w - ricciTensor g x v w := by linarith
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  linarith

set_option maxHeartbeats 1000000 in
-- Comparing horizontal and radial components elaborates several dependent moving frames.
private theorem normal_drift_pointwise [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (x : M) (hf : 11 ≤ f x) (hS : metricScalarAt g x ≤ 5)
    {A K : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hcurv : Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤ K)
    (hfirst : ∀ v : TangentSpace I x, g.inner x v v = 1 →
      tangentMetricNorm g x (metricCov g (potentialUnitNormal g f) x v) ≤ A*signedBandError (f x)) :
    tangentMetricNorm g x (normalDriftInFrame g f (potentialUnitNormal g f)
      (signedDifferentiationFrame g hdim x) x) ≤
      2*(4*A^2+16*(1/2+4*K)*A)*(signedBandError (f x))^2 := by
  classical
  let e := signedDifferentiationFrame g hdim x
  let δ := signedBandError (f x)
  let B := (1/2:ℝ)+4*K
  have hδ : 0 ≤ δ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hB : 0 < B := by dsimp [B]; positivity
  have hnorm := hn.2.2 x
  have hpos : 0 < normGradSqFun g f x := by linarith
  obtain ⟨ν,hν⟩ := potentialUnitNormal_exists_smooth_representative g f x hpos
  let G : SmoothTangentField (I := I) (M := M) :=
    ⟨gradFun g f,gradFun_contMDiff_total g f.contMDiff⟩
  let r : C^∞⟮I, M; ℝ⟯ := ⟨fun y => g.inner y (G y) (ν y),Metric.contMDiff_metric_inner g G ν⟩
  have hp : ∀ᶠ y in 𝓝 x, 0 < normGradSqFun g f y :=
    (normGradSqFun_continuous g f.contMDiff).continuousAt.eventually (isOpen_Ioi.mem_nhds hpos)
  have hu : (fun y => g.inner y (ν y) (ν y)) =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [hν,hp] with y hy h
    rw [hy]; exact potentialUnitNormal_unit g f y h
  have hG : (fun y => G y) =ᶠ[𝓝 x] fun y => Real.sqrt (normGradSqFun g f y) • ν y := by
    filter_upwards [hν,hp] with y hy h
    rw [hy,potentialUnitNormal,smul_smul,mul_inv_cancel₀ (Real.sqrt_pos.mpr h).ne',one_smul]
    rfl
  have hr : (r : M → ℝ) =ᶠ[𝓝 x] fun y => Real.sqrt (normGradSqFun g f y) := by
    filter_upwards [hG,hu] with y hy h
    change g.inner y (G y) (ν y) = _
    rw [hy,map_smul,smul_apply,smul_eq_mul,h,mul_one]
  have he : (fun y => G y) =ᶠ[𝓝 x] fun y => r y • ν y := by
    filter_upwards [hr,hG] with y hy h; rwa [hy]
  have hGx : G x = r x • ν x := he.self_of_nhds
  have hdν : metricCov g (fun y => ν y) x = metricCov g (potentialUnitNormal g f) x :=
    (metricCov g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq ν.mdifferentiableAt
      ((potentialUnitNormal_contMDiffAt g f.contMDiff x hpos).mdifferentiableAt (by simp))
      univ_mem hν
  have hunit (i : Fin 4) : g.inner x (e i x) (e i x) = 1 := by
    simpa [e] using signedDifferentiationFrame_orthonormal g hdim x i i
  let D := fun i : Fin 4 => metricCov g (fun y => ν y) x (e i x)
  have hD (i : Fin 4) : Real.sqrt (g.inner x (D i) (D i)) ≤ A*δ := by
    dsimp [D]; rw [hdν]; exact hfirst _ (hunit i)
  have hdr (i : Fin 4) : |mvfderiv I r x (e i x)| ≤ B := by
    have hc := IsMetricCompatible.mvfderiv_inner (leviCivitaConnectionOfMetric_isMetricCompatible g)
      (e i x) G.mdifferentiableAt ν.mdifferentiableAt
    change mvfderiv I r x (e i x) =
      g.inner x (metricCov g (fun y => G y) x (e i x)) (ν x) + g.inner x (G x) (D i) at hc
    rw [hGx,map_smul,smul_apply,smul_eq_mul,g.symm x (ν x) (D i),
      orthogonal_unit_derivative g ν hu,mul_zero,add_zero] at hc
    rw [hc]
    rw [show g.inner x (metricCov g (fun y => G y) x (e i x)) (ν x) =
      hessFun g f x (e i x) (ν x) from (hessFun_eq_cov_grad g f.contMDiff x _ _).symm]
    exact unit_hess_estimate hn.2.1 hdim x _ _ (hunit i) hu.self_of_nhds hcurv
  let L := normalDriftInFrame g f (fun y => ν y) e x
  have hperp (w : TangentSpace I x) (hw : g.inner x w w = 1) (ho : g.inner x (ν x) w = 0) :
      |g.inner x L w| ≤ 16*B*A*δ^2 := by
    have h₁ := normal_drift_horizontal_product g f r G ν e he w ho
    have h₂ := potential_gradient_drift_inner hn.2.1 x w
    change g.inner x (connLaplacianVector g (fun y => G y) x -
      metricCov g (fun y => G y) x (gradFun g f x)) w = -(1/2:ℝ)*g.inner x (G x) w at h₂
    rw [← signed_normalDrift_eq_connLaplacian_sub g f hdim x (fun y => G y)] at h₂
    change g.inner x (normalDriftInFrame g f (fun y => G y) e x) w =
      -(1/2:ℝ)*g.inner x (G x) w at h₂
    rw [hGx,map_smul,smul_apply,smul_eq_mul,ho,mul_zero,mul_zero] at h₂
    have hsum : |∑ i : Fin 4, mvfderiv I r x (e i x) * g.inner x (D i) w| ≤ 4*(B*(A*δ)) := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _i : Fin 4, B*(A*δ) := by
          apply Finset.sum_le_sum
          intro i _
          have hi := Riemannian.abs_inner_le_sqrt_mul_sqrt g x (D i) w
          rw [hw,Real.sqrt_one,mul_one] at hi
          rw [abs_mul]
          exact mul_le_mul (hdr i) (hi.trans (hD i)) (abs_nonneg _) hB.le
        _ = _ := by simp
    have hm : r x * g.inner x L w =
        -2*(∑ i : Fin 4, mvfderiv I r x (e i x)*g.inner x (D i) w) := by linarith only [h₁,h₂]
    have hrpos : 0 < r x := hr.self_of_nhds.symm ▸ Real.sqrt_pos.mpr hpos
    have hinv : (r x)⁻¹ ≤ 2*δ := by
      have hrx : r x = Real.sqrt (normGradSqFun g f x) := hr.self_of_nhds
      rw [hrx,show normGradSqFun g f x = f x - metricScalarAt g x by linarith]
      exact inverse_length_bound hf hS
    have hh := congrArg abs hm
    rw [abs_mul,abs_of_pos hrpos,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
    calc
      _ = (r x)⁻¹*(r x*|g.inner x L w|) := by field_simp
      _ ≤ (2*δ)*(2*(4*(B*(A*δ)))) := mul_le_mul hinv
        (hh.trans_le (mul_le_mul_of_nonneg_left hsum (by norm_num)))
        (mul_nonneg hrpos.le (abs_nonneg _)) (mul_nonneg (by norm_num) hδ)
      _ = _ := by ring
  have hrad : |g.inner x L (ν x)| ≤ 4*A^2*δ^2 := by
    have ht := normal_drift_radial_component g f ν e hu
    change g.inner x L (ν x) = -∑ i, g.inner x (D i) (D i) at ht
    rw [ht,abs_neg,abs_of_nonneg (Finset.sum_nonneg fun i _ => metric_inner_self_nonneg g x (D i))]
    calc
      _ ≤ ∑ _i : Fin 4, (A*δ)^2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [← Real.sq_sqrt (metric_inner_self_nonneg g x (D i))]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hD i) 2
      _ = _ := by simp; ring
  obtain ⟨b,hb,hON⟩ := exists_metric_basis_with_first (sectionalPointMetricData g x)
    hdim (ν x) hu.self_of_nhds
  change ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 at hON
  let H₀ := 4*A^2+16*B*A
  have hcoord (i : Fin 4) : |g.inner x L (b i)| ≤ H₀*δ^2 := by
    by_cases hi : i = 0
    · subst i; rw [hb]
      apply hrad.trans
      dsimp [H₀]
      nlinarith [mul_nonneg (by positivity : 0 ≤ 16*B*A) (sq_nonneg δ)]
    · have hp := hperp (b i) (by simpa using hON i i) (by rw [← hb,hON]; simp [Ne.symm hi])
      apply hp.trans
      dsimp [H₀]
      nlinarith [mul_nonneg (by positivity : 0 ≤ 4*A^2) (sq_nonneg δ)]
  have hcard : Fintype.card (Fin 4) = Module.finrank ℝ (TangentSpace I x) := by
    rw [Fintype.card_fin]; exact hdim.symm
  rw [← normalDriftInFrame_eq_smooth_germ g f e x ν _ hν]
  change Real.sqrt (g.inner x L L) ≤ 2*H₀*δ^2
  apply Real.sqrt_le_iff.mpr
  refine ⟨by dsimp [H₀]; positivity,?_⟩
  rw [Riemannian.inner_self_eq_sum_sq g x hcard (fun k => b k) hON L]
  calc
    _ ≤ ∑ _i : Fin 4, (H₀*δ^2)^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [g.symm x (b i) L,← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
    _ = _ := by simp; ring

section Band
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Quadratic decay of the true weighted rough Laplacian of the unit potential normal. -/
theorem original_normal_drift_bound_on_scalar_band_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ F C : ℝ, 11 ≤ F ∧ 0 < C ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      tangentMetricNorm g x (normalDriftInFrame g f (potentialUnitNormal g f)
        (signedDifferentiationFrame g hdim x) x) ≤ C*(signedBandError (f x))^2 := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨F,A,hF,hA,h₁⟩ := original_normal_derivative_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  obtain ⟨F',K,hF',hK,h₀⟩ := original_curvature_jet_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude 0
  refine ⟨max F F',2*(4*A^2+16*(1/2+4*K)*A),le_trans hF (le_max_left _ _),by positivity,?_⟩
  intro x hx hS
  have hxF := (le_max_left _ _).trans hx
  have h := h₀ x ((le_max_right _ _).trans hx) hS
  unfold curvDerivNorm curvDerivNormSq at h
  rw [curvCovDeriv_normSq_eq] at h
  exact normal_drift_pointwise hn hdim x (hF.trans hxF) hS hA.le hK.le h (h₁ x hxF hS)

end Band
end RicciFlow.VolumeDichotomy
