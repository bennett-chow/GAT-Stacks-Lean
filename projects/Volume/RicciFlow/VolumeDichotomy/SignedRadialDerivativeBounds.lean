import RicciFlow.VolumeDichotomy.SignedRadialDerivativeCodazzi
import RicciFlow.VolumeDichotomy.SignedBandRadialBounds
import RicciFlow.VolumeDichotomy.ScalarSpatialDifferential
import DifferentialGeometry.Geometry.Metric.RicciSoliton.WeightedRicci
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Operations

/-! # First derivative bounds for radial curvature slots

Source: `VolumeDichotomy02.tex`, §4, paragraph preceding `eq:signed-projection`.
Differentiate the soliton identity from MSM293, `tex/Chapter-02.tex`,
Proposition `RmCurvature` and equation `Is I-4.99`, retaining the Hessian term.
The zero-AVR curvature jets provide uniform bounds through order two on S≤5.
-/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [I.Boundaryless] [SigmaCompactSpace M] in
/-- A unit component of the genuine second covariant Ricci derivative is
controlled by a dimensional multiple of the genuine second Rm derivative. -/
theorem ricci_second_derivative_unit_component_abs_le
    (g : SmoothRiemannianMetric I M) (x : M) (D X Y Z : TangentSpace I x)
    (hD : g.inner x D D = 1) (hX : g.inner x X X = 1)
    (hY : g.inner x Y Y = 1) (hZ : g.inner x Z Z = 1) :
    |iterCov g 2 (metricRicci g) 2 x ![D,X,Y,Z]| ≤
      Real.sqrt ((Module.finrank ℝ E : ℝ)^6) * curvDerivNorm 2 g x := by
  have hRic : metricRicci g = metricTraceCovariantFourField g (metricRm04 g) := by
    simpa only [metricRicci, metricRm04, metricCov] using
      (levi_civita_ricci_section_eq_riemann_trace g)
  have hnorm : normSq0S g x 4 (iterCov g 2 (metricRicci g) 2 x) ≤
      (Module.finrank ℝ E : ℝ)^6 * normSq0S g x 6 (iterCov g 4 (metricRm04 g) 2 x) := by
    rw [hRic]
    exact iterRic_normSq_le g (metricRm04 g) 2 x
  have hsqrt := Real.sqrt_le_sqrt hnorm
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ)^6)] at hsqrt
  have hjet : Real.sqrt (normSq0S g x 6 (iterCov g 4 (metricRm04 g) 2 x)) =
      curvDerivNorm 2 g x := by
    rw [curvDerivNorm, curvDerivNormSq, curvCovDeriv_normSq_eq]
  rw [hjet] at hsqrt
  have hb := abs_apply_le_norm0S g x 4 (iterCov g 2 (metricRicci g) 2 x) ![D,X,Y,Z]
  have hu (k : Fin 4) : g.inner x (![D,X,Y,Z] k) (![D,X,Y,Z] k) = 1 := by
    fin_cases k <;> assumption
  have hb' : |iterCov g 2 (metricRicci g) 2 x ![D,X,Y,Z]| ≤
      Real.sqrt (normSq0S g x 4 (iterCov g 2 (metricRicci g) 2 x)) := by
    simpa only [hu, Real.sqrt_one, Finset.prod_const_one, mul_one] using hb
  exact hb'.trans hsqrt


/-- The soliton equation bounds the derivative of the actual potential gradient. -/
theorem soliton_gradient_derivative_norm_le_curvature
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (x : M) (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (V : TangentSpace I x) (hV : g.inner x V V = 1)
    {K : ℝ} (hK : 0 ≤ K)
    (hRm : Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤ K) :
    let D := (LeviCivita g).toFun (gradFun g f) x V
    Real.sqrt (g.inner x D D) ≤ 2 * (1/2 + 4*K) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let D := (LeviCivita g).toFun (gradFun g f) x V
  let A : ℝ := 1/2+4*K
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hc (k : Fin 4) : |g.inner x D (b k)| ≤ A := by
    have hu : g.inner x (b k) (b k) = 1 := by simpa using hON k k
    have hinner := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic
      g x V (b k)
    rw [hV,hu,Real.sqrt_one,one_mul] at hinner
    have hric := ricciTensor_abs_le_dim_mul_rmNorm_of_unit g x V (b k) hV hu
    rw [hdim] at hric
    norm_num at hric
    change |ricciTensor g x V (b k)| ≤
      4 * Real.sqrt (normSq0S g x 4 (metricRm04 g x)) at hric
    have hric' : |ricciTensor g x V (b k)| ≤ 4*K := by linarith
    have hh := hn.2.1 x V (b k)
    have he : hessFun g f x V (b k) =
        (1/2:ℝ)*g.inner x V (b k)-ricciTensor g x V (b k) := by linarith
    change |g.inner x ((LeviCivita g).toFun (gradFun g f) x V) (b k)| ≤ A
    rw [← hessFun_eq_cov_grad g f.contMDiff x V (b k),he]
    calc
      _ ≤ |(1/2:ℝ)*g.inner x V (b k)| + |ricciTensor g x V (b k)| := abs_sub _ _
      _ ≤ A := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<1/2)]; dsimp [A]; linarith
  have hcard : Fintype.card (Fin 4) = Module.finrank ℝ (TangentSpace I x) := by
    rw [Fintype.card_fin]
    change 4 = Module.finrank ℝ E
    exact hdim.symm
  have hnorm := Riemannian.inner_self_eq_sum_sq g x hcard (fun k => b k) hON D
  have hsum : g.inner x D D ≤ 4*A^2 := by
    rw [hnorm]
    calc
      _ ≤ ∑ _k : Fin 4, A^2 := by
        apply Finset.sum_le_sum
        intro k _
        rw [g.symm x (b k) D, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hc k) 2
      _ = _ := by simp
  change Real.sqrt (g.inner x D D) ≤ _
  apply (Real.sqrt_le_iff).mpr
  constructor
  · positivity
  · dsimp only [A] at hsum
    nlinarith

omit [I.Boundaryless] [SigmaCompactSpace M] in
/-- Three unit slots leave precisely the length of the fourth slot. -/
theorem rm_three_unit_abs_le
    (g : SmoothRiemannianMetric I M) (x : M) (X Y Z W : TangentSpace I x)
    (hX : g.inner x X X = 1) (hY : g.inner x Y Y = 1) (hZ : g.inner x Z Z = 1) :
    |metricRm04 g x ![X,Y,Z,W]| ≤
      Real.sqrt (normSq0S g x 4 (metricRm04 g x)) * Real.sqrt (g.inner x W W) := by
  have h := abs_apply_le_norm0S g x 4 (metricRm04 g x) ![X,Y,Z,W]
  simpa [Fin.prod_univ_four,hX,hY,hZ] using h

/-- The radial slot of ∇Rm decays by differentiated soliton Codazzi.
The Hessian term is retained, rather than treating ∇f as parallel. -/
theorem soliton_rm_derivative_potential_normal_abs_le
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (x : M) (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (D X Y Z : TangentSpace I x)
    (hD : g.inner x D D = 1) (hX : g.inner x X X = 1)
    (hY : g.inner x Y Y = 1) (hZ : g.inner x Z Z = 1)
    {K₀ K₂ : ℝ} (hK₀ : 0 ≤ K₀)
    (hRm : Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤ K₀)
    (hjet : curvDerivNorm 2 g x ≤ K₂) :
    |iterCov g 4 (metricRm04 g) 1 x ![D,X,Y,Z,potentialUnitNormal g f x]| ≤
      (Real.sqrt (normGradSqFun g f x))⁻¹ * (128*K₂+K₀*(1+8*K₀)) := by
  have hslot : iterCov g 4 (metricRm04 g) 1 x ![D,X,Y,Z,potentialUnitNormal g f x] =
      (Real.sqrt (normGradSqFun g f x))⁻¹ *
        iterCov g 4 (metricRm04 g) 1 x ![D,X,Y,Z,gradFun g f x] := by
    have he := (iterCov g 4 (metricRm04 g) 1 x).map_update_smul
      (![D,X,Y,Z,gradFun g f x]) (4 : Fin 5) (Real.sqrt (normGradSqFun g f x))⁻¹
      (gradFun g f x)
    have hL : Function.update (![D,X,Y,Z,gradFun g f x]) (4 : Fin 5)
        ((Real.sqrt (normGradSqFun g f x))⁻¹ • gradFun g f x) =
        ![D,X,Y,Z,potentialUnitNormal g f x] := by
      funext k; fin_cases k <;> simp [potentialUnitNormal]
    have hR : Function.update (![D,X,Y,Z,gradFun g f x]) (4 : Fin 5)
        (gradFun g f x) = ![D,X,Y,Z,gradFun g f x] := by
      funext k; fin_cases k <;> simp
    simpa only [hL,hR,smul_eq_mul] using he
  have h1 := ricci_second_derivative_unit_component_abs_le g x D X Y Z hD hX hY hZ
  have h2 := ricci_second_derivative_unit_component_abs_le g x D Y X Z hD hY hX hZ
  rw [hdim] at h1 h2
  norm_num at h1 h2
  have hgrad := soliton_gradient_derivative_norm_le_curvature hn hdim x b hON D hD hK₀ hRm
  have h3 := rm_three_unit_abs_le g x X Y Z
    ((LeviCivita g).toFun (gradFun g f) x D) hX hY hZ
  have h3' : |metricRm04 g x ![X,Y,Z,(LeviCivita g).toFun (gradFun g f) x D]| ≤
      K₀*(1+8*K₀) := by
    apply h3.trans
    have hh := mul_le_mul hRm hgrad (Real.sqrt_nonneg _) hK₀
    nlinarith
  rw [hslot, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    soliton_rm_derivative_gradient_eq hn.2.1]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have ha := abs_sub (iterCov g 2 (metricRicci g) 2 x ![D,X,Y,Z])
    (iterCov g 2 (metricRicci g) 2 x ![D,Y,X,Z])
  have hb := abs_sub
    (iterCov g 2 (metricRicci g) 2 x ![D,X,Y,Z] -
      iterCov g 2 (metricRicci g) 2 x ![D,Y,X,Z])
    (metricRm04 g x ![X,Y,Z,(LeviCivita g).toFun (gradFun g f) x D])
  nlinarith

end RicciFlow.VolumeDichotomy

namespace RicciFlow.VolumeDichotomy
open MeasureTheory ProbabilityTheory
open DifferentialGeometry.PDE.RicciFlow.Soliton
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)] in
private theorem signed_radial_inverse_gradient_bound
    (hn : normalizedGradientRicciSoliton g f) (x : M)
    (hF : 11 ≤ f x) (hS : metricScalarAt g x ≤ 5) :
    (Real.sqrt (normGradSqFun g f x))⁻¹ ≤ 2*signedBandError (f x) := by
  have hnorm := hn.2.2 x
  have hp : 0 < f x-metricScalarAt g x := by linarith
  have hq : 0 < 1+f x := by linarith
  have hh : (1+f x)/4 ≤ f x-metricScalarAt g x := by linarith
  have hs := Real.sqrt_le_sqrt hh
  rw [Real.sqrt_div hq.le, show Real.sqrt (4 : ℝ) = 2 by norm_num] at hs
  have hi := (inv_le_inv₀ (Real.sqrt_pos.mpr hp)
    (div_pos (Real.sqrt_pos.mpr hq) (by norm_num : (0:ℝ)<2))).mpr hs
  rw [show normGradSqFun g f x = f x-metricScalarAt g x by linarith]
  simpa [signedBandError, div_eq_mul_inv] using hi

/-- Original-metric ∇Rm with a radial curvature slot is O((1+f)^(-1/2))
on the bounded scalar exterior. The derivative slot is arbitrary and unit. -/
theorem original_radial_derivative_bound_on_scalar_band_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ F C : ℝ, 11 ≤ F ∧ 0 < C ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∀ D X Y Z : TangentSpace 𝓘(ℝ, E) x,
      g.inner x D D = 1 → g.inner x X X = 1 →
      g.inner x Y Y = 1 → g.inner x Z Z = 1 →
      |iterCov g 4 (metricRm04 g) 1 x ![D,X,Y,Z,potentialUnitNormal g f x]| ≤
        C*signedBandError (f x) := by
  obtain ⟨F₀,K₀,hF₀,hK₀,hjet₀⟩ := original_curvature_jet_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude 0
  obtain ⟨F₂,K₂,hF₂,hK₂,hjet₂⟩ := original_curvature_jet_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude 2
  refine ⟨max F₀ F₂,2*(128*K₂+K₀*(1+8*K₀)),hF₀.trans (le_max_left _ _),by positivity,?_⟩
  intro x hfx hS D X Y Z hD hX hY hZ
  have hfx₀ := (le_max_left F₀ F₂).trans hfx
  have hfx₂ := (le_max_right F₀ F₂).trans hfx
  have hh := hn.2.2 x
  have hp : 0 < normGradSqFun g f x := by linarith
  obtain ⟨b,_,hON⟩ := exists_metric_basis_with_first (sectionalPointMetricData g x)
    hdim (potentialUnitNormal g f x) (potentialUnitNormal_unit g f x hp)
  have hRm : Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤ K₀ := by
    have hj := hjet₀ x hfx₀ hS
    unfold curvDerivNorm curvDerivNormSq at hj
    rw [curvCovDeriv_normSq_eq] at hj
    exact hj
  have hb := soliton_rm_derivative_potential_normal_abs_le hn hdim x b hON
    D X Y Z hD hX hY hZ hK₀.le hRm (hjet₂ x hfx₂ hS)
  apply hb.trans
  have hi := mul_le_mul_of_nonneg_right
    (signed_radial_inverse_gradient_bound hn x (hF₀.trans hfx₀) hS)
    (show 0 ≤ 128*K₂+K₀*(1+8*K₀) by positivity)
  nlinarith

end RicciFlow.VolumeDichotomy
