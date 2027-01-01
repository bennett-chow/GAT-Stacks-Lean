import RicciFlow.VolumeDichotomy.SignedPlaneFirstOrderComparison

/-! # Bounds for the first-order horizontal Einstein comparison error -/
noncomputable section
open Bundle Manifold Set MeasureTheory ProbabilityTheory DifferentialGeometry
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

/-- A mixed Ricci component costs the length of its nonunit slot. -/
theorem ricci_nonunit_unit_abs_le_rm_norm
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 4)
    (x : M) (W n : TangentSpace I x) (hn : g.inner x n n = 1) :
    |ricciTensor g x W n| ≤ 4 *
      Real.sqrt (normSq0S g x 4 (metricRm04 g x)) * Real.sqrt (g.inner x W W) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let B := fun i : Fin (Module.finrank ℝ E) => smoothOrthoFrame g x i x
  have hB (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0 :=
    smoothOrthoFrame_orthonormal_at_center g x i j
  rw [ricciTensor_eq_orthonormal_trace g x W n B hB]
  calc
    _ ≤ ∑ i, |g.inner x (riemannOp (LeviCivita g) x (B i) W n) (B i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ E),
        Real.sqrt (normSq0S g x 4 (metricRm04 g x)) * Real.sqrt (g.inner x W W) := by
      apply Finset.sum_le_sum
      intro i _
      have hh := abs_apply_le_norm0S g x 4 (metricRm04At g x) (vec4 (B i) W n (B i))
      rw [metricRm04At_inner] at hh
      simpa [vec4,Fin.prod_univ_four,hn,hB,metricCov,LeviCivita] using hh
    _ = _ := by simp [hdim,mul_assoc]

omit [I.Boundaryless] in
/-- Inserting one arbitrary vector in the first Rm slot costs its length. -/
theorem rm_nonunit_three_unit_abs_le
    (g : SmoothRiemannianMetric I M) (x : M) (W U V n : TangentSpace I x)
    (hU : g.inner x U U = 1) (hV : g.inner x V V = 1) (hn : g.inner x n n = 1) :
    |metricRm04 g x ![W,U,V,n]| ≤
      Real.sqrt (normSq0S g x 4 (metricRm04 g x)) * Real.sqrt (g.inner x W W) := by
  have hh := abs_apply_le_norm0S g x 4 (metricRm04 g x) ![W,U,V,n]
  simpa [Fin.prod_univ_four,hU,hV,hn] using hh

end RicciFlow.VolumeDichotomy

namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual horizontal Hodge matrix differs from the negative Einstein
restriction by a uniform O((1+f)^(-1/2)) term. -/
theorem original_horizontal_hodge_negative_einstein_bound_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ F C : ℝ, 11 ≤ F ∧ 0 < C ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∀ b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) x),
      (∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) →
      b 0 = potentialUnitNormal g f x → ∀ i j : Fin 3,
      |pointwiseHorizontalHodgeMatrix g x (fun k => b k.succ) i j -
        negativeEinsteinTensor g x ![b i.succ,b j.succ]| ≤ C*signedBandError (f x) := by
  obtain ⟨F,C,hF,hC,hbound⟩ := original_radial_bounds_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  refine ⟨F,2*C,hF,by positivity,?_⟩
  intro x hfx hS b hON hnormal i j
  have hu (k : Fin 4) : g.inner x (b k) (b k) = 1 := by simpa using hON k k
  have hb := hbound x hfx hS (b 0) (b i.succ) (b j.succ) (hu 0) (hu _) (hu _)
  have hr := (hbound x hfx hS (b 0) (b 0) (b 0) (hu 0) (hu 0) (hu 0)).2
  rw [← hnormal] at hb hr
  rw [horizontal_hodge_sub_negative_einstein_eq g x b hON]
  have hi := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic
    g x (b i.succ) (b j.succ)
  rw [hu,hu,Real.sqrt_one,one_mul] at hi
  have hp : |-ricciTensor g x (b 0) (b 0) * g.inner x (b i.succ) (b j.succ)| ≤
      C*signedBandError (f x) := by
    rw [abs_mul,abs_neg]
    exact (mul_le_mul_of_nonneg_left hi (abs_nonneg _)).trans (by simpa using hr)
  exact (abs_add_le _ _).trans (by linarith [hb.1])

/-- Every mixed radial first Ricci derivative has uniform scalar-band decay. -/
theorem original_mixed_radial_ricci_derivative_bound_on_scalar_band_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ F C : ℝ, 11 ≤ F ∧ 0 < C ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∀ D V : TangentSpace 𝓘(ℝ, E) x,
      g.inner x D D = 1 → g.inner x V V = 1 →
      |iterCov g 2 (metricRicci g) 1 x ![D,potentialUnitNormal g f x,V]| ≤
        C*signedBandError (f x) := by
  obtain ⟨F,C,hF,hC,hbound⟩ := original_radial_derivative_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  refine ⟨F,4*C,hF,by positivity,?_⟩
  intro x hfx hS D V hD hV
  have hh := hn.2.2 x
  have hp : 0 < normGradSqFun g f x := by linarith
  have hu := potentialUnitNormal_unit g f x hp
  obtain ⟨b,_,hON⟩ := exists_metric_basis_with_first (sectionalPointMetricData g x)
    hdim (potentialUnitNormal g f x) hu
  have hb := mixed_radial_ricci_derivative_abs_le_of_radial_rm g x b hON D
    (potentialUnitNormal g f x) V hV
    (fun X Y Z hX hY hZ => hbound x hfx hS D X Y Z hD hX hY hZ)
  nlinarith

/-- Radial components of the actual first Ricci derivative have uniform decay. -/
theorem original_radial_ricci_derivative_bound_on_scalar_band_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ F C : ℝ, 11 ≤ F ∧ 0 < C ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∀ D : TangentSpace 𝓘(ℝ, E) x, g.inner x D D = 1 →
      |iterCov g 2 (metricRicci g) 1 x
        ![D,potentialUnitNormal g f x,potentialUnitNormal g f x]| ≤ C*signedBandError (f x) := by
  obtain ⟨F,C,hF,hC,hbound⟩ :=
    original_mixed_radial_ricci_derivative_bound_on_scalar_band_of_zero_avr
      hn hdim hzero κ hcompare hreg hexclude
  refine ⟨F,C,hF,hC,?_⟩
  intro x hfx hS D hD
  have hh := hn.2.2 x
  have hp : 0 < normGradSqFun g f x := by linarith
  exact hbound x hfx hS D (potentialUnitNormal g f x) hD (potentialUnitNormal_unit g f x hp)

/-- The differentiated comparison error retains every moving-normal term.
This is the product-rule expression for ∇[-Ric(v,v)g+Rm(v,.,.,v)]. -/
theorem original_horizontal_einstein_error_first_order_bound_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ F C : ℝ, 11 ≤ F ∧ 0 < C ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∀ D U V : TangentSpace 𝓘(ℝ, E) x,
      g.inner x D D = 1 → g.inner x U U = 1 → g.inner x V V = 1 →
      let n := potentialUnitNormal g f x
      let N := (LeviCivita g).toFun (potentialUnitNormal g f) x D
      |-(iterCov g 2 (metricRicci g) 1 x ![D,n,n] +
          ricciTensor g x N n + ricciTensor g x n N) * g.inner x U V +
        iterCov g 4 (metricRm04 g) 1 x ![D,n,U,V,n] +
        metricRm04 g x ![N,U,V,n] + metricRm04 g x ![n,U,V,N]| ≤
        C*signedBandError (f x) := by
  obtain ⟨F₀,K,hF₀,hK,hjet⟩ := original_curvature_jet_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude 0
  obtain ⟨F₁,A,hF₁,hA,hnorm⟩ := original_normal_derivative_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  obtain ⟨F₂,B,hF₂,hB,hrad⟩ := original_radial_derivative_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  obtain ⟨F₃,C,hF₃,hC,hric⟩ := original_radial_ricci_derivative_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  refine ⟨max F₀ (max F₁ (max F₂ F₃)),C+B+10*K*A,
    hF₀.trans (le_max_left _ _),by positivity,?_⟩
  intro x hfx hS D U V hD hU hV
  have hx₀ := (le_max_left F₀ (max F₁ (max F₂ F₃))).trans hfx
  have hx₁ := (le_max_left F₁ (max F₂ F₃)).trans
    ((le_max_right F₀ (max F₁ (max F₂ F₃))).trans hfx)
  have hx₂ := (le_max_left F₂ F₃).trans ((le_max_right F₁ (max F₂ F₃)).trans
    ((le_max_right F₀ (max F₁ (max F₂ F₃))).trans hfx))
  have hx₃ := (le_max_right F₂ F₃).trans ((le_max_right F₁ (max F₂ F₃)).trans
    ((le_max_right F₀ (max F₁ (max F₂ F₃))).trans hfx))
  let n := potentialUnitNormal g f x
  let N := (LeviCivita g).toFun (potentialUnitNormal g f) x D
  have hh := hn.2.2 x
  have hp : 0 < normGradSqFun g f x := by linarith
  have hu : g.inner x n n = 1 := potentialUnitNormal_unit g f x hp
  have hRm : Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤ K := by
    have hj := hjet x hx₀ hS
    unfold curvDerivNorm curvDerivNormSq at hj
    rw [curvCovDeriv_normSq_eq] at hj
    exact hj
  have hN : Real.sqrt (g.inner x N N) ≤ A*signedBandError (f x) := hnorm x hx₁ hS D hD
  have hr : |ricciTensor g x N n| ≤ 4*K*A*signedBandError (f x) := by
    apply (ricci_nonunit_unit_abs_le_rm_norm g hdim x N n hu).trans
    have hm := mul_le_mul hRm hN (Real.sqrt_nonneg _) hK.le
    nlinarith
  have h₀ : |iterCov g 2 (metricRicci g) 1 x ![D,n,n]| ≤ C*signedBandError (f x) :=
    hric x hx₃ hS D hD
  have h₁ : |iterCov g 4 (metricRm04 g) 1 x ![D,n,U,V,n]| ≤ B*signedBandError (f x) :=
    hrad x hx₂ hS D n U V hD hu hU hV
  have h₂ : |metricRm04 g x ![N,U,V,n]| ≤ K*A*signedBandError (f x) := by
    apply (rm_nonunit_three_unit_abs_le g x N U V n hU hV hu).trans
    have hm := mul_le_mul hRm hN (Real.sqrt_nonneg _) hK.le
    nlinarith
  have h₃ : |metricRm04 g x ![n,U,V,N]| ≤ K*A*signedBandError (f x) := by
    apply (rm_three_unit_abs_le g x n U V N hu hU hV).trans
    have hm := mul_le_mul hRm hN (Real.sqrt_nonneg _) hK.le
    nlinarith
  have hinner := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic g x U V
  rw [hU,hV,Real.sqrt_one,one_mul] at hinner
  change |-(iterCov g 2 (metricRicci g) 1 x ![D,n,n] +
      ricciTensor g x N n + ricciTensor g x n N) * g.inner x U V +
      iterCov g 4 (metricRm04 g) 1 x ![D,n,U,V,n] +
      metricRm04 g x ![N,U,V,n] + metricRm04 g x ![n,U,V,N]| ≤ _
  rw [ricciTensor_symm g x n N]
  have hsum : |iterCov g 2 (metricRicci g) 1 x ![D,n,n] +
      ricciTensor g x N n + ricciTensor g x N n| ≤
      (C+8*K*A)*signedBandError (f x) := by
    have ha := abs_add_le (iterCov g 2 (metricRicci g) 1 x ![D,n,n]) (ricciTensor g x N n)
    have hb := abs_add_le
      (iterCov g 2 (metricRicci g) 1 x ![D,n,n]+ricciTensor g x N n) (ricciTensor g x N n)
    nlinarith
  have hprod : |-(iterCov g 2 (metricRicci g) 1 x ![D,n,n] +
      ricciTensor g x N n + ricciTensor g x N n) * g.inner x U V| ≤
      (C+8*K*A)*signedBandError (f x) := by
    rw [abs_mul,abs_neg]
    exact (mul_le_mul_of_nonneg_left hinner (abs_nonneg _)).trans (by simpa using hsum)
  have ha := abs_add_le
    (-(iterCov g 2 (metricRicci g) 1 x ![D,n,n] + ricciTensor g x N n +
      ricciTensor g x N n) * g.inner x U V)
    (iterCov g 4 (metricRm04 g) 1 x ![D,n,U,V,n])
  have hb := abs_add_le
    (-(iterCov g 2 (metricRicci g) 1 x ![D,n,n] + ricciTensor g x N n +
      ricciTensor g x N n) * g.inner x U V +
      iterCov g 4 (metricRm04 g) 1 x ![D,n,U,V,n]) (metricRm04 g x ![N,U,V,n])
  have hc := abs_add_le
    (-(iterCov g 2 (metricRicci g) 1 x ![D,n,n] + ricciTensor g x N n +
      ricciTensor g x N n) * g.inner x U V +
      iterCov g 4 (metricRm04 g) 1 x ![D,n,U,V,n] + metricRm04 g x ![N,U,V,n])
    (metricRm04 g x ![n,U,V,N])
  nlinarith

end RicciFlow.VolumeDichotomy
