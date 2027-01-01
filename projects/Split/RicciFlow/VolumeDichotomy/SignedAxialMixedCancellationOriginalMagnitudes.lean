/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialMixedCancellationOriginalAxial
import RicciFlow.VolumeDichotomy.SignedAxialMixedCancellationDerivedBounds
import RicciFlow.VolumeDichotomy.SignedAxialMixedCancellationRadial
import RicciFlow.VolumeDichotomy.SignedIntrinsicTopFloor
import RicciFlow.VolumeDichotomy.SignedIntrinsicGradientBounds
import RicciFlow.VolumeDichotomy.SignedRadialSpectralValues
import RicciFlow.VolumeDichotomy.SignedUnorientedEnergyBound
import RicciFlow.VolumeDichotomy.SignedAxialEnergyBounds
import RicciFlow.VolumeDichotomy.SignedBianchiExteriorBoundsPrincipal
import RicciFlow.VolumeDichotomy.SignedPlaneDivergenceConclusion

/-! # Uniform physical magnitudes on the original exterior ratio band -/
noncomputable section
open Bundle Filter Set MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology BigOperators Matrix
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A single constant before the joining scale controls every actual operand
needed in the physical residual estimate. The local principal line is arbitrary. -/
theorem original_axial_mixed_magnitudes_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ a : ℝ, 0 < a ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) a) :
    ∃ C δ₀ : ℝ, 1 ≤ C ∧ 0 < δ₀ ∧ ∀ δ ∈ Ioc 0 δ₀, ∃ F : ℝ, 11 ≤ F ∧
      ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      let μ := fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y)
      (μ x 1+μ x 2)/μ x 0 ≤ 4*δ →
      ∀ (ν n : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M))
        (w b ζ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯),
      BianchiActualPrincipalGerm g f x ν n →
      ((w : M → ℝ) =ᶠ[𝓝 x] fun y => μ y 0) →
      ((b : M → ℝ) =ᶠ[𝓝 x] fun y => μ y 1+μ y 2) →
      ((ζ : M → ℝ) =ᶠ[𝓝 x] fun y => 8*w y/(w y-b y/2)) → |b x| ≤ 1 →
      let frame := signedDifferentiationFrame g hdim x
      let X := Real.sqrt (∑ i, g.inner x (metricCov g (fun y => n y) x (frame i x))
        (metricCov g (fun y => n y) x (frame i x)))
      let D := axialMixedDefectGradient g w b x
      let Y := Real.sqrt (g.inner x D D)
      let G := Real.sqrt (normGradSqFun g w x)
      let Z := bianchiHorizontalTestField g ν n w ζ x
      let e := signedBandError (f x)
      g.inner x (ν x) (ν x) = 1 ∧ g.inner x (n x) (n x) = 1 ∧
      g.inner x (ν x) (n x) = 0 ∧ e ∈ Icc 0 1 ∧
      0 < w x ∧ |w x| ≤ C ∧ |(w x)⁻¹| ≤ C ∧ 1/C ≤ w x-b x/2 ∧
      X ≤ C ∧ Y ≤ C ∧ G ≤ C ∧
      |mvfderiv 𝓘(ℝ, E) w x (n x)| ≤ C*(X+e) ∧
      Real.sqrt (normGradSqFun g b x) ≤ Y+C*|b x| ∧
      |mvfderiv 𝓘(ℝ, E) b x (n x)| ≤ Y+C*|b x| *|mvfderiv 𝓘(ℝ, E) w x (n x)| ∧
      |mvfderiv 𝓘(ℝ, E) w x (ν x)| ≤ C*e ∧
      |mvfderiv 𝓘(ℝ, E) b x (ν x)| ≤ C*e ∧
      |g.inner x (ν x) (projectedEvolutionFieldDerivative g n n x)| ≤ C*e ∧
      |covDiv0SField g (signedPlaneTensor g ν) x ![Z] +
        (b x/2)*g.inner x (projectedEvolutionFieldDerivative g ν ν x) Z| ≤ C*e*G := by
  obtain ⟨a,F₀,ha,hF₀,hfloor⟩ := original_intrinsic_top_gap_floor_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hvol
  obtain ⟨L,δL,hL,hδL,hgrad⟩ := original_signed_spectral_gradients_on_ratio_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hvol
  obtain ⟨B,δB,hB,hδB,henergy⟩ := original_unoriented_axial_energy_bound_on_ratio_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hvol
  obtain ⟨R,δR,hR,hδR,hrad⟩ := original_radial_signed_spectrum_on_ratio_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hvol
  obtain ⟨FA,A,hFA,hA,hax⟩ := original_axial_mixed_top_axial_derivative_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  obtain ⟨FQ,Q,hFQ,hQ,hq⟩ := original_axial_mixed_radial_acceleration_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  obtain ⟨FE,J,hFE,hJ,herr⟩ := original_axial_mixed_horizontal_error_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude 1 5 (3*a) (by norm_num) (by norm_num) (by positivity)
  let U := (4*a)⁻¹
  let V := (3*a)⁻¹
  have hU : 0 < U := by dsimp [U]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  let C := 10+U+V+L+B+R+A+Q+J+U*L
  have hCs : 1 ≤ C ∧ 5 ≤ C ∧ U ≤ C ∧ V ≤ C ∧ L ≤ C ∧ B ≤ C ∧
      R ≤ C ∧ A ≤ C ∧ Q ≤ C ∧ J ≤ C ∧ U*L ≤ C ∧ L+U*L ≤ C := by
    have hUL : 0 ≤ U*L := mul_nonneg hU.le hL.le
    dsimp only [C]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  rcases hCs with ⟨hC,h5,hUC,hVC,hLC,hBC,hRC,hAC,hQC,hJC,hULC,hYcap⟩
  refine ⟨C,min δL (min δB (min δR (1/8))),hC,by positivity,?_⟩
  intro δ hd
  have hdL : δ ∈ Ioc 0 δL := ⟨hd.1,hd.2.trans (min_le_left _ _)⟩
  have hdB : δ ∈ Ioc 0 δB := ⟨hd.1,hd.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hdR : δ ∈ Ioc 0 δR := ⟨hd.1,hd.2.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hd8 : δ ≤ 1/8 := hd.2.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨FL,hFL,hg⟩ := hgrad δ hdL
  obtain ⟨FB,hFB,hb⟩ := henergy δ hdB
  obtain ⟨FR,hFR,hr⟩ := hrad δ hdR
  refine ⟨F₀+FA+FQ+FE+FL+FB+FR,by linarith,?_⟩
  intro x hf hs μ hratio ν n w b ζ hpr hw hbtr hζ hb1 frame X D Y G Z e
  have hf₀ : F₀ ≤ f x := by linarith
  have hfA : FA ≤ f x := by linarith
  have hfQ : FQ ≤ f x := by linarith
  have hfE : FE ≤ f x := by linarith
  have hfL : FL ≤ f x := by linarith
  have hfB : FB ≤ f x := by linarith
  have hfR : FR ≤ f x := by linarith
  have hwx := hw.self_of_nhds
  have hbx := hbtr.self_of_nhds
  obtain ⟨hp,_,hwlow,hwup,hgap⟩ := hfloor x hf₀ hs
  have hwpos : 0 < w x := by rw [hwx]; linarith only [hwlow,ha]
  have hW : |w x| ≤ 5 := by rw [abs_of_pos hwpos,hwx]; exact hwup
  have hden : 3*a ≤ w x-b x/2 := by
    rw [hwx,hbx]
    exact (hgap (hratio.trans (by linarith only [hd8]))).2
  have hinv : |(w x)⁻¹| ≤ U := by
    rw [abs_of_pos (inv_pos.mpr hwpos)]
    exact (inv_le_inv₀ hwpos (by positivity : 0 < 4*a)).2 (by rw [hwx]; exact hwlow)
  obtain ⟨basis,hON,heν,hen,_,_,_⟩ := (hpr.self_of_nhds).2
  have hνu : g.inner x (ν x) (ν x) = 1 := by rw [← heν,hON]; simp
  have hnu : g.inner x (n x) (n x) = 1 := by rw [← hen,hON]; simp
  have hνn : g.inner x (ν x) (n x) = 0 := by rw [← heν,← hen,hON]; norm_num
  have hνg : (fun y => ν y) =ᶠ[𝓝 x] potentialUnitNormal g f := hpr.mono fun _ hy => hy.1
  have hng : (fun y => g.inner y (n y) (ν y)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hpr] with y hy
    obtain ⟨ey,hey,hyν,hyn,_,_,_⟩ := hy.2
    rw [← hyν,← hyn,hey]; norm_num
  have hGB := hg x hfL hs hratio w b hw hbtr
  have hG0 : G ≤ L := by
    change Real.sqrt (normGradSqFun g w x) ≤ L
    linarith only [hGB,Real.sqrt_nonneg (normGradSqFun g b x)]
  have hdb0 : Real.sqrt (normGradSqFun g b x) ≤ L := by
    linarith only [hGB,Real.sqrt_nonneg (normGradSqFun g w x)]
  have hcoef : |b x/w x| ≤ U := by
    rw [div_eq_mul_inv,abs_mul]
    exact (mul_le_mul hb1 hinv (abs_nonneg _) (by norm_num)).trans (by simp)
  have hY0 : Y ≤ L+U*L := by
    have ht := sqrt_inner_add_le g x (gradFun g b x) (-(b x/w x) • gradFun g w x)
    have hid : gradFun g b x + (-(b x/w x)) • gradFun g w x = D := by
      dsimp [D, axialMixedDefectGradient]
      module
    rw [hid,sqrt_inner_smul,abs_neg] at ht
    have hm := mul_le_mul hcoef hG0 (Real.sqrt_nonneg _) hU.le
    change Y ≤ Real.sqrt (normGradSqFun g b x)+|b x/w x| *G at ht
    linarith
  have hIG : |(w x)⁻¹| *G ≤ C :=
    (mul_le_mul hinv hG0 (Real.sqrt_nonneg _) hU.le).trans hULC
  obtain ⟨hdb,hnb⟩ := axial_mixed_lower_derivatives_from_defect g n w b x hnu C
    (hinv.trans hUC) hIG
  have hN := hax x hfA hs ν n w hpr hw hW
  have hX0 := hb x hfB hs hratio ν n hpr
  have hrr := hr x hfR hs hratio
  rw [← hνg.self_of_nhds,
    ← DifferentialGeometry.PDE.RicciFlow.mvfderiv_eventuallyEq_congr _ hw,
    ← DifferentialGeometry.PDE.RicciFlow.mvfderiv_eventuallyEq_congr _ hbtr] at hrr
  have he0 : 0 ≤ e := by dsimp [e]; unfold signedBandError; positivity
  have he1 : e ≤ 1 := by
    have hf11 : 11 ≤ f x := hF₀.trans hf₀
    apply (inv_le_one₀ (Real.sqrt_pos.mpr (by linarith : 0 < 1+f x))).mpr
    exact Real.one_le_sqrt.mpr (by linarith)
  have hdenC : 1/C ≤ w x-b x/2 := by
    have hi : 1/C ≤ 3*a := by
      have hh := (inv_le_iff_one_le_mul₀ (by positivity : 0 < 3*a)).1 hVC
      exact (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hC)).2 (by nlinarith only [hh])
    exact hi.trans hden
  refine ⟨hνu,hnu,hνn,⟨he0,he1⟩,hwpos,hW.trans h5,hinv.trans hUC,hdenC,
    hX0.trans hBC,hY0.trans hYcap,hG0.trans hLC,?_,hdb,hnb,?_,?_,?_,?_⟩
  · exact hN.trans (mul_le_mul_of_nonneg_right hAC (by positivity))
  · exact (le_trans (by linarith only [hrr,abs_nonneg (mvfderiv 𝓘(ℝ, E) b x (ν x))])
      (mul_le_mul_of_nonneg_right hRC he0))
  · exact (le_trans (by linarith only [hrr,abs_nonneg (mvfderiv 𝓘(ℝ, E) w x (ν x))])
      (mul_le_mul_of_nonneg_right hRC he0))
  · exact (hq x hfQ hs ν n hνg hnu hng).trans (mul_le_mul_of_nonneg_right hQC he0)
  · exact (herr x hfE hs ν n w b ζ hνg hνu hnu hνn hb1 hW hden hζ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJC he0) (Real.sqrt_nonneg _))

end RicciFlow.VolumeDichotomy
