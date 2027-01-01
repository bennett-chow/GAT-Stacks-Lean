import RicciFlow.VolumeDichotomy.SignedPlaneFirstOrderBridge
import RicciFlow.VolumeDichotomy.SignedPlaneTensorFields
import RicciFlow.VolumeDichotomy.SignedPlaneDivergenceBounds

/-! # Native divergence bound for the actual horizontal Hodge tensor

The tensor is the canonical smooth extension by zero in the normal direction.
The normal component and its acceleration contribution are retained.
-/
noncomputable section
open Bundle Manifold Filter Set MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private theorem ricci_matrix_eval (g : SmoothRiemannianMetric I M) (x : M)
    (P Q : TangentSpace I x) : metricRicci g x ![P,Q] = ricciTensor g x P Q := by
  have hv : DifferentialGeometry.Geometry.Curvature.vec2 P Q = ![P,Q] := by
    ext k; fin_cases k <;> rfl
  rw [metricRicci_apply]
  simpa only [hv] using metricRicciAt_apply_eq_ricciTensor g x P Q

/-- The canonical actual Hodge extension has norm at most four times |Rm|. -/
theorem signedPlaneTensor_norm_le_curvature
    (g : SmoothRiemannianMetric I M)
    (ν : SmoothTangentField (I := I) (M := M)) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hb : b 0 = ν x) :
    Real.sqrt (normSq0S g x 2 (signedPlaneTensor g ν x)) ≤
      4*Real.sqrt (normSq0S g x 4 (metricRm04 g x)) := by
  have hn : g.inner x (ν x) (ν x) = 1 := by rw [← hb,hON]; simp
  have hcomp (i j : Fin 4) : |signedPlaneTensor g ν x ![b i,b j]| ≤
      Real.sqrt (normSq0S g x 4 (metricRm04 g x)) := by
    rcases Fin.eq_zero_or_eq_succ i with hi | ⟨i,rfl⟩
    · subst i
      rw [hb]
      have hz := normalComplementTwoTensor_normal_first g ν
        (horizontalEinsteinCurvatureTensor g ν) x hn (b j)
      change |normalComplementTwoTensor g ν (horizontalEinsteinCurvatureTensor g ν) x _| ≤ _
      rw [hz,abs_zero]
      exact Real.sqrt_nonneg _
    · rcases Fin.eq_zero_or_eq_succ j with hj | ⟨j,rfl⟩
      · subst j
        rw [hb]
        have hz := normalComplementTwoTensor_normal_last g ν
          (horizontalEinsteinCurvatureTensor g ν) x hn (b i.succ)
        change |normalComplementTwoTensor g ν (horizontalEinsteinCurvatureTensor g ν) x _| ≤ _
        rw [hz,abs_zero]
        exact Real.sqrt_nonneg _
      · rw [signedPlaneTensor_eq_horizontalHodgeMatrix g ν x b hON hb]
        apply metricRm04_unit_component_abs_le
        intro k
        fin_cases k <;> simp [hON]
  have hinv := metricInverseInBasis_identity_of_orthonormal g b hON
  have hh := sqrt_normSq0S_le_card_of_component_bound g x 2 b hinv
    (signedPlaneTensor g ν x) (Real.sqrt (normSq0S g x 4 (metricRm04 g x)))
    (Real.sqrt_nonneg _) (by
      intro slots
      rw [component0S_apply]
      have hv : (fun k => b (slots k)) = ![b (slots 0),b (slots 1)] := by
        ext k; fin_cases k <;> rfl
      rw [hv]
      exact hcomp _ _)
  norm_num at hh ⊢
  exact hh

/-- A coarse bound for the genuine unprojected Einstein curvature tensor. -/
theorem horizontalEinsteinCurvatureTensor_unit_abs_le
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 4)
    (ν : SmoothTangentField (I := I) (M := M)) (x : M)
    (hν : g.inner x (ν x) (ν x) = 1) (U V : TangentSpace I x)
    (hU : g.inner x U U = 1) (hV : g.inner x V V = 1)
    {K : ℝ} (hK : 0 ≤ K) (hS : |metricScalarAt g x| ≤ 5)
    (hRm : Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤ K) :
    |horizontalEinsteinCurvatureTensor g ν x ![U,V]| ≤ 5/2+9*K := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hRic (P Q : TangentSpace I x) (hP : g.inner x P P = 1)
      (hQ : g.inner x Q Q = 1) : |ricciTensor g x P Q| ≤ 4*K := by
    have hh := ricciTensor_abs_le_dim_mul_rmNorm_of_unit g x P Q hP hQ
    rw [hdim] at hh
    change |ricciTensor g x P Q| ≤ 4*Real.sqrt (normSq0S g x 4 (metricRm04 g x)) at hh
    linarith
  have hr : |metricRm04 g x ![ν x,U,V,ν x]| ≤ K := by
    apply le_trans (metricRm04_unit_component_abs_le g x _ ?_) hRm
    intro k; fin_cases k <;> assumption
  have hi := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic g x U V
  rw [hU,hV,Real.sqrt_one,one_mul] at hi
  have hc : |metricScalarAt g x/2-ricciTensor g x (ν x) (ν x)| ≤ 5/2+4*K := by
    have ha := abs_sub (metricScalarAt g x/2) (ricciTensor g x (ν x) (ν x))
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at ha
    linarith [hRic (ν x) (ν x) hν hν]
  have hp := mul_le_mul hc hi (abs_nonneg _) (show 0 ≤ 5/2+4*K by positivity)
  rw [horizontalEinsteinCurvatureTensor_apply]
  have ha := abs_sub
    ((metricScalarAt g x/2-ricciTensor g x (ν x) (ν x))*g.inner x U V)
    (ricciTensor g x U V)
  have hb := abs_add_le
    ((metricScalarAt g x/2-ricciTensor g x (ν x) (ν x))*g.inner x U V-ricciTensor g x U V)
    (metricRm04 g x ![ν x,U,V,ν x])
  rw [← abs_mul] at hp
  nlinarith [hRic U V hU hV]

omit [I.Boundaryless] in
/-- On a horizontal test field the normal contraction of the full negative
Einstein derivative is exactly minus the corresponding Ricci derivative. -/
theorem negativeEinstein_derivative_normal_horizontal
    (g : SmoothRiemannianMetric I M)
    (ν X V : SmoothTangentField (I := I) (M := M)) (x : M)
    (hV : (fun y => g.inner y (V y) (ν y)) =ᶠ[nhds x] fun _ => 0) :
    metricNabla0S g (negativeEinsteinTensor g) x ![X x,ν x,V x] =
      -iterCov g 2 (metricRicci g) 1 x ![X x,ν x,V x] := by
  have he : (fun y => negativeEinsteinTensor g y ![ν y,V y]) =ᶠ[nhds x]
      (fun y => -metricRicci g y ![ν y,V y]) := by
    filter_upwards [hV] with y hy
    change g.inner y (V y) (ν y) = 0 at hy
    rw [negativeEinsteinTensor_apply]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,g.symm y (ν y) (V y),hy,mul_zero,zero_sub]
  have hd := mvfderiv_eventuallyEq_congr (X x) he
  simp only [mvfderiv_fun_neg,neg_apply] at hd
  have hRic := metricNabla_twoTensor_moving_frame g (metricRicci g) X ν V x
  rw [metricNabla_twoTensor_moving_frame g (negativeEinsteinTensor g) X ν V x,hd,
    negativeEinsteinTensor_apply,negativeEinsteinTensor_apply]
  have hv := horizontal_connection_normal_component g ν V x (X x) hV
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  change iterCov g 2 (metricRicci g) 1 x ![X x,ν x,V x] = _ at hRic
  rw [g.symm x (ν x) (metricCov g (fun y => V y) x (X x)),hv,
    g.symm x (V x) (metricCov g (fun y => ν y) x (X x))]
  linarith

/-- Horizontal differentiation of the canonical extension differs from
negative Einstein differentiation only by the true comparison and projection errors. -/
theorem signedPlaneTensor_horizontal_derivative_comparison_abs_le
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 4)
    (ν X U V : SmoothTangentField (I := I) (M := M)) (x : M)
    (hν : g.inner x (ν x) (ν x) = 1)
    (hUhor : (fun y => g.inner y (U y) (ν y)) =ᶠ[nhds x] fun _ => 0)
    (hVhor : (fun y => g.inner y (V y) (ν y)) =ᶠ[nhds x] fun _ => 0)
    (hU : g.inner x (U x) (U x) = 1) (hV : g.inner x (V x) (V x) = 1)
    {K A B : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hS : |metricScalarAt g x| ≤ 5)
    (hRm : Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤ K)
    (hN : Real.sqrt (g.inner x (metricCov g (fun y => ν y) x (X x))
      (metricCov g (fun y => ν y) x (X x))) ≤ A)
    (herr : |metricNabla0S g
      (horizontalEinsteinCurvatureTensor g ν - negativeEinsteinTensor g) x
      ![X x, U x, V x]| ≤ B) :
    |metricNabla0S g (signedPlaneTensor g ν) x ![X x,U x,V x] -
      metricNabla0S g (negativeEinsteinTensor g) x ![X x,U x,V x]| ≤
        B+2*A*(5/2+9*K) := by
  let N := metricCov g (fun y => ν y) x (X x)
  have hi (W : TangentSpace I x) (hW : g.inner x W W = 1) : |g.inner x W N| ≤ A := by
    have hh := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic g x W N
    rw [hW,Real.sqrt_one,one_mul] at hh
    exact hh.trans hN
  have hc₀ := horizontalEinsteinCurvatureTensor_unit_abs_le g hdim ν x hν
    (ν x) (V x) hν hV hK hS hRm
  have hc₁ := horizontalEinsteinCurvatureTensor_unit_abs_le g hdim ν x hν
    (U x) (ν x) hU hν hK hS hRm
  have hp₀ : |g.inner x (U x) N * horizontalEinsteinCurvatureTensor g ν x ![ν x,V x]| ≤
      A*(5/2+9*K) := by
    rw [abs_mul]
    exact mul_le_mul (hi (U x) hU) hc₀ (abs_nonneg _) hA
  have hp₁ : |g.inner x (V x) N * horizontalEinsteinCurvatureTensor g ν x ![U x,ν x]| ≤
      A*(5/2+9*K) := by
    rw [abs_mul]
    exact mul_le_mul (hi (V x) hV) hc₁ (abs_nonneg _) hA
  have he := metricNabla_normalComplementTwoTensor_horizontal g
    (horizontalEinsteinCurvatureTensor g ν) ν X U V x hUhor hVhor
  change metricNabla0S g (signedPlaneTensor g ν) x ![X x,U x,V x] =
    metricNabla0S g (horizontalEinsteinCurvatureTensor g ν) x ![X x,U x,V x] -
    g.inner x (U x) N * horizontalEinsteinCurvatureTensor g ν x ![ν x,V x] -
    g.inner x (V x) N * horizontalEinsteinCurvatureTensor g ν x ![U x,ν x] at he
  rw [metricNabla0S_sub] at herr
  change |metricNabla0S g (horizontalEinsteinCurvatureTensor g ν) x ![X x,U x,V x] -
    metricNabla0S g (negativeEinsteinTensor g) x ![X x,U x,V x]| ≤ B at herr
  rw [he]
  have ha := abs_sub
    (metricNabla0S g (horizontalEinsteinCurvatureTensor g ν) x ![X x,U x,V x] -
      metricNabla0S g (negativeEinsteinTensor g) x ![X x,U x,V x])
    (g.inner x (U x) N * horizontalEinsteinCurvatureTensor g ν x ![ν x,V x])
  have hb := abs_sub
    (metricNabla0S g (horizontalEinsteinCurvatureTensor g ν) x ![X x,U x,V x] -
      metricNabla0S g (negativeEinsteinTensor g) x ![X x,U x,V x] -
      g.inner x (U x) N * horizontalEinsteinCurvatureTensor g ν x ![ν x,V x])
    (g.inner x (V x) N * horizontalEinsteinCurvatureTensor g ν x ![U x,ν x])
  have hr : metricNabla0S g (horizontalEinsteinCurvatureTensor g ν) x ![X x,U x,V x] -
      g.inner x (U x) N * horizontalEinsteinCurvatureTensor g ν x ![ν x,V x] -
      g.inner x (V x) N * horizontalEinsteinCurvatureTensor g ν x ![U x,ν x] -
      metricNabla0S g (negativeEinsteinTensor g) x ![X x,U x,V x] =
      metricNabla0S g (horizontalEinsteinCurvatureTensor g ν) x ![X x,U x,V x] -
      metricNabla0S g (negativeEinsteinTensor g) x ![X x,U x,V x] -
      g.inner x (U x) N * horizontalEinsteinCurvatureTensor g ν x ![ν x,V x] -
      g.inner x (V x) N * horizontalEinsteinCurvatureTensor g ν x ![U x,ν x] := by ring
  rw [hr]
  linarith

/-- Pointwise geometric engine for the divergence of the actual tensor.
The inputs are curvature, normal, mixed Ricci and comparison-error estimates. -/
theorem covDiv_signedPlaneTensor_abs_le_of_first_order_bounds
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 4)
    (ν : SmoothTangentField (I := I) (M := M)) (x : M)
    (hν : ∀ᶠ y in nhds x, g.inner y (ν y) (ν y) = 1)
    {K A B R : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hS : |metricScalarAt g x| ≤ 5)
    (hRm : Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤ K)
    (hN : ∀ D : TangentSpace I x, g.inner x D D = 1 →
      Real.sqrt (g.inner x (metricCov g (fun y => ν y) x D)
        (metricCov g (fun y => ν y) x D)) ≤ A)
    (herr : ∀ D U V : TangentSpace I x,
      g.inner x D D = 1 → g.inner x U U = 1 → g.inner x V V = 1 →
      |metricNabla0S g (horizontalEinsteinCurvatureTensor g ν-negativeEinsteinTensor g) x
        ![D,U,V]| ≤ B)
    (hrad : ∀ V : TangentSpace I x, g.inner x V V = 1 →
      |iterCov g 2 (metricRicci g) 1 x ![ν x,ν x,V]| ≤ R)
    (V : TangentSpace I x) (hV : g.inner x V V = 1) :
    |covDiv0SField g (signedPlaneTensor g ν) x ![V]| ≤
      2*(3*B+6*A*(5/2+9*K)+R+20*K*A) := by
  obtain ⟨b,hb,hON⟩ := exists_metric_basis_with_first (sectionalPointMetricData g x)
    hdim (ν x) hν.self_of_nhds
  change ∀ i j : Fin 4, g.inner x (b i) (b j) = if i = j then 1 else 0 at hON
  have hunit (i : Fin 4) : g.inner x (b i) (b i) = 1 := by simpa using hON i i
  let E₀ := signedPlaneTensor g ν
  let T : ℝ := 3*B+6*A*(5/2+9*K)+R+20*K*A
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hEnorm : Real.sqrt (normSq0S g x 2 (E₀ x)) ≤ 4*K := by
    exact (signedPlaneTensor_norm_le_curvature g ν x b hON hb).trans (by linarith)
  have hEabs (P Q : TangentSpace I x) : |E₀ x ![P,Q]| ≤
      4*K*Real.sqrt (g.inner x P P)*Real.sqrt (g.inner x Q Q) := by
    have hh := abs_apply_le_norm0S g x 2 (E₀ x) ![P,Q]
    simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at hh
    apply hh.trans
    have hm := mul_le_mul_of_nonneg_right hEnorm
      (show 0 ≤ Real.sqrt (g.inner x P P)*Real.sqrt (g.inner x Q Q) by positivity)
    nlinarith
  let Bs : Fin 4 → SmoothTangentField (I := I) (M := M) := fun i =>
    (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
      (n := (⊤ : ℕ∞)) x (b i)).choose
  have hBs (i : Fin 4) : Bs i x = b i :=
    (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
      (n := (⊤ : ℕ∞)) x (b i)).choose_spec
  have hzero : ∀ᶠ y in nhds x, ∀ U : TangentSpace I y, E₀ y ![U,ν y] = 0 := by
    filter_upwards [hν] with y hy
    intro U
    exact normalComplementTwoTensor_normal_last g ν (horizontalEinsteinCurvatureTensor g ν) y hy U
  have hnormal : |covDiv0SField g E₀ x ![ν x]| ≤ 16*K*A := by
    rw [covDiv_zeroExtension_normal g E₀ ν x b Bs hBs hON hzero,abs_neg]
    calc
      _ ≤ ∑ i : Fin 4, |E₀ x ![b i,metricCov g (fun y => ν y) x (b i)]| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 4, 4*K*A := by
        apply Finset.sum_le_sum
        intro i _
        have hh := hEabs (b i) (metricCov g (fun y => ν y) x (b i))
        rw [hunit,Real.sqrt_one,mul_one] at hh
        have hn := hN (b i) (hunit i)
        exact hh.trans (mul_le_mul_of_nonneg_left hn (by positivity))
      _ = _ := by simp; ring
  have hhorizontal (j : Fin 3) : |covDiv0SField g E₀ x ![b j.succ]| ≤
      3*(B+2*A*(5/2+9*K))+R+4*K*A := by
    have hhor (i : Fin 3) : g.inner x (b i.succ) (ν x) = 0 := by
      rw [← hb,hON]
      simp
    obtain ⟨Vs,hVs,hVhor⟩ := exists_smooth_horizontal_representative g ν x hν (b j.succ) (hhor j)
    have hdiff (i : Fin 3) :
        |metricNabla0S g E₀ x ![b i.succ,b i.succ,b j.succ] -
          metricNabla0S g (negativeEinsteinTensor g) x ![b i.succ,b i.succ,b j.succ]| ≤
          B+2*A*(5/2+9*K) := by
      obtain ⟨Us,hUs,hUhor⟩ := exists_smooth_horizontal_representative g ν x hν
        (b i.succ) (hhor i)
      have hh := signedPlaneTensor_horizontal_derivative_comparison_abs_le g hdim ν Us Us Vs x
        hν.self_of_nhds hUhor hVhor (by simpa only [hUs] using hunit i.succ)
        (by simpa only [hVs] using hunit j.succ) hK hA hS hRm
        (by simpa only [hUs] using hN (b i.succ) (hunit i.succ))
        (by simpa only [hUs,hVs] using (herr (b i.succ) (b i.succ) (b j.succ)
          (hunit i.succ) (hunit i.succ) (hunit j.succ)))
      simpa only [hUs,hVs] using hh
    have hsumdiff : |(∑ i : Fin 3, metricNabla0S g E₀ x ![b i.succ,b i.succ,b j.succ]) -
        ∑ i : Fin 3, metricNabla0S g (negativeEinsteinTensor g) x
          ![b i.succ,b i.succ,b j.succ]| ≤ 3*(B+2*A*(5/2+9*K)) := by
      rw [← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (fun i _ => hdiff i)).trans_eq (by simp [mul_add]))
    have hNE : (∑ i : Fin 3, metricNabla0S g (negativeEinsteinTensor g) x
        ![b i.succ,b i.succ,b j.succ]) = iterCov g 2 (metricRicci g) 1 x
          ![ν x,ν x,b j.succ] := by
      have hd := covDiv_twoTensor_eq_sum_orthonormal g (negativeEinsteinTensor g) x b hON (b j.succ)
      rw [negativeEinsteinTensor_divergence] at hd
      change 0 = ∑ i : Fin 4, metricNabla0S g (negativeEinsteinTensor g) x ![b i,b i,b j.succ] at hd
      rw [Fin.sum_univ_succ,hb] at hd
      have hn := negativeEinstein_derivative_normal_horizontal g ν ν Vs x hVhor
      rw [hVs] at hn
      rw [hn] at hd
      linarith
    rw [hNE] at hsumdiff
    have hsum : |∑ i : Fin 3, metricNabla0S g E₀ x ![b i.succ,b i.succ,b j.succ]| ≤
        3*(B+2*A*(5/2+9*K))+R := by
      have hh := abs_add_le
        ((∑ i : Fin 3, metricNabla0S g E₀ x ![b i.succ,b i.succ,b j.succ]) -
          iterCov g 2 (metricRicci g) 1 x ![ν x,ν x,b j.succ])
        (iterCov g 2 (metricRicci g) 1 x ![ν x,ν x,b j.succ])
      simp only [sub_add_cancel] at hh
      linarith [hrad (b j.succ) (hunit j.succ)]
    have hacc : |E₀ x ![metricCov g (fun y => ν y) x (ν x),b j.succ]| ≤ 4*K*A := by
      have hh := hEabs (metricCov g (fun y => ν y) x (ν x)) (b j.succ)
      rw [hunit,Real.sqrt_one,mul_one] at hh
      have hn := hN (ν x) hν.self_of_nhds
      exact hh.trans (mul_le_mul_of_nonneg_left hn (by positivity))
    have he := covDiv_signedPlaneTensor_horizontal_split g ν Vs x b hON hb hν
    rw [hVs] at he
    change covDiv0SField g E₀ x _ = _ at he
    rw [he]
    exact (abs_sub _ _).trans (by linarith)
  have hcomp (i : Fin 4) : |covDiv0SField g E₀ x ![b i]| ≤ T := by
    rcases Fin.eq_zero_or_eq_succ i with hi | ⟨i,rfl⟩
    · subst i
      rw [hb]
      apply hnormal.trans
      dsimp [T]
      nlinarith [mul_nonneg hK hA,
        show 0 ≤ 6*A*(5/2+9*K) by positivity]
    · apply (hhorizontal i).trans
      dsimp [T]
      nlinarith [mul_nonneg hK hA]
  have hinv := metricInverseInBasis_identity_of_orthonormal g b hON
  have hnorm := sqrt_normSq0S_le_card_of_component_bound g x 1 b hinv
    (covDiv0SField g E₀ x) T hT (by
      intro slots
      rw [component0S_apply]
      have hv : (fun k => b (slots k)) = ![b (slots 0)] := by
        ext k; fin_cases k; rfl
      rw [hv]
      exact hcomp _)
  norm_num at hnorm
  have hv := abs_apply_le_norm0S g x 1 (covDiv0SField g E₀ x) ![V]
  have hv' : |covDiv0SField g E₀ x ![V]| ≤
      Real.sqrt (normSq0S g x 1 (covDiv0SField g E₀ x)) := by
    simpa [Fin.prod_univ_one,hV] using hv
  exact hv'.trans hnorm

end RicciFlow.VolumeDichotomy

namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Native ambient divergence of the actual horizontal Hodge curvature tensor
is O((1+f)^(-1/2)) on the bounded scalar exterior, for every original unit test vector.
Every smooth representative agreeing locally with the actual potential normal
produces the same genuine local tensor and hence the same divergence. -/
theorem original_signed_plane_divergence_bound_on_scalar_band_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ F C : ℝ, 11 ≤ F ∧ 0 < C ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∀ ν : SmoothTangentField (I := 𝓘(ℝ,E)) (M := M),
      (fun y => ν y) =ᶠ[nhds x] potentialUnitNormal g f →
      ∀ V : TangentSpace 𝓘(ℝ,E) x, g.inner x V V = 1 →
      |covDiv0SField g (signedPlaneTensor g ν) x ![V]| ≤ C*signedBandError (f x) := by
  obtain ⟨F₀,K,hF₀,hK,hjet⟩ := original_curvature_jet_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude 0
  obtain ⟨F₁,A,hF₁,hA,hnorm⟩ := original_normal_derivative_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  obtain ⟨F₂,B,hF₂,hB,herror⟩ := original_horizontal_einstein_error_covariant_bound_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  obtain ⟨F₃,R,hF₃,hR,hric⟩ :=
    original_mixed_radial_ricci_derivative_bound_on_scalar_band_of_zero_avr
      hn hdim hzero κ hcompare hreg hexclude
  refine ⟨max F₀ (max F₁ (max F₂ F₃)),2*(3*B+6*A*(5/2+9*K)+R+20*K*A),
    hF₀.trans (le_max_left _ _),by positivity,?_⟩
  intro x hfx hS ν hν V hV
  have hνx : ν x = potentialUnitNormal g f x := hν.self_of_nhds
  have hx₀ := (le_max_left F₀ (max F₁ (max F₂ F₃))).trans hfx
  have hx₁ := (le_max_left F₁ (max F₂ F₃)).trans
    ((le_max_right F₀ (max F₁ (max F₂ F₃))).trans hfx)
  have hx₂ := (le_max_left F₂ F₃).trans ((le_max_right F₁ (max F₂ F₃)).trans
    ((le_max_right F₀ (max F₁ (max F₂ F₃))).trans hfx))
  have hx₃ := (le_max_right F₂ F₃).trans ((le_max_right F₁ (max F₂ F₃)).trans
    ((le_max_right F₀ (max F₁ (max F₂ F₃))).trans hfx))
  have hh := hn.2.2 x
  have hp : 0 < normGradSqFun g f x := by linarith
  have hpos : ∀ᶠ y in nhds x, 0 < normGradSqFun g f y :=
    (normGradSqFun_continuous g f.contMDiff).continuousAt.eventually (isOpen_Ioi.mem_nhds hp)
  have hunitgerm : ∀ᶠ y in nhds x, g.inner y (ν y) (ν y) = 1 := by
    filter_upwards [hν,hpos] with y hy hpy
    change ν y = potentialUnitNormal g f y at hy
    rw [hy]
    exact potentialUnitNormal_unit g f y hpy
  have hcov := (metricCov g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ν.mdifferentiableAt
    ((potentialUnitNormal_contMDiffAt g f.contMDiff x hp).mdifferentiableAt (by simp))
    (by simp) hν
  have hRm : Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤ K := by
    have hj := hjet x hx₀ hS
    unfold curvDerivNorm curvDerivNormSq at hj
    rw [curvCovDeriv_normSq_eq] at hj
    exact hj
  have he : 0 ≤ signedBandError (f x) := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hrep : ∀ᶠ y in nhds x, ∀ P Q : TangentSpace 𝓘(ℝ,E) y,
      (horizontalEinsteinCurvatureTensor g ν-negativeEinsteinTensor g) y ![P,Q] =
        -ricciTensor g y (ν y) (ν y)*g.inner y P Q + metricRm04 g y ![ν y,P,Q,ν y] := by
    filter_upwards [] with y
    intro P Q
    change horizontalEinsteinCurvatureTensor g ν y ![P,Q] -
      negativeEinsteinTensor g y ![P,Q] = _
    rw [horizontalEinsteinCurvatureTensor_apply,negativeEinsteinTensor_apply,ricci_matrix_eval]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
    ring
  have hb := covDiv_signedPlaneTensor_abs_le_of_first_order_bounds g hdim ν x hunitgerm
    hK.le (mul_nonneg hA.le he) (mul_nonneg hB.le he) (mul_nonneg hR.le he)
    (by rw [abs_of_nonneg (normalizedGradientRicciSoliton_scalar_nonneg hn x)]; exact hS) hRm
    (fun D hD => by
      rw [hcov]
      simpa [metricCov,LeviCivita] using hnorm x hx₁ hS D hD)
    (herror x hx₂ hS (horizontalEinsteinCurvatureTensor g ν-negativeEinsteinTensor g) ν hν hrep)
    (fun W hW => by
      rw [hνx]
      exact hric x hx₃ hS (potentialUnitNormal g f x) W
        (potentialUnitNormal_unit g f x hp) hW) V hV
  apply hb.trans_eq
  ring

end RicciFlow.VolumeDichotomy
