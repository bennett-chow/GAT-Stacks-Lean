import IndexTheory.Analysis.TwoFormHeatColumnExpansion3
import IndexTheory.Geometry.OddSignatureHeatTraceIntegral3
import IndexTheory.Geometry.RadialHeatCoefficient
import IndexTheory.Connection.ExteriorDerivativeCovariant
import IndexTheory.Tensor.MetricTraceOrthonormal
import IndexTheory.Integration.MetricVolumeCovariant
import IndexTheory.Tensor.TensorProductNabla
import DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.Linearity
import DifferentialGeometry.Geometry.Connection.TensorNabla.TotalPullback
import DifferentialGeometry.Geometry.Connection.TensorNabla.Alternating

/-!
# The leading small-time coefficient `c₀` of `tr[(d⋆) K_t]` vanishes (3D)

On an oriented Riemannian three-manifold, the star `⋆ : Ω² → Ω¹` is parallel for the
Levi-Civita connection. The leading radial heat coefficient `U₀ a` (normal-Jacobian weight times
the radial parallel transport of `a`) has vanishing first covariant derivative at its centre `p`.
Since `d` of a one-form is the antisymmetrised Levi-Civita derivative, `d⋆β` vanishes at `p` for
every global two-form `β` with the germ of `U₀ a` at `p`.
-/

noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators RealInnerProductSpace Topology

namespace IndexTheory

section ParallelStar3
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

private def starTwoSlots3 : Equiv.Perm (Fin 5) where
  toFun := ![0, 2, 4, 1, 3]
  invFun := ![0, 3, 1, 4, 2]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def starTwoInput3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M 2) :
    Tensor0SField (I := I) (M := M) (n := ∞) (3 + 2) := by
  letI : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  exact Tensor0SField.domDomCongr ∞ starTwoSlots3
    (tensor0SFieldProduct ∞
      (⟨fun x => (metricVolumeForm g o x).toContinuousMultilinearMap,
        (metricVolumeForm g o).contMDiff.alternating_bundle_toMultilinear⟩)
      (⟨fun x => (α x).toContinuousMultilinearMap,
        α.contMDiff.alternating_bundle_toMultilinear⟩))

private def starTwoTensor3 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α : DifferentialForm I M 2) :
    Tensor0SField (I := I) (M := M) (n := ∞) 1 :=
  (1 / 2 : ℝ) • metricTraceFirstTwoField (s := 1) g
    (metricTraceFirstTwoField (s := 3) g (starTwoInput3 g o α))

private theorem starTwoTensor3_apply
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M 2) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : Fin 1 → TangentSpace I x) :
    starTwoTensor3 g o α x v =
      (1 / 2 : ℝ) * ∑ j, ∑ i, metricVolumeFormAt g o x ![b i, b j, v 0] * α x ![b i, b j] := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  change (1 / 2 : ℝ) * (metricTraceFirstTwoField (s := 1) g
    (metricTraceFirstTwoField (s := 3) g (starTwoInput3 g o α))) x v = _
  congr 1
  rw [metricTraceFirstTwoField_apply_orthonormal g x _ b hb]
  apply Finset.sum_congr rfl
  intro j _
  rw [metricTraceFirstTwoField_apply_orthonormal g x _ b hb]
  apply Finset.sum_congr rfl
  intro i _
  rw [starTwoInput3, Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply]
  change Bundle.continuousMultilinearMap.productFun _ _ _ = _
  rw [Bundle.continuousMultilinearMap.product_fun_apply]
  congr 1
  · change metricVolumeForm g o x _ = _
    rw [metricVolumeForm_apply]
    congr 1
    funext a
    fin_cases a <;> rfl
  · change α x _ = _
    congr 1
    funext a
    fin_cases a <;> rfl

private theorem metricHodgeStar3Two_toMultilinear
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M 2) :
    AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) (metricHodgeStar3Two g o α) =
        starTwoTensor3 g o α := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousMultilinearMap.ext
  intro v
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  refine Eq.trans ?_ (starTwoTensor3_apply g o α x b hb v).symm
  change metricHodgeStar3Two g o α x v = _
  rw [metricHodgeStar3Two_apply]
  exact metricHodgeStarAt_two_apply_orthonormal g o x (α x) b hb v

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Geodesic
variable [T2Space M] [I.Boundaryless]

private theorem metricHodgeStar3Two_totalNabla_apply_orthonormal
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M 2) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (X : TangentSpace I x) (v : Fin 1 → TangentSpace I x) :
    totalNabla0SFun 1 (LeviCivita g)
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) (metricHodgeStar3Two g o α)) x (Fin.cons X v) =
      (1 / 2 : ℝ) * ∑ j, ∑ i, metricVolumeFormAt g o x ![b i, b j, v 0] *
        totalNabla0SFun 2 (LeviCivita g)
          (AlternatingSection.toMultilinearSection (IB := I) (F := E)
            (E := (TangentSpace I : M → Type _)) α) x (Fin.cons X ![b i, b j]) := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  rw [metricHodgeStar3Two_toMultilinear, starTwoTensor3,
    totalNabla0SFun_smul, Tensor0SSpace.smul_apply]
  change (1 / 2 : ℝ) * _ = _
  congr 1
  rw [nabla_metricTraceFirstTwo0S_orthonormal (LeviCivita g) g
    (leviCivitaConnectionOfMetric_isMetricCompatible g) x _ b hb]
  apply Finset.sum_congr rfl
  intro j _
  rw [nabla_metricTraceFirstTwo0S_orthonormal (LeviCivita g) g
    (leviCivitaConnectionOfMetric_isMetricCompatible g) x _ b hb]
  apply Finset.sum_congr rfl
  intro i _
  rw [starTwoInput3, totalNabla0SFun_domDomCongr, Tensor0SSpace.domDomCongr_apply]
  conv_lhs =>
    arg 2
    equals Fin.cons X ![b i, b j, v 0, b i, b j] =>
      funext a
      fin_cases a <;> rfl
  change totalNabla0SFun 5 (LeviCivita g)
    (tensor0SFieldProduct ∞ (AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) (metricVolumeForm g o))
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α))
      x (Fin.cons X ![b i, b j, v 0, b i, b j]) = _
  erw [totalNabla0SFun_product_apply (s := 3) (q := 2)
    (LeviCivita g) (metricCov_smooth g), metricVolumeForm_totalNabla_eq_zero]
  simp only [zero_apply, zero_mul, zero_add]
  have hhead : ![b i, b j, v 0, b i, b j] ∘ Fin.castAdd 2 = ![b i, b j, v 0] := by
    funext a
    fin_cases a <;> rfl
  have htail : ![b i, b j, v 0, b i, b j] ∘ Fin.natAdd 3 = ![b i, b j] := by
    funext a
    fin_cases a <;> rfl
  rw [hhead, htail]
  change metricVolumeForm g o x ![b i, b j, v 0] * _ = _
  rw [metricVolumeForm_apply]

omit [I.Boundaryless] in
private theorem totalNabla_form_apply3 {k : ℕ}
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M k)
    (x : M) (X : TangentSpace I x) (v : Fin k → TangentSpace I x) :
    totalNabla0SFun k (LeviCivita g)
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α) x (Fin.cons X v) =
      (LeviCivita g).alternating k (fun y => α y) x X v := by
  erw [totalNabla0SFun_apply_eq_multilinear]
  change (LeviCivita g).multilinear k (fun y => (α y).toContinuousMultilinearMap) x X v =
    ((LeviCivita g).alternating k (fun y => α y) x X).toContinuousMultilinearMap v
  rw [CovariantDerivative.alternating_toMultilinear (LeviCivita g) k α.mdifferentiableAt X]

/-- **The three-dimensional star `⋆ : Ω² → Ω¹` is parallel** (orthonormal-frame form): the
Levi-Civita derivative of `⋆α` is the contraction of the metric volume with the derivative
of `α`, `∇_X(⋆α)(v) = ½ Σ_{i,j} vol(b_i, b_j, v) (∇_X α)(b_i, b_j)`. -/
theorem metricHodgeStar3Two_covariantDerivative_apply_orthonormal
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M 2) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (X : TangentSpace I x) (v : Fin 1 → TangentSpace I x) :
    (LeviCivita g).alternating 1 (fun y => metricHodgeStar3Two g o α y) x X v =
      (1 / 2 : ℝ) * ∑ j, ∑ i, metricVolumeFormAt g o x ![b i, b j, v 0] *
        (LeviCivita g).alternating 2 (fun y => α y) x X ![b i, b j] := by
  have hd := metricHodgeStar3Two_totalNabla_apply_orthonormal g o α x b hb X v
  rw [totalNabla_form_apply3] at hd
  simp_rw [totalNabla_form_apply3] at hd
  exact hd

/-- If the Levi-Civita derivative of a two-form vanishes at `x` in direction `X`, so does the
derivative of its star. -/
theorem metricHodgeStar3Two_covariantDerivative_eq_zero
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M 2) (x : M) (X : TangentSpace I x)
    (h : (LeviCivita g).alternating 2 (fun y => α y) x X = 0) :
    (LeviCivita g).alternating 1 (fun y => metricHodgeStar3Two g o α y) x X = 0 := by
  ext v
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  rw [metricHodgeStar3Two_covariantDerivative_apply_orthonormal g o α x b hb X v, h]
  simp

end ParallelStar3

section LeadingCoefficient
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- The normal-Jacobian weight `J^{-1/2}` of the leading radial coefficient has zero
derivative at the centre. -/
theorem mvfderiv_normalJacobian_inv_sqrt_centre (g : SmoothRiemannianMetric I M) (p : M) :
    mvfderiv I (fun q => (Real.sqrt (normalJacobian g p (normalChartAt g p q)))⁻¹) p = 0 := by
  have hφ : HasMFDerivAt I 𝓘(ℝ, E) (normalChartAt g p) p
      (mfderiv I 𝓘(ℝ, E) (normalChartAt g p) p) :=
    (((normalChartAt_contMDiffOn g p).contMDiffAt
      ((normalChartAt g p).open_source.mem_nhds (normalChartAt_source g p))).mdifferentiableAt
        one_ne_zero).hasMFDerivAt
  have hh : HasFDerivAt (fun v : E => (Real.sqrt (normalJacobian g p v))⁻¹)
      (0 : E →L[ℝ] ℝ) (normalChartAt g p p) := by
    rw [normalChartAt_centre, ← fderiv_normalJacobian_inv_sqrt_zero g p]
    exact ((contDiffAt_normalJacobian_inv_sqrt_zero g p).differentiableAt (by simp)).hasFDerivAt
  have hc := hh.hasMFDerivAt.comp p hφ
  have hm : mfderiv I 𝓘(ℝ, ℝ)
      (fun q => (Real.sqrt (normalJacobian g p (normalChartAt g p q)))⁻¹) p = 0 := by
    rw [show (fun q => (Real.sqrt (normalJacobian g p (normalChartAt g p q)))⁻¹) =
      (fun v : E => (Real.sqrt (normalJacobian g p v))⁻¹) ∘ (normalChartAt g p) from rfl,
      hc.mfderiv]
    exact ContinuousLinearMap.zero_comp _
  ext X
  simp only [mvfderiv, hm, ContinuousLinearMap.comp_zero, zero_apply]

/-- **The leading radial heat coefficient is parallel at its centre:** the Levi-Civita
derivative of `U₀ a = J^{-1/2} τ a` vanishes at `p`, in every degree. -/
theorem radialHeatLeadingSection_nabla_center_zero (g : SmoothRiemannianMetric I M) (p : M)
    {k : ℕ} (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) (X : TangentSpace I p) :
    (LeviCivita g).alternating k (radialHeatLeadingSection g p a) p X = 0 := by
  let f : M → ℝ := fun q => (Real.sqrt (normalJacobian g p (normalChartAt g p q)))⁻¹
  have hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f p :=
    (contMDiffAt_normalJacobian_inv_sqrt_centre g p).mdifferentiableAt (by simp)
  have hσ := (radialTransportAlternatingSection_contMDiffAt g p a).mdifferentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hl := ((LeviCivita g).alternating k).isCovariantDerivativeOn.leibniz
    (s := Set.univ) hσ hf
  change (LeviCivita g).alternating k (f • radialTransportAlternatingSection g p a) p X = 0
  rw [hl]
  have hfd : mvfderiv I f p = 0 := mvfderiv_normalJacobian_inv_sqrt_centre g p
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, hfd, zero_apply, zero_smul,
    add_zero]
  rw [radialTransportAlternatingSection_nabla_center_zero, smul_zero]

/-- **`c₀ = 0` for the odd signature heat trace (pointwise form).** On an oriented Riemannian
three-manifold, let `β` be any global smooth two-form whose germ at `p` is the leading radial
heat coefficient `U₀ a` (`radialHeatCoefficientSection g p 0 a`). Then `d⋆β` vanishes at `p`. -/
theorem dStar3_eq_zero_of_germ_radialHeatCoefficient_zero3 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (p : M) (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
    (β : DifferentialForm I M 2)
    (hβ : ∀ᶠ y in 𝓝 p, β y = radialHeatCoefficientSection g p 0 a y) :
    Analysis.dStar3 g o β p = 0 := by
  have hU := (radialHeatLeadingSection_contMDiffAt g p a).mdifferentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hnab : ∀ X, (LeviCivita g).alternating 2 (fun y => β y) p X = 0 := by
    intro X
    have hcongr := ((LeviCivita g).alternating 2).isCovariantDerivativeOn.congr_of_eventuallyEq
      (s := Set.univ) β.mdifferentiableAt hU Filter.univ_mem hβ
    rw [hcongr]
    exact radialHeatLeadingSection_nabla_center_zero g p a X
  have hstar : ∀ X, (LeviCivita g).alternating 1 (fun y => metricHodgeStar3Two g o β y) p X = 0 :=
    fun X => metricHodgeStar3Two_covariantDerivative_eq_zero g o β p X (hnab X)
  rw [Analysis.dStar3_apply]
  ext v
  have hv : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv, DifferentialForm.exteriorDerivative_one_eq_leviCivita, hstar, hstar]
  simp

end LeadingCoefficient


section GaussianLeadingColumn
open DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

/-- `d⋆β` vanishes at `x` as soon as the Levi-Civita derivative of `β` vanishes at `x`. -/
theorem dStar3_apply_eq_zero_of_covariantDerivative_eq_zero (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (β : DifferentialForm I M 2) (x : M)
    (h : ∀ X, (LeviCivita g).alternating 2 (fun y => β y) x X = 0) :
    Analysis.dStar3 g o β x = 0 := by
  have hstar : ∀ X, (LeviCivita g).alternating 1 (fun y => metricHodgeStar3Two g o β y) x X = 0 :=
    fun X => metricHodgeStar3Two_covariantDerivative_eq_zero g o β x X (h X)
  rw [Analysis.dStar3_apply]
  ext v
  have hv : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv, DifferentialForm.exteriorDerivative_one_eq_leviCivita, hstar, hstar]
  simp

/-- A global two-form with the germ of `U₀ a` at `p` has vanishing Levi-Civita derivative
at `p`. -/
theorem covariantDerivative_eq_zero_of_germ_radialHeatCoefficient_zero
    (g : SmoothRiemannianMetric I M) (p : M) (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
    (β : DifferentialForm I M 2)
    (hβ : ∀ᶠ y in 𝓝 p, β y = radialHeatCoefficientSection g p 0 a y) (X : TangentSpace I p) :
    (LeviCivita g).alternating 2 (fun y => β y) p X = 0 := by
  have hU := (radialHeatLeadingSection_contMDiffAt g p a).mdifferentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hcongr := ((LeviCivita g).alternating 2).isCovariantDerivativeOn.congr_of_eventuallyEq
    (s := Set.univ) β.mdifferentiableAt hU Filter.univ_mem hβ
  rw [hcongr]
  exact radialHeatLeadingSection_nabla_center_zero g p a X

/-- **`c₀ = 0` for the leading Gaussian column.** Let `e` be a smooth energy with zero
derivative at the centre `p` (e.g. `d(·,p)²/2`) and let `β 0` have the germ of `U₀ a` at `p`.
Then for every time `s` the leading Gaussian column
`G_s = (4πs)^{-d/2} e^{-e/(2s)} β 0` (`gaussianColumnForm3 d e he β 0 s`) satisfies
`(d⋆G_s)(p) = 0`. -/
theorem dStar3_gaussianColumnForm3_leading_eq_zero (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (p : M) (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
    (d : ℝ) (e : M → ℝ) (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (hep : mvfderiv I e p = 0)
    (β : ℕ → DifferentialForm I M 2)
    (hβ : ∀ᶠ y in 𝓝 p, β 0 y = radialHeatCoefficientSection g p 0 a y) (s : ℝ) :
    Analysis.dStar3 g o (Analysis.gaussianColumnForm3 d e he β 0 s) p = 0 := by
  apply dStar3_apply_eq_zero_of_covariantDerivative_eq_zero
  intro X
  let C : ℝ := (4 * Real.pi * s) ^ (-d / 2)
  let w : M → ℝ := fun y => C * Real.exp (-e y / (2 * s))
  have hfun : (fun y => Analysis.gaussianColumnForm3 d e he β 0 s y) =
      w • (fun y => β 0 y) := by
    funext y
    simp [Analysis.gaussianColumnForm_apply3, Analysis.HeatEquation.bundleGaussianPolynomial, w, C]
  have hem : MDifferentiableAt I 𝓘(ℝ, ℝ) e p := he.contMDiffAt.mdifferentiableAt (by simp)
  have hm0 : mfderiv I 𝓘(ℝ, ℝ) e p = 0 := by
    ext X
    have := congrArg (fun L => L X) hep
    simpa [mvfderiv] using this
  have hF : DifferentiableAt ℝ (fun r : ℝ => C * Real.exp (-r / (2 * s))) (e p) := by
    fun_prop
  have hc := hF.hasFDerivAt.hasMFDerivAt.comp p (hm0 ▸ hem.hasMFDerivAt)
  have hw : MDifferentiableAt I 𝓘(ℝ, ℝ) w p := hc.mdifferentiableAt
  have hwd : mvfderiv I w p = 0 := by
    have hmw : mfderiv I 𝓘(ℝ, ℝ) w p = 0 := by
      rw [show w = (fun r : ℝ => C * Real.exp (-r / (2 * s))) ∘ e from rfl, hc.mfderiv]
      exact ContinuousLinearMap.comp_zero _
    ext X
    simp only [mvfderiv, hmw, ContinuousLinearMap.comp_zero, zero_apply]
  have hl := ((LeviCivita g).alternating 2).isCovariantDerivativeOn.leibniz
    (s := Set.univ) (β 0).mdifferentiableAt hw
  rw [hfun, hl]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hwd, zero_apply,
    zero_smul, add_zero]
  rw [covariantDerivative_eq_zero_of_germ_radialHeatCoefficient_zero g p a (β 0) hβ X, smul_zero]

/-- **Trace form of `c₀ = 0`:** for a basis `b` of two-covectors at `p` and global leading
columns `β i 0` with the germs of `U₀ (b i)`, the fibre trace
`Σ_i b.coord i ((d⋆G_s^{(i)})(p))` of `a ↦ (d⋆ G_s^a)(p)` vanishes for every time `s`, i.e. the
`s^{-3/2}` coefficient of `tr[(d⋆)ₓ K_s(p, p)]` is zero. -/
theorem sum_coord_dStar3_gaussianColumnForm3_leading3 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (p : M) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ))
    (d : ℝ) (e : M → ℝ) (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (hep : mvfderiv I e p = 0)
    (β : ι → ℕ → DifferentialForm I M 2)
    (hβ : ∀ i, ∀ᶠ y in 𝓝 p, β i 0 y = radialHeatCoefficientSection g p 0 (b i) y) (s : ℝ) :
    ∑ i, b.coord i (Analysis.dStar3 g o (Analysis.gaussianColumnForm3 d e he (β i) 0 s) p) =
      0 := by
  simp [dStar3_gaussianColumnForm3_leading_eq_zero g o p _ d e he hep _ (hβ _) s]

end GaussianLeadingColumn

end IndexTheory
