import IndexTheory.Analysis.TwoFormHeatKernel3
import IndexTheory.Geometry.OddSignatureOperatorSpectrum3
import IndexTheory.Analysis.RadialGaussianColumnInitialLimit
import IndexTheory.Analysis.HodgeLaplacianTwoFormL2
import IndexTheory.Analysis.TwoFormHeatColumnRemainder3

/-!
# Time regularity and initial limits of the two-form heat kernel on closed three-manifolds

Continuity and time derivative of the three-dimensional two-form heat kernel, continuity of its
pairings, and the initial limits of shifted heat columns and of the radial Gaussian column.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

namespace IndexTheory


section PortTwoFormHeatKernelPairingContinuity
open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure

namespace Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem initialPairing_fiber_inner_TwoFormHeatKernelPairingContinuity (x : M)
    (v w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).inner v w = 2 * metricExteriorInnerAt g x v w := by
  rw [twoFormMetricData_inner]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  erw [inner0S_identity_eq_sum g x 2 b (metricInverseInBasis_of_orthonormal g b hb)]
  change (∑ j : Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x)),
    v (fun i => b (j i)) * w (fun i => b (j i))) = _
  simpa only [show (Nat.factorial 2 : ℝ) = 2 by norm_num] using
    (factorial_mul_metricExteriorInnerAt g x b hb v w).symm

private theorem initialPairing_kernel_row_pair_TwoFormHeatKernelPairingContinuity (t : ℝ) (ht : 0 < t) (x y : M)
    (v : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
    (w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).inner w (twoFormHeatKernel3 g o t ht x y v) =
      (twoFormMetricData g y).inner v
        ((smoothTwoFormHeatSemigroup3 g o (t / 2) (half_pos ht)
          (twoFormHeatEvaluationAdjoint3 g o (t / 2) (half_pos ht) x w)) y) := by
  rw [(twoFormMetricData g x).inner_comm, twoFormHeatKernel_inner3,
    twoFormHeatEvaluationAdjoint_inner3, twoFormHeatEvaluation_apply3]

/-- Applying a fixed positive-time kernel row to a smooth two-form gives a
continuous function valued in the fixed output fiber. -/
theorem continuous_twoFormHeatKernel_apply3 (t : ℝ) (ht : 0 < t) (x : M)
    (α : DifferentialForm I M 2) :
    Continuous (fun y => twoFormHeatKernel3 g o t ht x y (α y)) := by
  classical
  let b := Module.finBasis ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
  let D := twoFormMetricData g x
  have hc (w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
      Continuous (fun y => D.inner w (twoFormHeatKernel3 g o t ht x y (α y))) := by
    simp_rw [D, initialPairing_kernel_row_pair_TwoFormHeatKernelPairingContinuity, initialPairing_fiber_inner_TwoFormHeatKernelPairingContinuity]
    exact continuous_const.mul (contMDiff_metricExteriorInnerAt g α _).continuous
  have he : (fun y => twoFormHeatKernel3 g o t ht x y (α y)) =
      fun y => ∑ i, D.inner (D.flat.symm (b.coord i))
        (twoFormHeatKernel3 g o t ht x y (α y)) • b i := by
    funext y
    simpa only [MetricFiberData.inner, LinearEquiv.apply_symm_apply, Module.Basis.coord_apply]
      using (b.sum_repr (twoFormHeatKernel3 g o t ht x y (α y))).symm
  rw [he]
  exact continuous_finsetSum _ (fun i _ => (hc _).smul continuous_const)

end Analysis

end PortTwoFormHeatKernelPairingContinuity


section PortRadialHeatKernelInitialPairing
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff Topology
namespace Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

omit [CompactSpace M] [T2Space (TangentBundle I M)] in
private theorem finite_radial_smooth_domain_RadialHeatKernelInitialPairing (g : SmoothRiemannianMetric I M)
    (p : M) (N : ℕ) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∀ j ≤ N,
      ∀ a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ,
      ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun y => (⟨y, radialHeatCoefficientSection g p j a y⟩ :
          TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
            (fun y => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) U := by
  induction N with
  | zero =>
    obtain ⟨U,hU,hpU,_,hs⟩ := radialHeatCoefficientSection_contMDiffOn g p 0
    exact ⟨U,hU,hpU,fun j hj a => by simpa only [Nat.le_zero.mp hj] using hs a⟩
  | succ N ih =>
    obtain ⟨U,hU,hpU,hs⟩ := ih
    obtain ⟨V,hV,hpV,_,ht⟩ := radialHeatCoefficientSection_contMDiffOn g p (N+1)
    refine ⟨U ∩ V,hU.inter hV,⟨hpU,hpV⟩,fun j hj a => ?_⟩
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · exact (ht a).mono inter_subset_right
    · exact (hs j (Nat.le_of_lt_succ hj) a).mono inter_subset_left

omit [CompactSpace M] [T2Space (TangentBundle I M)] in
private theorem smooth_radial_cutoff_RadialHeatKernelInitialPairing (g : SmoothRiemannianMetric I M)
    (p : M) {U : Set M} (hU : IsOpen U) (j : ℕ)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
    (hS : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun y => (⟨y,radialHeatCoefficientSection g p j a y⟩ :
        TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun y => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) U)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (hs : tsupport χ ⊆ U) :
    ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun y => (⟨y,χ y • radialHeatCoefficientSection g p j a y⟩ :
        TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun y => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) := by
  intro y
  by_cases hy : y ∈ tsupport χ
  · exact hχ.contMDiffAt.smul_section (hS.contMDiffAt (hU.mem_nhds (hs hy)))
  · have hzero := notMem_tsupport_iff_eventuallyEq.mp hy
    have h0 : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun z => (⟨z,0⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun z : M => TangentSpace I z [⋀^Fin 2]→L[ℝ] ℝ))) y :=
      (contMDiff_zeroSection ℝ
        (fun z : M => TangentSpace I z [⋀^Fin 2]→L[ℝ] ℝ)).contMDiffAt
    apply h0.congr_of_eventuallyEq
    filter_upwards [hzero] with z hz
    change χ z = 0 at hz
    simp only [hz,zero_smul]

/-- Gaussian averaging of the actual radial coefficients, after applying the
actual positive-time kernel, has the correct initial value in its fixed output
fiber. A squared smooth cutoff supplies global smooth coefficient extensions. -/
theorem exists_tendsto_integral_twoFormHeatKernel_radial_gaussian3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (p : M) (N : ℕ) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ (framedExpDiffeo g p).target ∧
      ∀ (χ : M → ℝ), ContMDiff I 𝓘(ℝ,ℝ) ∞ χ → χ p = 1 → tsupport χ ⊆ U →
      ∀ (t : ℝ) (ht : 0 < t) (x : M) (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ),
      Tendsto (fun s : ℝ => ∫ y,
        twoFormHeatKernel3 g o t ht x y
          ((χ y ^ 2 * DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel s
            (-((framedExpDiffeo g p).symm y))) •
            (∑ j ∈ Finset.range (N+1), s^j • radialHeatCoefficientSection g p j a y))
        ∂riemannianVolumeMeasure (I := I) (M := M) g)
        (𝓝[>] 0) (𝓝 (twoFormHeatKernel3 g o t ht x p a)) := by
  obtain ⟨V,hV,hpV,hVcoef⟩ := finite_radial_smooth_domain_RadialHeatKernelInitialPairing g p N
  let U := V ∩ (framedExpDiffeo g p).target
  have hpT : p ∈ (framedExpDiffeo g p).target := by
    simpa only [framedExp_zero] using
      (framedExpDiffeo g p).map_source (zero_mem_framedExp_source g p)
  refine ⟨U,hV.inter (framedExpDiffeo g p).open_target,⟨hpV,hpT⟩,
    inter_subset_right,fun χ hχ hχp hs t ht x a => ?_⟩
  let α : ℕ → DifferentialForm I M 2 := fun j => if hj : j ≤ N then
    ⟨fun y => χ y • radialHeatCoefficientSection g p j a y,
      smooth_radial_cutoff_RadialHeatKernelInitialPairing g p hV j a (hVcoef j hj a) χ hχ
        (hs.trans inter_subset_left)⟩ else 0
  have hα (j : ℕ) (hj : j ≤ N) (y : M) :
      α j y = χ y • radialHeatCoefficientSection g p j a y := by
    simp only [α,dite_eq_left hj]
    rfl
  let A : ℕ → M → (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
    fun j y => twoFormHeatKernel3 g o t ht x y (α j y)
  have hlim := tendsto_integral_manifold_gaussian_smul_polynomial
    g p N χ A hχ.continuous (HasCompactSupport.of_compactSpace χ) hχp
      (hs.trans inter_subset_right)
      (fun j _ => continuous_twoFormHeatKernel_apply3 g o t ht x (α j))
  have hA0 : A 0 p = twoFormHeatKernel3 g o t ht x p a := by
    dsimp only [A]
    rw [hα 0 (Nat.zero_le N) p,radialHeatCoefficientSection_zero,
      radialHeatLeadingSection_center,hχp,one_smul]
  rw [hA0] at hlim
  apply hlim.congr'
  filter_upwards with s
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    simp only [A,map_smul,map_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hα j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) y]
    simp only [map_smul,smul_smul]
    congr 1
    ring

end Analysis

end PortRadialHeatKernelInitialPairing


section PortTwoFormHeatTimeRegularity
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology InnerProductSpace

namespace Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)

private theorem heat_deriv_TwoFormHeatTimeRegularity {t : ℝ} (ht : 0 < t)
    (f : (tensorL2AlternatingProjection g 2).range) :
    HasDerivAt (fun s => twoFormHeatSemigroup3 g o s f)
      (twoFormHeatSemigroupDeriv3 g o t ht f) t := by
  have h := twoFormHeatSemigroup_hasDerivAt3 g o ht f
  rw [hodgeLaplacianTwoFormL2_heatSemigroup3 g o ht f, neg_neg] at h
  exact h

private theorem heat_deriv_add_TwoFormHeatTimeRegularity (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b)
    (f : (tensorL2AlternatingProjection g 2).range) :
    twoFormHeatSemigroupDeriv3 g o (a + b) (by positivity) f =
      twoFormHeatSemigroup3 g o a (twoFormHeatSemigroupDeriv3 g o b hb f) := by
  have hleft := (heat_deriv_TwoFormHeatTimeRegularity g o (show 0 < a + b by positivity) f).scomp b
    ((hasDerivAt_id b).const_add a)
  have hright := (twoFormHeatSemigroup3 g o a).hasFDerivAt.comp_hasDerivAt b
    (heat_deriv_TwoFormHeatTimeRegularity g o hb f)
  have he : (fun s => twoFormHeatSemigroup3 g o (a + s) f) =ᶠ[nhds b]
      (fun s => twoFormHeatSemigroup3 g o a (twoFormHeatSemigroup3 g o s f)) := by
    filter_upwards [eventually_gt_nhds hb] with s hs
    exact congrArg (fun L => L f) ((twoFormHeatSemigroup3 g o).apply_add a s ha hs.le)
  simpa only [one_smul] using (hleft.congr_of_eventuallyEq he.symm).unique hright

private theorem smooth_heat_laplacian_toL2_TwoFormHeatTimeRegularity (t : ℝ) (ht : 0 < t)
    (f : (tensorL2AlternatingProjection g 2).range) :
    smoothFormToAlternatingL2 g 2
        (metricHodgeLaplacian3Two g o (smoothTwoFormHeatSemigroup3 g o t ht f)) =
      -twoFormHeatSemigroupDeriv3 g o t ht f := by
  rw [← hodgeLaplacianTwoFormL2_smoothFormToAlternatingL23]
  have he : (⟨smoothFormToAlternatingL2 g 2 (smoothTwoFormHeatSemigroup3 g o t ht f),
      smoothFormToAlternatingL2_mem_hodgeLaplacianTwoFormL2_domain3 g o _⟩ :
      (hodgeLaplacianTwoFormL2 g).domain) =
    ⟨twoFormHeatSemigroup3 g o t f,
      twoFormHeatSemigroup_mem_hodgeLaplacianTwoFormL2_domain3 g o ht f⟩ :=
    Subtype.ext (smoothTwoFormHeatSemigroup_toL23 g o t ht f)
  rw [he, hodgeLaplacianTwoFormL2_heatSemigroup3]

private theorem smooth_heat_deriv_factor_TwoFormHeatTimeRegularity (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (f : (tensorL2AlternatingProjection g 2).range) :
    smoothTwoFormHeatSemigroup3 g o a ha (twoFormHeatSemigroupDeriv3 g o b hb f) =
      -metricHodgeLaplacian3Two g o
        (smoothTwoFormHeatSemigroup3 g o (a + b) (by positivity) f) := by
  apply smoothFormToAlternatingL2_injective g 2
  rw [smoothTwoFormHeatSemigroup_toL23, map_neg, smooth_heat_laplacian_toL2_TwoFormHeatTimeRegularity, neg_neg]
  exact (heat_deriv_add_TwoFormHeatTimeRegularity g o a b ha.le hb f).symm

/-- At every positive time the smooth heat flow solves the geometric Hodge heat
 equation at each point, for arbitrary alternating L² initial data. The function
 is extended by zero outside positive times solely to state the ordinary real
 derivative; the asserted derivative is at a strictly positive time. -/
theorem hasDerivAt_smoothTwoFormHeatSemigroup3 (t : ℝ) (ht : 0 < t)
    (f : (tensorL2AlternatingProjection g 2).range) (x : M) :
    HasDerivAt (fun s => if hs : 0 < s then
        smoothTwoFormHeatSemigroup3 g o s hs f x else 0)
      (-(metricHodgeLaplacian3Two g o (smoothTwoFormHeatSemigroup3 g o t ht f)) x) t := by
  let a := t / 2
  have ha : 0 < a := half_pos ht
  have hb : 0 < t - a := by dsimp [a]; linarith
  have hd := (heat_deriv_TwoFormHeatTimeRegularity g o hb f).scomp t ((hasDerivAt_id t).sub_const a)
  have hpoint := (twoFormHeatEvaluation3 g o a ha x).hasFDerivAt.comp_hasDerivAt t hd
  have he : (fun s => if hs : 0 < s then smoothTwoFormHeatSemigroup3 g o s hs f x else 0)
      =ᶠ[nhds t] (fun s => twoFormHeatEvaluation3 g o a ha x
        (twoFormHeatSemigroup3 g o (s - a) f)) := by
    filter_upwards [eventually_gt_nhds (show a < t by linarith)] with s hs
    rw [dite_eq_left (lt_trans ha hs), twoFormHeatEvaluation_apply3]
    have hh := smoothTwoFormHeatSemigroup_apply_add3 g o a (s - a) ha (by linarith) f
    have hab : a + (s - a) = s := by ring
    simpa only [hab] using congrArg (fun α : DifferentialForm I M 2 => α x) hh
  have hv : twoFormHeatEvaluation3 g o a ha x
      (twoFormHeatSemigroupDeriv3 g o (t - a) hb f) =
        -(metricHodgeLaplacian3Two g o (smoothTwoFormHeatSemigroup3 g o t ht f)) x := by
    rw [twoFormHeatEvaluation_apply3, smooth_heat_deriv_factor_TwoFormHeatTimeRegularity g o a (t - a) ha hb f]
    simp only [show a + (t - a) = t by ring, DifferentialForm.neg_apply]
    exact neg_one_smul ℝ
      ((metricHodgeLaplacian3Two g o (smoothTwoFormHeatSemigroup3 g o t ht f)) x)
  simpa only [one_smul, hv] using hpoint.congr_of_eventuallyEq he

end Analysis

end PortTwoFormHeatTimeRegularity


section PortTwoFormHeatKernelTimeRegularity
open Bundle Manifold DifferentialGeometry Module.End
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology InnerProductSpace

namespace Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)

/-- Heat evaluation and its adjoint may be split at any two positive times. -/
theorem twoFormHeatKernel_add3 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x y : M) :
    twoFormHeatKernel3 g o (a + b) (add_pos ha hb) x y =
      (twoFormHeatEvaluation3 g o a ha x).comp
        (twoFormHeatEvaluationAdjoint3 g o b hb y) := by
  apply ContinuousLinearMap.ext
  intro v
  apply (twoFormMetricData g x).flat.injective
  ext w
  change (twoFormMetricData g x).inner (twoFormHeatKernel3 g o (a + b) _ x y v) w =
    (twoFormMetricData g x).inner
      (twoFormHeatEvaluation3 g o a ha x (twoFormHeatEvaluationAdjoint3 g o b hb y v)) w
  rw [(twoFormMetricData g x).inner_comm
    (twoFormHeatEvaluation3 g o a ha x (twoFormHeatEvaluationAdjoint3 g o b hb y v)) w,
    ← twoFormHeatEvaluationAdjoint_inner3, real_inner_comm]
  apply (hasSum_twoFormHeatKernel_inner3 g o (a + b) (add_pos ha hb) x y v w).unique
  apply ((twoFormCurvatureShiftedResolventEigenbasis g).hasSum_inner_mul_inner
    (twoFormHeatEvaluationAdjoint3 g o b hb y v)
    (twoFormHeatEvaluationAdjoint3 g o a ha x w)).congr_fun
  intro i
  rw [← real_inner_comm (twoFormCurvatureShiftedResolventEigenbasis g i)
    (twoFormHeatEvaluationAdjoint3 g o a ha x w)]
  rw [twoFormHeatEvaluationAdjoint_inner3, twoFormHeatEvaluationAdjoint_inner3]
  simp only [twoFormHeatEvaluation_apply3, smoothTwoFormHeatSemigroup_eigenbasis3,
    DifferentialForm.smul_apply]
  rw [(twoFormMetricData g x).inner_comm (hodgeTwoFormEigenform3 g o i x) w]
  simp only [MetricFiberData.inner, map_smul, smul_eq_mul]
  have he : Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * (a + b)) =
      Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * a) *
      Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * b) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  ring

/-- The kernel column associated to a fixed input point and covector is an
actual smooth two-form on the output manifold. -/
def twoFormHeatKernelColumn3 (t : ℝ) (ht : 0 < t) (y : M)
    (v : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) : DifferentialForm I M 2 :=
  smoothTwoFormHeatSemigroup3 g o (t / 2) (half_pos ht)
    (twoFormHeatEvaluationAdjoint3 g o (t / 2) (half_pos ht) y v)

/-- The column agrees pointwise with the evaluation-adjoint heat kernel. -/
@[simp] theorem twoFormHeatKernelColumn_apply3 (t : ℝ) (ht : 0 < t) (x y : M)
    (v : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) :
    twoFormHeatKernelColumn3 g o t ht y v x = twoFormHeatKernel3 g o t ht x y v := rfl

/-- At every positive time the actual heat kernel solves the geometric Hodge
heat equation in its output variable. The zero extension only makes the time
function total and has no role at the positive time where the derivative is taken. -/
theorem hasDerivAt_twoFormHeatKernel3 (t : ℝ) (ht : 0 < t) (x y : M)
    (v : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) :
    HasDerivAt (fun s => if hs : 0 < s then twoFormHeatKernel3 g o s hs x y v else 0)
      (-(metricHodgeLaplacian3Two g o (twoFormHeatKernelColumn3 g o t ht y v)) x) t := by
  let b := t / 2
  have hb : 0 < b := half_pos ht
  have ha : 0 < t - b := by dsimp [b]; linarith
  let f := twoFormHeatEvaluationAdjoint3 g o b hb y v
  have hd := (hasDerivAt_smoothTwoFormHeatSemigroup3 g o (t - b) ha f x).scomp t
    ((hasDerivAt_id t).sub_const b)
  have he : (fun s => if hs : 0 < s then twoFormHeatKernel3 g o s hs x y v else 0)
      =ᶠ[nhds t] (fun s => if hs : 0 < s - b then
        smoothTwoFormHeatSemigroup3 g o (s - b) hs f x else 0) := by
    filter_upwards [eventually_gt_nhds (show b < t by linarith)] with s hs
    rw [dite_eq_left (lt_trans hb hs), dite_eq_left (sub_pos.mpr hs)]
    have hsum : s - b + b = s := sub_add_cancel s b
    have hk := twoFormHeatKernel_add3 g o (s - b) b (sub_pos.mpr hs) hb x y
    have happ := congrArg (fun L => L v) hk
    simpa only [hsum, ContinuousLinearMap.comp_apply, twoFormHeatEvaluation_apply3, f] using happ
  have hcol : smoothTwoFormHeatSemigroup3 g o (t - b) ha f =
      twoFormHeatKernelColumn3 g o t ht y v := by
    have ht' : t - b = t / 2 := by dsimp [b]; ring
    simp only [ht', f, b, twoFormHeatKernelColumn3]
  simpa only [one_smul, hcol] using hd.congr_of_eventuallyEq he

end Analysis

end PortTwoFormHeatKernelTimeRegularity


section PortTwoFormHeatShiftedInitialLimit
open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure

namespace Analysis

private theorem shifted_abs_inner_le_TwoFormHeatShiftedInitialLimit {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (D : MetricFiberData V) (v w : V) :
    |D.inner v w| ≤ Real.sqrt (D.inner v v) * Real.sqrt (D.inner w w) := by
  let W := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
  obtain ⟨e, he⟩ := D.exists_metric_linearEquiv
    (MetricFiberData.ofInnerProductSpace (F := W)) (by simp [W])
  have hn (u : V) : Real.sqrt (D.inner u u) = ‖e u‖ := by
    rw [← he, MetricFiberData.ofInnerProductSpace_inner, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
  rw [hn, hn, ← he, MetricFiberData.ofInnerProductSpace_inner]
  exact abs_real_inner_le_norm _ _

private theorem shifted_norm_le_sum_TwoFormHeatShiftedInitialLimit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (D : MetricFiberData V) (u : V) :
    ‖u‖ ≤ ∑ i, |D.inner (D.flat.symm ((Module.finBasis ℝ V).coord i)) u| *
      ‖Module.finBasis ℝ V i‖ := by
  let b := Module.finBasis ℝ V
  have he : u = ∑ i, D.inner (D.flat.symm (b.coord i)) u • b i := by
    simpa only [MetricFiberData.inner, LinearEquiv.apply_symm_apply, Module.Basis.coord_apply]
      using (b.sum_repr u).symm
  calc
    ‖u‖ = ‖∑ i, D.inner (D.flat.symm (b.coord i)) u • b i‖ := congrArg norm he
    _ ≤ ∑ i, ‖D.inner (D.flat.symm (b.coord i)) u • b i‖ := norm_sum_le _ _
    _ = ∑ i, |D.inner (D.flat.symm (b.coord i)) u| * ‖b i‖ := by
      simp only [norm_smul, Real.norm_eq_abs]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem shifted_fiber_inner_TwoFormHeatShiftedInitialLimit (x : M)
    (v w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).inner v w = 2 * metricExteriorInnerAt g x v w := by
  rw [twoFormMetricData_inner]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  erw [inner0S_identity_eq_sum g x 2 b (metricInverseInBasis_of_orthonormal g b hb)]
  change (∑ j : Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x)),
    v (fun i => b (j i)) * w (fun i => b (j i))) = _
  simpa only [show (Nat.factorial 2 : ℝ) = 2 by norm_num] using
    (factorial_mul_metricExteriorInnerAt g x b hb v w).symm

omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem shifted_continuous_fiberNorm_TwoFormHeatShiftedInitialLimit (α : DifferentialForm I M 2) :
    Continuous (fun y => Real.sqrt ((twoFormMetricData g y).inner (α y) (α y))) := by
  simp_rw [shifted_fiber_inner_TwoFormHeatShiftedInitialLimit]
  exact Real.continuous_sqrt.comp
    (continuous_const.mul (contMDiff_metricExteriorInnerAt g α α).continuous)

omit [I.Boundaryless] in
private theorem shifted_integrable_fiberNorm_TwoFormHeatShiftedInitialLimit (α : DifferentialForm I M 2) :
    Integrable (fun y => Real.sqrt ((twoFormMetricData g y).inner (α y) (α y)))
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  simpa using (shifted_continuous_fiberNorm_TwoFormHeatShiftedInitialLimit g α).continuousOn.integrableOn_compact
    isCompact_univ

private theorem shifted_evaluationAdjoint_norm_le_TwoFormHeatShiftedInitialLimit (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : M) (v : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ),
      ‖twoFormHeatEvaluationAdjoint3 g o a ha y v‖ ≤
        C * Real.sqrt ((twoFormMetricData g y).inner v v) := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_twoFormHeat_evaluation_bound3 g o a ha
  refine ⟨Real.sqrt 2 * C, by positivity, fun y v => ?_⟩
  let f := twoFormHeatEvaluationAdjoint3 g o a ha y v
  let D := twoFormMetricData g y
  have hinner : ‖f‖ ^ 2 = D.inner v (twoFormHeatEvaluation3 g o a ha y f) := by
    rw [← real_inner_self_eq_norm_sq]
    exact twoFormHeatEvaluationAdjoint_inner3 g o a ha y v f
  have hcs := shifted_abs_inner_le_TwoFormHeatShiftedInitialLimit D v (twoFormHeatEvaluation3 g o a ha y f)
  have hE : Real.sqrt (D.inner (twoFormHeatEvaluation3 g o a ha y f)
      (twoFormHeatEvaluation3 g o a ha y f)) ≤ Real.sqrt 2 * C * ‖f‖ := by
    have h := hbound f y
    have h2 : D.inner (twoFormHeatEvaluation3 g o a ha y f)
        (twoFormHeatEvaluation3 g o a ha y f) ≤ (Real.sqrt 2 * C * ‖f‖) ^ 2 := by
      rw [shifted_fiber_inner_TwoFormHeatShiftedInitialLimit, twoFormHeatEvaluation_apply3, mul_pow, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    exact (Real.sqrt_le_sqrt h2).trans (Real.sqrt_sq (by positivity)).le
  have hsq : ‖f‖ * ‖f‖ ≤ (Real.sqrt 2 * C * Real.sqrt (D.inner v v)) * ‖f‖ := by
    calc
      ‖f‖ * ‖f‖ = D.inner v (twoFormHeatEvaluation3 g o a ha y f) := by rw [← hinner, sq]
      _ ≤ |D.inner v (twoFormHeatEvaluation3 g o a ha y f)| := le_abs_self _
      _ ≤ Real.sqrt (D.inner v v) * Real.sqrt (D.inner (twoFormHeatEvaluation3 g o a ha y f)
          (twoFormHeatEvaluation3 g o a ha y f)) := hcs
      _ ≤ Real.sqrt (D.inner v v) * (Real.sqrt 2 * C * ‖f‖) :=
        mul_le_mul_of_nonneg_left hE (Real.sqrt_nonneg _)
      _ = _ := by ring
  by_cases h0 : ‖f‖ = 0
  · change ‖f‖ ≤ Real.sqrt 2 * C * Real.sqrt (D.inner v v)
    rw [h0]
    positivity
  · exact le_of_mul_le_mul_right hsq (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

private theorem shifted_kernel_pair_TwoFormHeatShiftedInitialLimit (a c τ : ℝ) (ha : 0 < a) (hc : 0 ≤ c) (hτ : 0 < τ)
    (h : τ = a + c + a) (x y : M)
    (v : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
    (w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).inner w (twoFormHeatKernel3 g o τ hτ x y v) =
      ⟪twoFormHeatEvaluationAdjoint3 g o a ha x w,
        twoFormHeatSemigroup3 g o c (twoFormHeatEvaluationAdjoint3 g o a ha y v)⟫_ℝ := by
  subst h
  rw [twoFormHeatKernel_add3 g o (a + c) a (by linarith) ha x y,
    twoFormHeatEvaluationAdjoint_inner3]
  exact congrArg (fun β : DifferentialForm I M 2 => (twoFormMetricData g x).inner w (β x))
    (smoothTwoFormHeatSemigroup_apply_add3 g o a c ha hc
      (twoFormHeatEvaluationAdjoint3 g o a ha y v))

private theorem shifted_kernel_sub_pair_TwoFormHeatShiftedInitialLimit (a c₁ c₂ τ₁ τ₂ : ℝ) (ha : 0 < a)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (h₁ : τ₁ = a + c₁ + a) (h₂ : τ₂ = a + c₂ + a) (x y : M)
    (v : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
    (w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).inner w
        (twoFormHeatKernel3 g o τ₁ hτ₁ x y v - twoFormHeatKernel3 g o τ₂ hτ₂ x y v) =
      ⟪twoFormHeatSemigroup3 g o c₁ (twoFormHeatEvaluationAdjoint3 g o a ha x w) -
          twoFormHeatSemigroup3 g o c₂ (twoFormHeatEvaluationAdjoint3 g o a ha x w),
        twoFormHeatEvaluationAdjoint3 g o a ha y v⟫_ℝ := by
  have hs₁ : ⟪twoFormHeatSemigroup3 g o c₁ (twoFormHeatEvaluationAdjoint3 g o a ha x w),
      twoFormHeatEvaluationAdjoint3 g o a ha y v⟫_ℝ =
      ⟪twoFormHeatEvaluationAdjoint3 g o a ha x w,
        twoFormHeatSemigroup3 g o c₁ (twoFormHeatEvaluationAdjoint3 g o a ha y v)⟫_ℝ :=
    (twoFormHeatSemigroup_isSelfAdjoint3 g o hc₁).isSymmetric _ _
  have hs₂ : ⟪twoFormHeatSemigroup3 g o c₂ (twoFormHeatEvaluationAdjoint3 g o a ha x w),
      twoFormHeatEvaluationAdjoint3 g o a ha y v⟫_ℝ =
      ⟪twoFormHeatEvaluationAdjoint3 g o a ha x w,
        twoFormHeatSemigroup3 g o c₂ (twoFormHeatEvaluationAdjoint3 g o a ha y v)⟫_ℝ :=
    (twoFormHeatSemigroup_isSelfAdjoint3 g o hc₂).isSymmetric _ _
  have hsub : (twoFormMetricData g x).inner w
      (twoFormHeatKernel3 g o τ₁ hτ₁ x y v - twoFormHeatKernel3 g o τ₂ hτ₂ x y v) =
      (twoFormMetricData g x).inner w (twoFormHeatKernel3 g o τ₁ hτ₁ x y v) -
        (twoFormMetricData g x).inner w (twoFormHeatKernel3 g o τ₂ hτ₂ x y v) :=
    map_sub ((twoFormMetricData g x).flat w) _ _
  rw [hsub, shifted_kernel_pair_TwoFormHeatShiftedInitialLimit g o a c₁ τ₁ ha hc₁ hτ₁ h₁,
    shifted_kernel_pair_TwoFormHeatShiftedInitialLimit g o a c₂ τ₂ ha hc₂ hτ₂ h₂, inner_sub_left, hs₁, hs₂]

private theorem shifted_pair_modulus_TwoFormHeatShiftedInitialLimit (t : ℝ) (ht : 0 < t) (x : M)
    (w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    ∃ η : ℝ → ℝ, (∀ τ, 0 ≤ η τ) ∧ Filter.Tendsto η (nhds t) (nhds 0) ∧
      ∀ (τ : ℝ) (hτ : 0 < τ), t / 2 < τ →
        ∀ (y : M) (v : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ),
          |(twoFormMetricData g x).inner w
            (twoFormHeatKernel3 g o τ hτ x y v - twoFormHeatKernel3 g o t ht x y v)| ≤
            η τ * Real.sqrt ((twoFormMetricData g y).inner v v) := by
  have ha : 0 < t / 4 := by positivity
  obtain ⟨C, hC, hadj⟩ := shifted_evaluationAdjoint_norm_le_TwoFormHeatShiftedInitialLimit g o (t / 4) ha
  let φ := twoFormHeatEvaluationAdjoint3 g o (t / 4) ha x w
  refine ⟨fun τ => ‖twoFormHeatSemigroup3 g o (τ - t / 2) φ -
      twoFormHeatSemigroup3 g o (t / 2) φ‖ * C,
    fun τ => mul_nonneg (norm_nonneg _) hC, ?_, ?_⟩
  · have hc : ContinuousAt (fun s : ℝ => twoFormHeatSemigroup3 g o s φ) (t / 2) :=
      ((twoFormHeatSemigroup3 g o).continuousOn_apply φ).continuousAt
        (Ici_mem_nhds (by positivity))
    have hshift : Filter.Tendsto (fun τ : ℝ => τ - t / 2) (nhds t) (nhds (t / 2)) := by
      have h : Filter.Tendsto (fun τ : ℝ => τ - t / 2) (nhds t) (nhds (t - t / 2)) :=
        (continuous_sub_right (t / 2)).tendsto t
      have he : t - t / 2 = t / 2 := by ring
      rwa [he] at h
    have h1 : Filter.Tendsto (fun τ : ℝ => twoFormHeatSemigroup3 g o (τ - t / 2) φ)
        (nhds t) (nhds (twoFormHeatSemigroup3 g o (t / 2) φ)) := hc.tendsto.comp hshift
    have h2 := ((h1.sub_const (twoFormHeatSemigroup3 g o (t / 2) φ)).norm).mul_const C
    simpa only [sub_self, norm_zero, zero_mul] using h2
  · intro τ hτ hlt y v
    have h₁ : τ = t / 4 + (τ - t / 2) + t / 4 := by ring
    have h₂ : t = t / 4 + t / 2 + t / 4 := by ring
    rw [shifted_kernel_sub_pair_TwoFormHeatShiftedInitialLimit g o (t / 4) (τ - t / 2) (t / 2) τ t ha (by linarith)
      (by positivity) hτ ht h₁ h₂ x y v w, mul_assoc]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hadj y v) (norm_nonneg _))

private theorem shifted_norm_modulus_TwoFormHeatShiftedInitialLimit (t : ℝ) (ht : 0 < t) (x : M) :
    ∃ η : ℝ → ℝ, (∀ τ, 0 ≤ η τ) ∧ Filter.Tendsto η (nhds t) (nhds 0) ∧
      ∀ (τ : ℝ) (hτ : 0 < τ), t / 2 < τ →
        ∀ (y : M) (v : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ),
          ‖twoFormHeatKernel3 g o τ hτ x y v - twoFormHeatKernel3 g o t ht x y v‖ ≤
            η τ * Real.sqrt ((twoFormMetricData g y).inner v v) := by
  let D := twoFormMetricData g x
  let b := Module.finBasis ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
  choose η hη0 hηt hηb using fun i => shifted_pair_modulus_TwoFormHeatShiftedInitialLimit g o t ht x (D.flat.symm (b.coord i))
  refine ⟨fun τ => ∑ i, η i τ * ‖b i‖,
    fun τ => Finset.sum_nonneg (fun i _ => mul_nonneg (hη0 i τ) (norm_nonneg _)), ?_, ?_⟩
  · have h := tendsto_finsetSum Finset.univ (fun i _ => (hηt i).mul_const ‖b i‖)
    simpa only [zero_mul, Finset.sum_const_zero] using h
  · intro τ hτ hlt y v
    calc
      ‖twoFormHeatKernel3 g o τ hτ x y v - twoFormHeatKernel3 g o t ht x y v‖ ≤
          ∑ i, |D.inner (D.flat.symm (b.coord i))
            (twoFormHeatKernel3 g o τ hτ x y v - twoFormHeatKernel3 g o t ht x y v)| * ‖b i‖ :=
        shifted_norm_le_sum_TwoFormHeatShiftedInitialLimit D _
      _ ≤ ∑ i, (η i τ * Real.sqrt ((twoFormMetricData g y).inner v v)) * ‖b i‖ :=
        Finset.sum_le_sum (fun i _ =>
          mul_le_mul_of_nonneg_right (hηb i τ hτ hlt y v) (norm_nonneg _))
      _ = (∑ i, η i τ * ‖b i‖) * Real.sqrt ((twoFormMetricData g y).inner v v) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun i _ => by ring)

private theorem shifted_L1_modulus_TwoFormHeatShiftedInitialLimit (t : ℝ) (ht : 0 < t) (x : M) :
    ∃ η : ℝ → ℝ, (∀ τ, 0 ≤ η τ) ∧ Filter.Tendsto η (nhds t) (nhds 0) ∧
      ∀ (τ : ℝ) (hτ : 0 < τ), t / 2 < τ → ∀ α : DifferentialForm I M 2,
        ‖smoothTwoFormHeatSemigroup3 g o τ hτ (smoothFormToAlternatingL2 g 2 α) x -
          smoothTwoFormHeatSemigroup3 g o t ht (smoothFormToAlternatingL2 g 2 α) x‖ ≤
          η τ * ∫ y, Real.sqrt ((twoFormMetricData g y).inner (α y) (α y))
            ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  obtain ⟨η, hη0, hηt, hηb⟩ := shifted_norm_modulus_TwoFormHeatShiftedInitialLimit g o t ht x
  refine ⟨η, hη0, hηt, fun τ hτ hlt α => ?_⟩
  have h₁ := integrable_twoFormHeatKernel_apply3 g o τ hτ x α
  have h₂ := integrable_twoFormHeatKernel_apply3 g o t ht x α
  have hn := shifted_integrable_fiberNorm_TwoFormHeatShiftedInitialLimit g α
  rw [← twoFormHeatKernel_integral3 g o τ hτ x α, ← twoFormHeatKernel_integral3 g o t ht x α,
    ← integral_sub h₁ h₂]
  calc
    ‖∫ y, (twoFormHeatKernel3 g o τ hτ x y (α y) - twoFormHeatKernel3 g o t ht x y (α y))
        ∂riemannianVolumeMeasure (I := I) (M := M) g‖ ≤
        ∫ y, ‖twoFormHeatKernel3 g o τ hτ x y (α y) - twoFormHeatKernel3 g o t ht x y (α y)‖
          ∂riemannianVolumeMeasure (I := I) (M := M) g := norm_integral_le_integral_norm _
    _ ≤ ∫ y, η τ * Real.sqrt ((twoFormMetricData g y).inner (α y) (α y))
          ∂riemannianVolumeMeasure (I := I) (M := M) g :=
      integral_mono (h₁.sub h₂).norm (hn.const_mul _) (fun y => hηb τ hτ hlt y (α y))
    _ = η τ * ∫ y, Real.sqrt ((twoFormMetricData g y).inner (α y) (α y))
          ∂riemannianVolumeMeasure (I := I) (M := M) g := integral_const_mul _ _

/-- For a fixed output point and output covector, the pairing of the actual
heat kernel is continuous in time at every positive time, uniformly in the
input point and in the input covector measured by the fibre metric there. -/
theorem eventually_twoFormHeatKernel_pairing_sub_le3 (t : ℝ) (ht : 0 < t) (x : M)
    (w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ τ in nhds t, ∀ (hτ : 0 < τ) (y : M) (v : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ),
      |(twoFormMetricData g x).inner w
        (twoFormHeatKernel3 g o τ hτ x y v - twoFormHeatKernel3 g o t ht x y v)| ≤
        δ * Real.sqrt ((twoFormMetricData g y).inner v v) := by
  obtain ⟨η, -, hηt, hηb⟩ := shifted_pair_modulus_TwoFormHeatShiftedInitialLimit g o t ht x w
  filter_upwards [hηt.eventually (gt_mem_nhds hδ),
    lt_mem_nhds (show t / 2 < t by linarith)] with τ hη hlt hτ y v
  exact (hηb τ hτ hlt y v).trans (mul_le_mul_of_nonneg_right hη.le (Real.sqrt_nonneg _))

/-- For a fixed output point, the actual heat kernel is continuous in time at
every positive time in the norm of the output fibre, uniformly in the input
point and in the input covector measured by the fibre metric there. -/
theorem eventually_twoFormHeatKernel_sub_norm_le3 (t : ℝ) (ht : 0 < t) (x : M)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ τ in nhds t, ∀ (hτ : 0 < τ) (y : M) (v : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ),
      ‖twoFormHeatKernel3 g o τ hτ x y v - twoFormHeatKernel3 g o t ht x y v‖ ≤
        δ * Real.sqrt ((twoFormMetricData g y).inner v v) := by
  obtain ⟨η, -, hηt, hηb⟩ := shifted_norm_modulus_TwoFormHeatShiftedInitialLimit g o t ht x
  filter_upwards [hηt.eventually (gt_mem_nhds hδ),
    lt_mem_nhds (show t / 2 < t by linarith)] with τ hη hlt hτ y v
  exact (hηb τ hτ hlt y v).trans (mul_le_mul_of_nonneg_right hη.le (Real.sqrt_nonneg _))

/-- At a fixed output point, the heat flow of smooth two-forms is continuous in
time at every positive time, uniformly over inputs of bounded L¹ norm for the
fibre metric. -/
theorem eventually_twoFormHeat_sub_norm_le_integral3 (t : ℝ) (ht : 0 < t) (x : M)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ τ in nhds t, ∀ (hτ : 0 < τ) (α : DifferentialForm I M 2),
      ‖smoothTwoFormHeatSemigroup3 g o τ hτ (smoothFormToAlternatingL2 g 2 α) x -
        smoothTwoFormHeatSemigroup3 g o t ht (smoothFormToAlternatingL2 g 2 α) x‖ ≤
        δ * ∫ y, Real.sqrt ((twoFormMetricData g y).inner (α y) (α y))
          ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  obtain ⟨η, -, hηt, hηb⟩ := shifted_L1_modulus_TwoFormHeatShiftedInitialLimit g o t ht x
  filter_upwards [hηt.eventually (gt_mem_nhds hδ),
    lt_mem_nhds (show t / 2 < t by linarith)] with τ hη hlt hτ α
  exact (hηb τ hτ hlt α).trans (mul_le_mul_of_nonneg_right hη.le
    (integral_nonneg (fun y => Real.sqrt_nonneg _)))

/-- Moving-time form of the initial limit. Let smooth two-forms `P i` converge
weakly against the fixed positive-time kernel row at `x`, with an eventual
uniform L¹ bound for the fibre metric. Then their heat flow at any times `s i`
tending to `t` has the same limit at `x`. -/
theorem tendsto_twoFormHeat_moving_time3 {ι : Type*} {l : Filter ι}
    (P : ι → DifferentialForm I M 2) (s : ι → ℝ) (t : ℝ) (ht : 0 < t) (x : M)
    (c : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (hs : Filter.Tendsto s l (nhds t))
    (hweak : Filter.Tendsto (fun i => ∫ y, twoFormHeatKernel3 g o t ht x y (P i y)
        ∂riemannianVolumeMeasure (I := I) (M := M) g) l (nhds c))
    (hL1 : ∃ B : ℝ, ∀ᶠ i in l,
      ∫ y, Real.sqrt ((twoFormMetricData g y).inner (P i y) (P i y))
        ∂riemannianVolumeMeasure (I := I) (M := M) g ≤ B) :
    Filter.Tendsto (fun i => if h : 0 < s i then
        smoothTwoFormHeatSemigroup3 g o (s i) h (smoothFormToAlternatingL2 g 2 (P i)) x
        else 0) l (nhds c) := by
  obtain ⟨η, hη0, hηt, hηb⟩ := shifted_L1_modulus_TwoFormHeatShiftedInitialLimit g o t ht x
  obtain ⟨B, hB⟩ := hL1
  have hstatic : Filter.Tendsto
      (fun i => smoothTwoFormHeatSemigroup3 g o t ht (smoothFormToAlternatingL2 g 2 (P i)) x)
      l (nhds c) :=
    Filter.Tendsto.congr (fun i => twoFormHeatKernel_integral3 g o t ht x (P i)) hweak
  have hbound : Filter.Tendsto (fun i => η (s i) * B) l (nhds 0) := by
    have h : Filter.Tendsto (fun i => η (s i)) l (nhds 0) := hηt.comp hs
    simpa only [zero_mul] using h.mul_const B
  have hdiff : Filter.Tendsto (fun i => (if h : 0 < s i then
        smoothTwoFormHeatSemigroup3 g o (s i) h (smoothFormToAlternatingL2 g 2 (P i)) x
        else 0) -
        smoothTwoFormHeatSemigroup3 g o t ht (smoothFormToAlternatingL2 g 2 (P i)) x)
      l (nhds 0) := by
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [hs.eventually (lt_mem_nhds (show t / 2 < t by linarith)), hB]
      with i hi hBi
    have h0 : 0 < s i := by linarith
    rw [dite_eq_left h0]
    exact (hηb (s i) h0 hi (P i)).trans (mul_le_mul_of_nonneg_left hBi (hη0 _))
  have h := hdiff.add hstatic
  simpa only [sub_add_cancel, zero_add] using h

/-- The time-shifted initial limit. If smooth approximate columns `P ε` converge
weakly against the fixed positive-time kernel row at `x` and have an eventual
uniform L¹ bound for the fibre metric, then their heat flow at the moving time
`t - ε` has the same limit at `x`. -/
theorem tendsto_twoFormHeat_shifted_column3
    (P : ℝ → DifferentialForm I M 2) (p : M) (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
    (t : ℝ) (ht : 0 < t) (x : M)
    (hweak : Filter.Tendsto (fun ε => ∫ y, twoFormHeatKernel3 g o t ht x y (P ε y)
        ∂riemannianVolumeMeasure (I := I) (M := M) g)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (twoFormHeatKernel3 g o t ht x p a)))
    (hL1 : ∃ B : ℝ, ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      ∫ y, Real.sqrt ((twoFormMetricData g y).inner (P ε y) (P ε y))
        ∂riemannianVolumeMeasure (I := I) (M := M) g ≤ B) :
    Filter.Tendsto (fun ε => if h : 0 < t - ε then
        smoothTwoFormHeatSemigroup3 g o (t - ε) h (smoothFormToAlternatingL2 g 2 (P ε)) x
        else 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds (twoFormHeatKernel3 g o t ht x p a)) := by
  have hshift : Filter.Tendsto (fun ε : ℝ => t - ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds t) := by
    have h : Filter.Tendsto (fun ε : ℝ => t - ε) (nhds 0) (nhds (t - 0)) :=
      (continuous_sub_left t).tendsto 0
    rw [sub_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact tendsto_twoFormHeat_moving_time3 g o P (fun ε => t - ε) t ht x
    (twoFormHeatKernel3 g o t ht x p a) hshift hweak hL1

end Analysis

end PortTwoFormHeatShiftedInitialLimit


section PortRadialGaussianColumnInitialLimit
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace Analysis

private theorem column_fiberNorm_eq_norm_RadialGaussianColumnInitialLimit {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (D : MetricFiberData V) :
    ∃ e : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)),
      ∀ u, Real.sqrt (D.inner u u) = ‖e u‖ := by
  let W := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
  obtain ⟨e, he⟩ := D.exists_metric_linearEquiv
    (MetricFiberData.ofInnerProductSpace (F := W)) (by simp [W])
  refine ⟨e, fun u => ?_⟩
  rw [← he, MetricFiberData.ofInnerProductSpace_inner, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

private theorem column_fiberNorm_smul_RadialGaussianColumnInitialLimit {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (D : MetricFiberData V) (c : ℝ) (v : V) :
    Real.sqrt (D.inner (c • v) (c • v)) = |c| * Real.sqrt (D.inner v v) := by
  obtain ⟨e, he⟩ := column_fiberNorm_eq_norm_RadialGaussianColumnInitialLimit D
  rw [he, he, map_smul, norm_smul, Real.norm_eq_abs]

private theorem column_fiberNorm_sum_le_RadialGaussianColumnInitialLimit {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (D : MetricFiberData V) {ι : Type*} (s : Finset ι)
    (v : ι → V) :
    Real.sqrt (D.inner (∑ j ∈ s, v j) (∑ j ∈ s, v j)) ≤
      ∑ j ∈ s, Real.sqrt (D.inner (v j) (v j)) := by
  obtain ⟨e, he⟩ := column_fiberNorm_eq_norm_RadialGaussianColumnInitialLimit D
  rw [he, map_sum]
  simp_rw [he]
  exact norm_sum_le _ _

section FibreNorm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M)

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem column_fiber_inner_RadialGaussianColumnInitialLimit (x : M)
    (v w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).inner v w = 2 * metricExteriorInnerAt g x v w := by
  rw [twoFormMetricData_inner]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  erw [inner0S_identity_eq_sum g x 2 b (metricInverseInBasis_of_orthonormal g b hb)]
  change (∑ j : Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x)),
    v (fun i => b (j i)) * w (fun i => b (j i))) = _
  simpa only [show (Nat.factorial 2 : ℝ) = 2 by norm_num] using
    (factorial_mul_metricExteriorInnerAt g x b hb v w).symm

omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem column_continuous_fiberNorm_RadialGaussianColumnInitialLimit (α : DifferentialForm I M 2) :
    Continuous (fun y => Real.sqrt ((twoFormMetricData g y).inner (α y) (α y))) := by
  simp_rw [column_fiber_inner_RadialGaussianColumnInitialLimit]
  exact Real.continuous_sqrt.comp
    (continuous_const.mul (contMDiff_metricExteriorInnerAt g α α).continuous)

omit [I.Boundaryless] in
private theorem column_integrable_fiberNorm_RadialGaussianColumnInitialLimit (α : DifferentialForm I M 2) :
    Integrable (fun y => Real.sqrt ((twoFormMetricData g y).inner (α y) (α y)))
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  simpa using (column_continuous_fiberNorm_RadialGaussianColumnInitialLimit g α).continuousOn.integrableOn_compact
    isCompact_univ

omit [I.Boundaryless] [T2Space M] in
/-- A polynomial in the time `s ∈ [0, 1]` with smooth form coefficients has a
fibre norm bounded uniformly in the time and in the point; a scalar factor
comes out with its absolute value. -/
private theorem column_pointwise_bound_RadialGaussianColumnInitialLimit (N : ℕ) (α : ℕ → DifferentialForm I M 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ (c : ℝ) (y : M),
      Real.sqrt ((twoFormMetricData g y).inner
        (c • ∑ j ∈ Finset.range (N + 1), s ^ j • α j y)
        (c • ∑ j ∈ Finset.range (N + 1), s ^ j • α j y)) ≤ B * |c| := by
  have hb (j : ℕ) : ∃ C : ℝ, ∀ y,
      Real.sqrt ((twoFormMetricData g y).inner (α j y) (α j y)) ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      (column_continuous_fiberNorm_RadialGaussianColumnInitialLimit g (α j)).continuousOn
    exact ⟨C, fun y => (le_abs_self _).trans (hC y (mem_univ y))⟩
  choose C hC using hb
  refine ⟨∑ j ∈ Finset.range (N + 1), |C j|,
    Finset.sum_nonneg (fun j _ => abs_nonneg _), fun s hs0 hs1 c y => ?_⟩
  have hsum : Real.sqrt ((twoFormMetricData g y).inner
      (∑ j ∈ Finset.range (N + 1), s ^ j • α j y)
      (∑ j ∈ Finset.range (N + 1), s ^ j • α j y)) ≤
      ∑ j ∈ Finset.range (N + 1), |C j| := by
    refine (column_fiberNorm_sum_le_RadialGaussianColumnInitialLimit (twoFormMetricData g y) (Finset.range (N + 1))
      (fun j => s ^ j • α j y)).trans (Finset.sum_le_sum (fun j _ => ?_))
    have hj := column_fiberNorm_smul_RadialGaussianColumnInitialLimit (twoFormMetricData g y) (s ^ j) (α j y)
    rw [abs_of_nonneg (pow_nonneg hs0 j)] at hj
    calc
      _ = s ^ j * Real.sqrt ((twoFormMetricData g y).inner (α j y) (α j y)) := hj
      _ ≤ 1 * |C j| := mul_le_mul (pow_le_one₀ hs0 hs1)
        ((hC j y).trans (le_abs_self _)) (Real.sqrt_nonneg _) zero_le_one
      _ = |C j| := one_mul _
  calc
    _ = |c| * Real.sqrt ((twoFormMetricData g y).inner
        (∑ j ∈ Finset.range (N + 1), s ^ j • α j y)
        (∑ j ∈ Finset.range (N + 1), s ^ j • α j y)) :=
      column_fiberNorm_smul_RadialGaussianColumnInitialLimit (twoFormMetricData g y) c _
    _ ≤ |c| * ∑ j ∈ Finset.range (N + 1), |C j| :=
      mul_le_mul_of_nonneg_left hsum (abs_nonneg c)
    _ = (∑ j ∈ Finset.range (N + 1), |C j|) * |c| := mul_comm _ _

end FibreNorm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

omit [CompactSpace M] [T2Space (TangentBundle I M)] in
private theorem column_finite_radial_smooth_domain_RadialGaussianColumnInitialLimit (g : SmoothRiemannianMetric I M)
    (p : M) (N : ℕ) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∀ j ≤ N,
      ∀ a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ,
      ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun y => (⟨y, radialHeatCoefficientSection g p j a y⟩ :
          TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
            (fun y => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) U := by
  induction N with
  | zero =>
    obtain ⟨U,hU,hpU,_,hs⟩ := radialHeatCoefficientSection_contMDiffOn g p 0
    exact ⟨U,hU,hpU,fun j hj a => by simpa only [Nat.le_zero.mp hj] using hs a⟩
  | succ N ih =>
    obtain ⟨U,hU,hpU,hs⟩ := ih
    obtain ⟨V,hV,hpV,_,ht⟩ := radialHeatCoefficientSection_contMDiffOn g p (N+1)
    refine ⟨U ∩ V,hU.inter hV,⟨hpU,hpV⟩,fun j hj a => ?_⟩
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · exact (ht a).mono inter_subset_right
    · exact (hs j (Nat.le_of_lt_succ hj) a).mono inter_subset_left

omit [CompactSpace M] [T2Space (TangentBundle I M)] in
private theorem column_smooth_radial_cutoff_RadialGaussianColumnInitialLimit (g : SmoothRiemannianMetric I M)
    (p : M) {U : Set M} (hU : IsOpen U) (j : ℕ)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
    (hS : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun y => (⟨y,radialHeatCoefficientSection g p j a y⟩ :
        TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun y => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) U)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (hs : tsupport χ ⊆ U) :
    ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun y => (⟨y,χ y • radialHeatCoefficientSection g p j a y⟩ :
        TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun y => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) := by
  intro y
  by_cases hy : y ∈ tsupport χ
  · exact hχ.contMDiffAt.smul_section (hS.contMDiffAt (hU.mem_nhds (hs hy)))
  · have hzero := notMem_tsupport_iff_eventuallyEq.mp hy
    have h0 : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun z => (⟨z,0⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun z : M => TangentSpace I z [⋀^Fin 2]→L[ℝ] ℝ))) y :=
      (contMDiff_zeroSection ℝ
        (fun z : M => TangentSpace I z [⋀^Fin 2]→L[ℝ] ℝ)).contMDiffAt
    apply h0.congr_of_eventuallyEq
    filter_upwards [hzero] with z hz
    change χ z = 0 at hz
    simp only [hz,zero_smul]

omit [CompactSpace M] [T2Space (TangentBundle I M)] in
/-- The cut-off radial coefficients are global smooth two-forms. -/
private theorem column_exists_cutoff_forms_RadialGaussianColumnInitialLimit (g : SmoothRiemannianMetric I M)
    (p : M) (N : ℕ) {V : Set M} (hV : IsOpen V)
    (hVcoef : ∀ j ≤ N, ∀ a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ,
      ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun y => (⟨y, radialHeatCoefficientSection g p j a y⟩ :
          TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
            (fun y => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) V)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ) (hs : tsupport χ ⊆ V)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) :
    ∃ α : ℕ → DifferentialForm I M 2, ∀ j ≤ N, ∀ y,
      α j y = χ y • radialHeatCoefficientSection g p j a y := by
  refine ⟨fun j => if hj : j ≤ N then
    ⟨fun y => χ y • radialHeatCoefficientSection g p j a y,
      column_smooth_radial_cutoff_RadialGaussianColumnInitialLimit g p hV j a (hVcoef j hj a) χ hχ hs⟩ else 0,
    fun j hj y => ?_⟩
  simp only [dite_eq_left hj]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem column_contDiff_heatKernel_RadialGaussianColumnInitialLimit (s : ℝ) :
    ContDiff ℝ ∞ (fun z : E =>
      DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel s (-z)) := by
  unfold DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel
    DifferentialGeometry.Analysis.Parabolic.Euclidean.baseHeat
  exact contDiff_const.mul (contDiff_const.mul (Real.contDiff_exp.comp
    (contDiff_const.mul ((contDiff_norm_sq ℝ).comp
      ((contDiff_const_smul _).comp contDiff_neg)))))

omit [CompactSpace M] [T2Space M] in
/-- The inverse of the orthonormal exponential chart is smooth on a small open
neighbourhood of its centre. -/
private theorem column_framed_symm_smooth_RadialGaussianColumnInitialLimit (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧
      ContMDiffOn I 𝓘(ℝ, E) ∞ (fun y => (framedExpDiffeo g p).symm y) V := by
  let V := (normalChartAt g p).source ∩
    (normalChartAt g p) ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p)
  have hV : IsOpen V :=
    (normalChartAt_contMDiffOn g p).continuousOn.isOpen_inter_preimage
      (normalChartAt g p).open_source Metric.isOpen_ball
  have hpV : p ∈ V := by
    refine ⟨normalChartAt_source g p, ?_⟩
    change normalChartAt g p p ∈ Metric.ball (0 : E) (expMapC2Radius g p)
    rw [normalChartAt_centre]
    exact Metric.mem_ball_self (expMapC2Radius_pos g p)
  have hchart : ContMDiffOn I 𝓘(ℝ, E) ∞ (normalChartAt g p) V := by
    apply (normal_chart_at_cont_mdiff_on_infty g p).mono
    intro q hq
    refine ⟨normalChartAt g p q, hq.2, ?_⟩
    exact (normalChartAt_symm_apply g p ((normalChartAt g p).map_source hq.1)).symm.trans
      ((normalChartAt g p).left_inv hq.1)
  let L : E ≃L[ℝ] E :=
    (normalFrame g p).trans (tangentSpaceModelContinuousLinearEquiv (I := I) p)
  exact ⟨V, hV, hpV, L.symm.toContinuousLinearMap.contMDiff.comp_contMDiffOn hchart⟩

omit [CompactSpace M] [T2Space M] in
/-- The cut-off Gaussian in the orthonormal exponential chart is a global smooth
function once the cut-off is supported where the chart inverse is smooth. -/
private theorem column_smooth_cutoff_gaussian_RadialGaussianColumnInitialLimit (g : SmoothRiemannianMetric I M) (p : M)
    {V : Set M} (hV : IsOpen V)
    (hΨ : ContMDiffOn I 𝓘(ℝ, E) ∞ (fun y => (framedExpDiffeo g p).symm y) V)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ) (hs : tsupport χ ⊆ V) (s : ℝ) :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun y => χ y *
      DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel s
        (-((framedExpDiffeo g p).symm y))) := by
  intro y
  by_cases hy : y ∈ tsupport χ
  · have h1 := hΨ.contMDiffAt (hV.mem_nhds (hs hy))
    have h2 : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (fun y =>
        DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel s
          (-((framedExpDiffeo g p).symm y))) y :=
      (column_contDiff_heatKernel_RadialGaussianColumnInitialLimit (E := E) s).contMDiff.contMDiffAt.comp y h1
    exact hχ.contMDiffAt.mul h2
  · have hzero := notMem_tsupport_iff_eventuallyEq.mp hy
    have h0 : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (fun _ : M => (0 : ℝ)) y := contMDiffAt_const
    apply h0.congr_of_eventuallyEq
    filter_upwards [hzero] with z hz
    change χ z = 0 at hz
    simp only [hz, zero_mul]

omit [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] [T2Space (TangentBundle I M)]
  [I.Boundaryless] in
/-- A smooth time-dependent scalar factor times a polynomial in time with smooth
form coefficients is a family of smooth forms. -/
private theorem column_exists_form_RadialGaussianColumnInitialLimit (N : ℕ) (α : ℕ → DifferentialForm I M 2)
    (G : ℝ → M → ℝ) (hG : ∀ s, ContMDiff I 𝓘(ℝ,ℝ) ∞ (G s)) :
    ∃ P : ℝ → DifferentialForm I M 2, ∀ s y,
      P s y = G s y • ∑ j ∈ Finset.range (N+1), s^j • α j y := by
  refine ⟨fun s => ⟨fun y => G s y • ∑ j ∈ Finset.range (N+1), s^j • α j y, ?_⟩,
    fun s y => rfl⟩
  exact (hG s).smul_section (ContMDiff.sum_section
    (fun j _ => (α j).contMDiff.const_smul_section (a := s^j)))

/-- The total mass of the cut-off Gaussian is eventually at most two. -/
private theorem column_eventually_gaussian_mass_le_RadialGaussianColumnInitialLimit (g : SmoothRiemannianMetric I M)
    (p : M) (χ : M → ℝ) (hχ : Continuous χ) (hχp : χ p = 1)
    (hs : tsupport χ ⊆ (framedExpDiffeo g p).target) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∫ y, |χ y *
        DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel s
          (-((framedExpDiffeo g p).symm y))|
      ∂riemannianVolumeMeasure (I := I) (M := M) g ≤ 2 := by
  have hsupp : tsupport (fun y => |χ y|) ⊆ (framedExpDiffeo g p).target := by
    have he : Function.support (fun y => |χ y|) = Function.support χ := by
      ext y
      simp only [Function.mem_support, ne_eq, abs_eq_zero]
    rw [tsupport, he]
    exact hs
  have hlim := tendsto_integral_manifold_gaussian_smul_polynomial g p 0
    (fun y => |χ y|) (fun _ _ => (1 : ℝ)) hχ.abs (HasCompactSupport.of_compactSpace _)
    (by rw [hχp, abs_one]) hsupp (fun _ _ => continuous_const)
  filter_upwards [hlim.eventually (ge_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
    self_mem_nhdsWithin] with s hs2 hs0
  refine le_trans (le_of_eq ?_) hs2
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, smul_eq_mul,
      mul_one]
    rw [abs_mul, abs_of_nonneg
      (DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel_nonneg hs0 _)]

/-- The cut-off radial Gaussian column is a family of global smooth two-forms,
given by the explicit formula at every time. Its fibrewise L¹ norm is bounded
for small positive times, and its pairing with a fixed positive-time row of the
heat kernel converges to the actual heat-kernel column at the centre. -/
theorem exists_radial_gaussian_column_weak_limit_and_integral_bound3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (p : M) (N : ℕ) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ (framedExpDiffeo g p).target ∧
      ∀ (χ : M → ℝ), ContMDiff I 𝓘(ℝ,ℝ) ∞ χ → χ p = 1 → tsupport χ ⊆ U →
      ∀ a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ, ∃ P : ℝ → DifferentialForm I M 2,
        (∀ (s : ℝ) (y : M), P s y =
          (χ y ^ 2 * DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel s
            (-((framedExpDiffeo g p).symm y))) •
            ∑ j ∈ Finset.range (N+1), s^j • radialHeatCoefficientSection g p j a y) ∧
        (∃ B : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          ∫ y, Real.sqrt ((twoFormMetricData g y).inner (P ε y) (P ε y))
            ∂riemannianVolumeMeasure (I := I) (M := M) g ≤ B) ∧
        ∀ (t : ℝ) (ht : 0 < t) (x : M),
          Tendsto (fun ε => ∫ y, twoFormHeatKernel3 g o t ht x y (P ε y)
            ∂riemannianVolumeMeasure (I := I) (M := M) g)
            (𝓝[>] 0) (𝓝 (twoFormHeatKernel3 g o t ht x p a)) := by
  obtain ⟨UA, hUA, hpUA, hUAt, hA⟩ :=
    exists_tendsto_integral_twoFormHeatKernel_radial_gaussian3 g o p N
  obtain ⟨V, hV, hpV, hVcoef⟩ := column_finite_radial_smooth_domain_RadialGaussianColumnInitialLimit g p N
  obtain ⟨W, hW, hpW, hΨ⟩ := column_framed_symm_smooth_RadialGaussianColumnInitialLimit g p
  refine ⟨UA ∩ (V ∩ W), hUA.inter (hV.inter hW), ⟨hpUA, hpV, hpW⟩,
    inter_subset_left.trans hUAt, fun χ hχ hχp hs a => ?_⟩
  have hsA : tsupport χ ⊆ UA := hs.trans inter_subset_left
  have hsV : tsupport χ ⊆ V := hs.trans (inter_subset_right.trans inter_subset_left)
  have hsW : tsupport χ ⊆ W := hs.trans (inter_subset_right.trans inter_subset_right)
  obtain ⟨α, hα⟩ := column_exists_cutoff_forms_RadialGaussianColumnInitialLimit g p N hV hVcoef χ hχ hsV a
  let G : ℝ → M → ℝ := fun s y => χ y *
    DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel s
      (-((framedExpDiffeo g p).symm y))
  have hG : ∀ s, ContMDiff I 𝓘(ℝ,ℝ) ∞ (G s) := fun s =>
    column_smooth_cutoff_gaussian_RadialGaussianColumnInitialLimit g p hW hΨ χ hχ hsW s
  obtain ⟨P, hP⟩ := column_exists_form_RadialGaussianColumnInitialLimit N α G hG
  have hform (s : ℝ) (y : M) : P s y =
      (χ y ^ 2 * DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel s
        (-((framedExpDiffeo g p).symm y))) •
        ∑ j ∈ Finset.range (N+1), s^j • radialHeatCoefficientSection g p j a y := by
    rw [hP s y]
    simp only [G, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hα j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) y]
    simp only [smul_smul]
    congr 1
    ring
  refine ⟨P, hform, ?_, fun t ht x => ?_⟩
  · obtain ⟨B, hB0, hB⟩ := column_pointwise_bound_RadialGaussianColumnInitialLimit g N α
    refine ⟨B * 2, ?_⟩
    filter_upwards [column_eventually_gaussian_mass_le_RadialGaussianColumnInitialLimit g p χ hχ.continuous hχp
      (hsA.trans hUAt), Ioc_mem_nhdsGT zero_lt_one] with s hmass hs01
    have hGint : Integrable (fun y => |G s y|)
        (riemannianVolumeMeasure (I := I) (M := M) g) := by
      let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
      simpa using (hG s).continuous.abs.continuousOn.integrableOn_compact isCompact_univ
    have hpt (y : M) : Real.sqrt ((twoFormMetricData g y).inner (P s y) (P s y)) ≤
        B * |G s y| := by
      have h := hB s hs01.1.le hs01.2 (G s y) y
      rw [← hP s y] at h
      exact h
    calc
      ∫ y, Real.sqrt ((twoFormMetricData g y).inner (P s y) (P s y))
          ∂riemannianVolumeMeasure (I := I) (M := M) g ≤
          ∫ y, B * |G s y| ∂riemannianVolumeMeasure (I := I) (M := M) g :=
        integral_mono (column_integrable_fiberNorm_RadialGaussianColumnInitialLimit g (P s)) (hGint.const_mul B) hpt
      _ = B * ∫ y, |G s y| ∂riemannianVolumeMeasure (I := I) (M := M) g :=
        integral_const_mul _ _
      _ ≤ B * 2 := mul_le_mul_of_nonneg_left hmass hB0
  · exact (hA χ hχ hχp hsA t ht x a).congr fun s => integral_congr_ae
      (Filter.Eventually.of_forall fun y =>
        congrArg (twoFormHeatKernel3 g o t ht x y) (hform s y).symm)

/-- The cut-off radial Gaussian column is a family of global smooth two-forms,
and its heat flow at the moving time `t - ε` converges at every point to the
actual heat-kernel column at the centre. -/
theorem exists_radial_gaussian_column_shifted_initial_limit3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (p : M) (N : ℕ) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ (framedExpDiffeo g p).target ∧
      ∀ (χ : M → ℝ), ContMDiff I 𝓘(ℝ,ℝ) ∞ χ → χ p = 1 → tsupport χ ⊆ U →
      ∀ a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ, ∃ P : ℝ → DifferentialForm I M 2,
        (∀ s : ℝ, 0 < s → ∀ y : M, P s y =
          (χ y ^ 2 * DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel s
            (-((framedExpDiffeo g p).symm y))) •
            ∑ j ∈ Finset.range (N+1), s^j • radialHeatCoefficientSection g p j a y) ∧
        ∀ (t : ℝ) (ht : 0 < t) (x : M),
          Tendsto (fun ε => if h : 0 < t - ε then
              smoothTwoFormHeatSemigroup3 g o (t - ε) h (smoothFormToAlternatingL2 g 2 (P ε)) x
              else 0) (𝓝[>] 0) (𝓝 (twoFormHeatKernel3 g o t ht x p a)) := by
  obtain ⟨U, hU, hpU, hUt, h⟩ :=
    exists_radial_gaussian_column_weak_limit_and_integral_bound3 g o p N
  refine ⟨U, hU, hpU, hUt, fun χ hχ hχp hs a => ?_⟩
  obtain ⟨P, hform, hL1, hweak⟩ := h χ hχ hχp hs a
  exact ⟨P, fun s _ y => hform s y, fun t ht x =>
    tendsto_twoFormHeat_shifted_column3 g o P p a t ht x (hweak t ht x) hL1⟩

end Analysis

end PortRadialGaussianColumnInitialLimit

end IndexTheory
