/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedLowerBlockInvariant
import DifferentialGeometry.Geometry.Operator.Laplacian.Minimum
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity

/-! # Uniform derivatives of the regularized lower gap

The component-sum bound is independent of ε and remains valid when the lower
curvature eigenvalues coincide. It applies to the actual trace-free block.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix Filter
open scoped BigOperators ContDiff Topology Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy

/-- A regularized Euclidean length has uniformly bounded first derivative.
The component sum is an equivalent finite-dimensional norm. -/
theorem regularized_component_length_deriv_bound
    {ι : Type*} [Fintype ι] (C : ι → ℝ → ℝ) (D : ι → ℝ) (t ε : ℝ)
    (hε : 0 < ε) (hd : ∀ i, HasDerivAt (C i) (D i) t) :
    |deriv (fun s => Real.sqrt (2 * (∑ i, C i s ^ 2) + ε ^ 2)) t| ≤
      2 * ∑ i, |D i| := by
  classical
  let r := Real.sqrt (2 * (∑ i, C i t ^ 2) + ε ^ 2)
  have hsum : 0 ≤ ∑ i, C i t ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpos : 0 < 2 * (∑ i, C i t ^ 2) + ε ^ 2 := by positivity
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  have hrsq : r^2 = 2 * (∑ i, C i t ^ 2) + ε^2 := Real.sq_sqrt hpos.le
  have hcoord (i : ι) : |C i t| ≤ r := by
    have hi : C i t ^ 2 ≤ ∑ j, C j t ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (C j t)) (Finset.mem_univ i)
    have ha := sq_abs (C i t)
    nlinarith [abs_nonneg (C i t)]
  have hsumd : HasDerivAt (fun s => ∑ i, C i s ^ 2)
      (∑ i, 2 * C i t * D i) t := by
    apply HasDerivAt.fun_sum
    intro i _
    simpa using! (hd i).fun_pow 2
  have hder := ((hsumd.const_mul 2).add_const (ε^2)).sqrt hpos.ne'
  rw [hder.deriv]
  change |(2 * (∑ i, 2 * C i t * D i)) / (2*r)| ≤ _
  have heq : (2 * (∑ i, 2 * C i t * D i)) / (2*r) =
      2 * (∑ i, C i t * D i) / r := by
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    field_simp [hr.ne']
  rw [heq, abs_div, abs_mul, abs_of_pos hr]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply (div_le_iff₀ hr).mpr
  have hb : |∑ i, C i t * D i| ≤ r * ∑ i, |D i| := by
    calc
      _ ≤ ∑ i, |C i t * D i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, r * |D i| := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hcoord i) (abs_nonneg _)
      _ = _ := (Finset.mul_sum _ _ _).symm
  nlinarith

/-- Symmetry identifies trace-square with the sum of squared components. -/
theorem lowerBlockSquaredGap_eq_sum_sq {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : Aᵀ = A) :
    lowerBlockSquaredGap A =
      2 * ∑ p : Fin 3 × Fin 3, (traceFreeLowerBlock A p.1 p.2)^2 := by
  have hC := traceFreeLowerBlock_transpose hA
  unfold lowerBlockSquaredGap
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have he := congrFun (congrFun hC i) j
  change traceFreeLowerBlock A j i = traceFreeLowerBlock A i j at he
  rw [he]
  ring

/-- Uniform first derivative estimate for the actual projector-defined lower
block along any smooth symmetric matrix curve through the simple-top patch. -/
theorem regularizedLowerBlockGap_deriv_bound
    (A : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hs : ∀ s, (A s)ᵀ = A s) (hA : ContDiffAt ℝ ∞ A t)
    (hdom : A t ∈ simpleTopProjectionDomain) :
    |deriv (fun s => regularizedLowerBlockGap ε (A s)) t| ≤
      2 * ∑ p : Fin 3 × Fin 3,
        |deriv (fun s => traceFreeLowerBlock (A s) p.1 p.2) t| := by
  have hp : ContDiffAt ℝ ω topLineProjection (A t) := (interior_subset hdom).1
  have hOuter : ContDiffAt ℝ ∞ traceFreeLowerBlock (A t) :=
    (traceFreeLowerBlock_contDiffAt hp).of_le (by simp)
  have hblock : ContDiffAt ℝ ∞ (fun s => traceFreeLowerBlock (A s)) t :=
    ContDiffAt.comp (g := traceFreeLowerBlock) (f := A) t hOuter hA
  have hc (p : Fin 3 × Fin 3) :
      HasDerivAt (fun s => traceFreeLowerBlock (A s) p.1 p.2)
        (deriv (fun s => traceFreeLowerBlock (A s) p.1 p.2) t) t := by
    let entry : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun B => B p.1 p.2
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    exact (entry.contDiff.contDiffAt.comp t hblock).differentiableAt
      (by simp) |>.hasDerivAt
  have hb := regularized_component_length_deriv_bound (ι := Fin 3 × Fin 3)
    (fun p s => traceFreeLowerBlock (A s) p.1 p.2)
    (fun p => deriv (fun r => traceFreeLowerBlock (A r) p.1 p.2) t) t ε hε hc
  have heq : (fun s => Real.sqrt
      (2 * (∑ p : Fin 3 × Fin 3, (traceFreeLowerBlock (A s) p.1 p.2)^2) + ε^2)) =
      (fun s => regularizedLowerBlockGap ε (A s)) := by
    funext s
    unfold regularizedLowerBlockGap
    rw [lowerBlockSquaredGap_eq_sum_sq (hs s)]
  rw [heq] at hb
  exact hb

open DifferentialGeometry DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The genuine horizontal curvature lower block satisfies the ε-uniform
first derivative bound, also at a double lower eigenvalue. -/
theorem horizontal_regularized_lower_gap_deriv_bound
    (g : SmoothRiemannianMetric I M)
    (Y : Fin 3 → SmoothTangentField (I := I) (M := M))
    (c : ℝ → M) (t : ℝ) (hc : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ c t)
    {ε : ℝ} (hε : 0 < ε)
    (hdom : horizontalHodgeSectionalMatrix g Y (c t) ∈ simpleTopProjectionDomain) :
    |deriv (fun s => regularizedLowerBlockGap ε (horizontalHodgeSectionalMatrix g Y (c s))) t| ≤
      2 * ∑ p : Fin 3 × Fin 3,
        |deriv (fun s => traceFreeLowerBlock
          (horizontalHodgeSectionalMatrix g Y (c s)) p.1 p.2) t| := by
  have hentry (i j : Fin 3) : ContDiffAt ℝ ∞
      (fun s => horizontalHodgeSectionalMatrix g Y (c s) i j) t := by
    have h := tensor0SField_eval_smooth_slots_contMDiffAt (metricRm04 g)
      ![Y (horizontalHodgePair i).1, Y (horizontalHodgePair i).2,
        Y (horizontalHodgePair j).2, Y (horizontalHodgePair j).1] (c t)
    exact contMDiffAt_iff_contDiffAt.mp (h.comp t hc)
  let ofCoefficients : (Fin 3 → Fin 3 → ℝ) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.of
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hcoeff : ContDiffAt ℝ ∞
      (fun s i j => horizontalHodgeSectionalMatrix g Y (c s) i j) t :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr (hentry i)
  have hmatrix : ContDiffAt ℝ ∞
      (fun s => horizontalHodgeSectionalMatrix g Y (c s)) t :=
    ofCoefficients.contDiff.contDiffAt.comp t hcoeff
  apply regularizedLowerBlockGap_deriv_bound _ t hε _ hmatrix hdom
  intro s
  ext i j
  exact (pointwiseHorizontalHodgeMatrix_isHermitian g (c s)
    (fun a => Y a (c s))).apply i j

/-- Local manifold smoothness of the genuine regularized gap on the top patch. -/
theorem horizontal_regularized_lower_gap_contMDiffAt
    (g : SmoothRiemannianMetric I M)
    (Y : Fin 3 → SmoothTangentField (I := I) (M := M)) (x : M)
    {ε : ℝ} (hε : 0 < ε)
    (hdom : horizontalHodgeSectionalMatrix g Y x ∈ simpleTopProjectionDomain) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y => regularizedLowerBlockGap ε (horizontalHodgeSectionalMatrix g Y y)) x := by
  have hs : (horizontalHodgeSectionalMatrix g Y x)ᵀ =
      horizontalHodgeSectionalMatrix g Y x := by
    ext i j
    exact (pointwiseHorizontalHodgeMatrix_isHermitian g x (fun a => Y a x)).apply i j
  have hreg : ContDiffAt ℝ ∞ (regularizedLowerBlockGap ε)
      (horizontalHodgeSectionalMatrix g Y x) :=
    (regularizedLowerBlockGap_contDiffAt_of_mem_domain hε hs hdom).of_le (by simp)
  exact hreg.contMDiffAt.comp x (horizontalHodgeSectionalMatrix_contMDiffAt g Y x)

/-- A lower tie is a genuine minimum of the regularized geometric scalar. -/
theorem horizontal_regularized_lower_gap_isLocalMin_at_lower_tie
    (g : SmoothRiemannianMetric I M)
    (Y : Fin 3 → SmoothTangentField (I := I) (M := M)) (x : M)
    {ε w u : ℝ} (hε : 0 ≤ ε)
    (hdiag : horizontalHodgeSectionalMatrix g Y x = Matrix.diagonal ![w, u, u])
    (hu : u < w) :
    IsLocalMin (fun y => regularizedLowerBlockGap ε (horizontalHodgeSectionalMatrix g Y y)) x := by
  apply Filter.Eventually.of_forall
  intro y
  change regularizedLowerBlockGap ε (horizontalHodgeSectionalMatrix g Y x) ≤
    regularizedLowerBlockGap ε (horizontalHodgeSectionalMatrix g Y y)
  rw [horizontal_regularized_lower_gap_eq_at_lower_tie g Y x hε hdiag hu]
  apply epsilon_le_regularizedLowerBlockGap
  ext i j
  exact (pointwiseHorizontalHodgeMatrix_isHermitian g y (fun a => Y a y)).apply i j

/-- The genuine derivative at a lower tie exists and vanishes along every
smooth curve through the simple-top patch. -/
theorem horizontal_regularized_lower_gap_hasDerivAt_zero_at_lower_tie
    (g : SmoothRiemannianMetric I M)
    (Y : Fin 3 → SmoothTangentField (I := I) (M := M)) (c : ℝ → M) (t : ℝ)
    (hc : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ c t)
    {ε w u : ℝ} (hε : 0 < ε)
    (hdiag : horizontalHodgeSectionalMatrix g Y (c t) = Matrix.diagonal ![w, u, u])
    (hu : u < w)
    (hdom : horizontalHodgeSectionalMatrix g Y (c t) ∈ simpleTopProjectionDomain) :
    HasDerivAt (fun s => regularizedLowerBlockGap ε
      (horizontalHodgeSectionalMatrix g Y (c s))) 0 t := by
  have hmin : IsLocalMin (fun s => regularizedLowerBlockGap ε
      (horizontalHodgeSectionalMatrix g Y (c s))) t := by
    apply Filter.Eventually.of_forall
    intro s
    change regularizedLowerBlockGap ε (horizontalHodgeSectionalMatrix g Y (c t)) ≤
      regularizedLowerBlockGap ε (horizontalHodgeSectionalMatrix g Y (c s))
    rw [horizontal_regularized_lower_gap_eq_at_lower_tie g Y (c t) hε.le hdiag hu]
    apply epsilon_le_regularizedLowerBlockGap
    ext i j
    exact (pointwiseHorizontalHodgeMatrix_isHermitian g (c s)
      (fun a => Y a (c s))).apply i j
  have hd := ((horizontal_regularized_lower_gap_contDiffAt g Y c t hc hε hdom).differentiableAt
    (by simp)).hasDerivAt
  rw [hmin.deriv_eq_zero] at hd
  exact hd

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection

/-- At a genuine lower tie the drift vanishes and the Laplacian is nonnegative.
Thus the actual signed scalar operator is bounded by its zeroth-order term.
This is the tie comparison used after `eq:signed-eigen`. -/
theorem horizontal_regularized_lower_gap_Q_le_at_lower_tie [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (Y : Fin 3 → SmoothTangentField (I := I) (M := M)) (x : M)
    {ε w u : ℝ} (hε : 0 < ε)
    (hdiag : horizontalHodgeSectionalMatrix g Y x = Matrix.diagonal ![w, u, u])
    (hu : u < w)
    (hdom : horizontalHodgeSectionalMatrix g Y x ∈ simpleTopProjectionDomain) :
    let F := fun y => regularizedLowerBlockGap ε (horizontalHodgeSectionalMatrix g Y y)
    (1 - metricScalarAt g x) * F x -
      (laplacian (leviCivitaConnectionOfMetric g) g F x -
        g.inner x (gradientFun g f x) (gradientFun g F x)) ≤
      (1 - metricScalarAt g x) * ε := by
  intro F
  have hF : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ F x :=
    horizontal_regularized_lower_gap_contMDiffAt g Y x hε hdom
  have hmin : IsLocalMin F x :=
    horizontal_regularized_lower_gap_isLocalMin_at_lower_tie g Y x hε.le hdiag hu
  have hgrad := gradientFun_eq_zero_of_isLocalMin g hmin
    (hF.mdifferentiableAt (by simp))
  have hnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) F y := by
    have hmat : ContinuousAt (horizontalHodgeSectionalMatrix g Y) x :=
      (horizontalHodgeSectionalMatrix_contMDiffAt g Y x).continuousAt
    have hd : ∀ᶠ y in 𝓝 x, horizontalHodgeSectionalMatrix g Y y ∈
        simpleTopProjectionDomain :=
      hmat.tendsto.eventually
        (isOpen_interior.mem_nhds hdom)
    filter_upwards [hd] with y hy
    exact (horizontal_regularized_lower_gap_contMDiffAt g Y y hε hy).mdifferentiableAt
      (by simp)
  have hlap := laplacian_nonneg_at_spatial_min_of_metricCompatible
    (leviCivitaConnectionOfMetric g) g (leviCivitaConnectionOfMetric_isMetricCompatible g)
    hmin (hF.mdifferentiableAt (by simp)) hnear
    ((gradientFun_contMDiffAt g hF).mdifferentiableAt (by simp))
  have hvalue : F x = ε :=
    horizontal_regularized_lower_gap_eq_at_lower_tie g Y x hε.le hdiag hu
  rw [hgrad, hvalue]
  simp only [map_zero, sub_zero]
  linarith

/-- On a nonnegative scalar band with a uniform upper bound W for w, the tie
comparison has the manuscript form with an ε error independent of the tie.
Adding the nonnegative rotation term 2K only enlarges this upper bound. -/
theorem horizontal_regularized_lower_gap_Q_bound_at_lower_tie [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (Y : Fin 3 → SmoothTangentField (I := I) (M := M)) (x : M)
    {ε w u W : ℝ} (hε : 0 < ε)
    (hdiag : horizontalHodgeSectionalMatrix g Y x = Matrix.diagonal ![w, u, u])
    (hu : u < w) (hW : w ≤ W) (hS : 0 ≤ metricScalarAt g x)
    (hdom : horizontalHodgeSectionalMatrix g Y x ∈ simpleTopProjectionDomain) :
    let F := fun y => regularizedLowerBlockGap ε (horizontalHodgeSectionalMatrix g Y y)
    (1 - metricScalarAt g x) * F x -
      (laplacian (leviCivitaConnectionOfMetric g) g F x -
        g.inner x (gradientFun g f x) (gradientFun g F x)) ≤
      -4*w*F x + (1+4*W)*ε := by
  intro F
  have hq := horizontal_regularized_lower_gap_Q_le_at_lower_tie g f Y x hε hdiag hu hdom
  have hvalue : F x = ε :=
    horizontal_regularized_lower_gap_eq_at_lower_tie g Y x hε.le hdiag hu
  change (1 - metricScalarAt g x) * F x -
      (laplacian (leviCivitaConnectionOfMetric g) g F x -
        g.inner x (gradientFun g f x) (gradientFun g F x)) ≤
      (1 - metricScalarAt g x) * ε at hq
  apply hq.trans
  rw [hvalue]
  nlinarith [mul_nonneg hS hε.le, mul_nonneg (sub_nonneg.mpr hW) hε.le]

end RicciFlow.VolumeDichotomy
