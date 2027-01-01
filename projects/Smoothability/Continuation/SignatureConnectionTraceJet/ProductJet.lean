import Continuation.SignatureScalarProduct.HessianProduct
import Continuation.SignatureAlternatingHessian.All
import Continuation.SignatureStarEndomorphism.All

/-! # Curvature products in the actual radial two-form connection jet -/
noncomputable section
open Bundle Manifold Filter DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace CovariantDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x
private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
private theorem product_scalar_deriv_congr {f h : M → ℝ} {p : M}
    (heq : f =ᶠ[𝓝 p] h) : mvfderiv I f p = mvfderiv I h p := by
  unfold mvfderiv
  rw [heq.mfderiv_eq, heq.eq_of_nhds]
  rfl

private theorem twoForm_zero_left {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (v : V) : a ![0, v] = 0 :=
  a.map_coord_zero 0 rfl

omit [T2Space M] in
private theorem multilinear_eval_contMDiff {k : ℕ} {n : ℕ∞ω}
    {A : ∀ y : M, Bundle.continuousMultilinearMap ℝ k E (TangentSpace I) y}
    {W : Fin k → ∀ y : M, TangentSpace I y} {p : M}
    (hA : ContMDiffAt I (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ)) n
      (fun y => (⟨y, A y⟩ : TotalSpace (ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ)
        (Bundle.continuousMultilinearMap ℝ k E (TangentSpace I)))) p)
    (hW : ∀ i, ContMDiffAt I I.tangent n (T% (W i)) p) :
    ContMDiffAt I 𝓘(ℝ, ℝ) n (fun y => A y (fun i => W i y)) p := by
  induction k with
  | zero =>
    have h := (contMDiffAt_multilinear_bundle_zero.mp hA).2
    convert h using 1
    funext y
    congr 1
    exact Subsingleton.elim _ _
  | succ k ih =>
    have h := ih (hA.multilinear_bundle_curry_left.clm_bundle_apply (hW 0))
      (fun i => hW i.succ)
    convert h using 1
    funext y
    change A y (fun i => W i y) = A y (Fin.cons (W 0 y) (fun i => W i.succ y))
    exact congrArg (A y) (Fin.cons_self_tail (fun i => W i y)).symm

omit [T2Space M] in
private theorem twoForm_eval_contMDiff {n : ℕ∞ω}
    {a : ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ}
    {q r : ∀ y : M, TangentSpace I y} {p : M}
    (ha : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) n
      (fun y => (⟨y, a y⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) p)
    (hq : ContMDiffAt I I.tangent n (T% q) p)
    (hr : ContMDiffAt I I.tangent n (T% r) p) :
    ContMDiffAt I 𝓘(ℝ, ℝ) n (fun y => a y ![q y, r y]) p := by
  have h := multilinear_eval_contMDiff ha.alternating_bundle_toMultilinear
    (W := ![q, r]) (by intro j; fin_cases j <;> assumption)
  convert h using 1
  funext y
  change a y ![q y, r y] = a y (fun j => ![q, r] j y)
  congr 1
  funext j
  fin_cases j <;> rfl

private theorem twoForm_eval_mvfderiv
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {a : ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ}
    {q r : ∀ y : M, TangentSpace I y} {p : M}
    (ha : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y => (⟨y, a y⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) p)
    (hq : MDifferentiableAt I I.tangent (T% q) p)
    (hr : MDifferentiableAt I I.tangent (T% r) p) (X : TangentSpace I p) :
    mvfderiv I (fun y => a y ![q y, r y]) p X =
      cov.alternating 2 a p X ![q p, r p] +
      a p ![cov q p X, r p] + a p ![q p, cov r p X] := by
  have h := cov.alternating_apply_of_mdifferentiableAt 2 ![q, r] ha
    (by intro j; fin_cases j <;> assumption) X
  have hv : (fun j => ![q, r] j p) = ![q p, r p] := by
    funext j
    fin_cases j <;> rfl
  have hf : (fun y => a y (fun j => ![q, r] j y)) = (fun y => a y ![q y, r y]) := by
    funext y
    congr 1
    funext j
    fin_cases j <;> rfl
  have h0 : Function.update ![q p, r p] (0 : Fin 2) (cov q p X) = ![cov q p X, r p] := by
    funext j
    fin_cases j <;> simp
  have h1 : Function.update ![q p, r p] (1 : Fin 2) (cov r p X) = ![q p, cov r p X] := by
    funext j
    fin_cases j <;> simp
  rw [hv, hf, Fin.sum_univ_two] at h
  change cov.alternating 2 a p X ![q p, r p] =
    mvfderiv I (fun y => a y ![q y, r y]) p X -
      (a p (Function.update ![q p, r p] 0 (cov q p X)) +
        a p (Function.update ![q p, r p] 1 (cov r p X))) at h
  rw [h0, h1] at h
  linarith

/-- If a two-form and its first test vector vanish at a point, only the two
mixed first derivatives survive in the Hessian of their evaluation. -/
private theorem hessian_twoForm_apply_of_zero
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [hc : ContMDiffCovariantDerivative cov ∞]
    {a : ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ}
    {q r : ∀ y : M, TangentSpace I y} {p : M}
    (ha : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) 2
      (fun y => (⟨y, a y⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) p)
    (hq : ContMDiffAt I I.tangent 2 (T% q) p)
    (hr : ContMDiffAt I I.tangent 2 (T% r) p)
    (ha0 : a p = 0) (hq0 : q p = 0) (X Y : TangentSpace I p) :
    (trivial I M ℝ).hessian cov (fun y => a y ![q y, r y]) p X Y =
      cov.alternating 2 a p X ![cov q p Y, r p] +
        cov.alternating 2 a p Y ![cov q p X, r p] := by
  let D := cov.alternating 2
  let f := fun y => a y ![q y, r y]
  have hf := twoForm_eval_contMDiff ha hq hr
  have ham := ha.mdifferentiableAt (by norm_num)
  have hqm := hq.mdifferentiableAt (by norm_num)
  have hrm := hr.mdifferentiableAt (by norm_num)
  have hdf0 (V : TangentSpace I p) : mvfderiv I f p V = 0 := by
    rw [twoForm_eval_mvfderiv cov ham hqm hrm]
    simp only [hq0, ha0, twoForm_zero_left, ContinuousAlternatingMap.coe_zero,
      Pi.zero_apply, add_zero]
  obtain ⟨Z, hZ⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) p Y
  let A := fun y => D a y (Z y)
  let Q := fun y => cov q y (Z y)
  let R := fun y => cov r y (Z y)
  have hA : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) 1
      (fun y => (⟨y, A y⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) p :=
    ((inferInstance : ContMDiffCovariantDerivative D ∞).contMDiffAt
      (m := 1) ha (by norm_num)).clm_bundle_apply (Z.contMDiff.of_le (by simp) p)
  have hQ : ContMDiffAt I I.tangent 1 (T% Q) p :=
    (hc.contMDiffAt (m := 1) hq (by norm_num)).clm_bundle_apply (Z.contMDiff.of_le (by simp) p)
  have hR : ContMDiffAt I I.tangent 1 (T% R) p :=
    (hc.contMDiffAt (m := 1) hr (by norm_num)).clm_bundle_apply (Z.contMDiff.of_le (by simp) p)
  let F := fun y => A y ![q y, r y]
  let G := fun y => a y ![Q y, r y]
  let H := fun y => a y ![q y, R y]
  have hF := (twoForm_eval_contMDiff hA (hq.of_le (by norm_num)) (hr.of_le (by
    norm_num))).mdifferentiableAt (by simp)
  have hG := (twoForm_eval_contMDiff (ha.of_le (by norm_num)) hQ (hr.of_le (by
    norm_num))).mdifferentiableAt (by simp)
  have hH := (twoForm_eval_contMDiff (ha.of_le (by norm_num)) (hq.of_le (by norm_num))
    hR).mdifferentiableAt (by simp)
  have heq : (fun y => mvfderiv I f y (Z y)) =ᶠ[𝓝 p] fun y => F y + G y + H y := by
    have han := ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      (ha.of_le (by norm_num))).mono (fun _ h => h.mdifferentiableAt (by simp))
    have hqn := ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      (hq.of_le (by norm_num))).mono (fun _ h => h.mdifferentiableAt (by simp))
    have hrn := ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      (hr.of_le (by norm_num))).mono (fun _ h => h.mdifferentiableAt (by simp))
    filter_upwards [han, hqn, hrn] with y hay hqy hry
    exact twoForm_eval_mvfderiv cov hay hqy hry (Z y)
  have hdF : mvfderiv I F p X = D a p (Z p) ![cov q p X, r p] := by
    rw [twoForm_eval_mvfderiv cov (hA.mdifferentiableAt (by simp)) hqm hrm]
    simp only [hq0, twoForm_zero_left, zero_add, add_zero]
    rfl
  have hdG : mvfderiv I G p X = D a p X ![cov q p (Z p), r p] := by
    rw [twoForm_eval_mvfderiv cov ham (hQ.mdifferentiableAt (by simp)) hrm]
    simp only [ha0, ContinuousAlternatingMap.coe_zero, Pi.zero_apply, add_zero]
    rfl
  have hdH : mvfderiv I H p X = 0 := by
    rw [twoForm_eval_mvfderiv cov ham hqm (hR.mdifferentiableAt (by simp))]
    simp only [hq0, ha0, twoForm_zero_left, ContinuousAlternatingMap.coe_zero,
      Pi.zero_apply, add_zero]
  have hfS : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) 2 (T% f) p :=
    (contMDiffAt_section (F := ℝ) (E := Trivial M ℝ) p).mpr hf
  rw [← hZ, (trivial I M ℝ).hessian_apply_of_contMDiffAt inferInstance cov hfS
    Z.mdifferentiableAt X]
  change mvfderiv I (fun y => mvfderiv I f y (Z y)) p X -
    mvfderiv I f p (cov Z p X) = _
  rw [hdf0, sub_zero, product_scalar_deriv_congr heq]
  have hadd := congrArg (fun L : TangentSpace I p →L[ℝ] ℝ => L X)
    (mvfderiv_add (I := I) (g := fun y => F y + G y) (g' := H) (hF.add hG) hH)
  have hadd' := congrArg (fun L : TangentSpace I p →L[ℝ] ℝ => L X)
    (mvfderiv_add (I := I) (g := F) (g' := G) hF hG)
  change mvfderiv I (fun y => F y + G y + H y) p X =
    mvfderiv I (fun y => F y + G y) p X + mvfderiv I H p X at hadd
  change mvfderiv I (fun y => F y + G y) p X = mvfderiv I F p X + mvfderiv I G p X at hadd'
  rw [hadd, hadd', hdF, hdG, hdH]
  change D a p (Z p) ![cov q p X, r p] + D a p X ![cov q p (Z p), r p] + 0 =
    D a p X ![cov q p (Z p), r p] + D a p (Z p) ![cov q p X, r p]
  ring

end CovariantDerivative

open Set DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Variation DifferentialGeometry.HomConnectionGen
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x
private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

private theorem product_radial_smooth (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) :
    ContMDiffAt I I.tangent ∞ (T% (radialTransportSection g p v)) p := by
  obtain ⟨U, hU, _, hs⟩ := radialTransportSection_contMDiffOn g p v
  exact hs.contMDiffAt hU

private theorem product_radial_center (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) : radialTransportSection g p v p = v :=
  radialTransportSection_center g p v

omit [I.Boundaryless] in
private theorem star_nabla_local
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {a : ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ} {y : M}
    (ha : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) (fun z => (⟨z, a z⟩ : TotalSpace
      (E [⋀^Fin 2]→L[ℝ] ℝ)
      (fun z : M => TangentSpace I z [⋀^Fin 2]→L[ℝ] ℝ))) y)
    (X : TangentSpace I y) :
    (LeviCivita g).alternating 2 (fun z => metricHodgeStarTwoFormEndomorphism g o z (a z)) y X =
      metricHodgeStarTwoFormEndomorphism g o y ((LeviCivita g).alternating 2 a y X) := by
  let D := (LeviCivita g).alternating 2
  let S := metricHodgeStarTwoFormEndomorphism g o
  obtain ⟨Z, hZ⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) y X
  have h := homBundleCovariantDerivativeGen_apply_of_mdifferentiableAt I M
    (E [⋀^Fin 2]→L[ℝ] ℝ) (fun z : M => TangentSpace I z [⋀^Fin 2]→L[ℝ] ℝ)
    (E [⋀^Fin 2]→L[ℝ] ℝ) (fun z : M => TangentSpace I z [⋀^Fin 2]→L[ℝ] ℝ)
    D D S S.mdifferentiableAt Z.mdifferentiableAt ha
  rw [hZ, metricHodgeStarTwoFormEndomorphism_covariantDerivative] at h
  exact sub_eq_zero.mp h.symm

/-- The second scalar jet of the retained radial connection product is the
polarized curvature product. Each first radial jet contributes one half. -/
theorem metricHodgeStar_radialTwoFormConnectionProduct_hessian_center
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (p : M)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (u v w X Y : TangentSpace I p) :
    (CovariantDerivative.trivial I M ℝ).hessian (LeviCivita g)
      (fun y => metricHodgeStarTwoFormEndomorphism g o y
        ((LeviCivita g).alternating 2 (radialTransportAlternatingSection g p a) y
          (radialTransportSection g p w y))
        ![LeviCivita g (radialTransportSection g p u) y
            (radialTransportSection g p w y), radialTransportSection g p v y]) p X Y =
      (1 / 4 : ℝ) *
        (metricHodgeStarTwoFormEndomorphism g o p
          (riemannOp ((LeviCivita g).alternating 2) p X w a)
          ![riemannOp (LeviCivita g) p Y w u, v] +
        metricHodgeStarTwoFormEndomorphism g o p
          (riemannOp ((LeviCivita g).alternating 2) p Y w a)
          ![riemannOp (LeviCivita g) p X w u, v]) := by
  let cov := LeviCivita g
  let D := cov.alternating 2
  let S := metricHodgeStarTwoFormEndomorphism g o
  let α := radialTransportAlternatingSection g p a
  let W := radialTransportSection g p w
  let U := radialTransportSection g p u
  let V := radialTransportSection g p v
  let A := fun y => D α y (W y)
  let β := fun y => S y (A y)
  let Q := fun y => cov U y (W y)
  have hα := radialTransportAlternatingSection_contMDiffAt g p a
  have hW := product_radial_smooth g p w
  have hU := product_radial_smooth g p u
  have hV := product_radial_smooth g p v
  have hWp : W p = w := product_radial_center g p w
  have hA : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) 2
      (fun y => (⟨y, A y⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) p :=
    ((inferInstance : CovariantDerivative.ContMDiffCovariantDerivative D ∞).contMDiffAt
      (m := 2) (hα.of_le (show (3 : WithTop ℕ∞) ≤ ∞ by simp)) (by norm_num)).clm_bundle_apply
        (hW.of_le (by simp))
  have hβ : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) 2
      (fun y => (⟨y, β y⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) p :=
    (S.contMDiff.contMDiffAt.of_le (by simp)).clm_bundle_apply hA
  have hQ : ContMDiffAt I I.tangent 2 (T% Q) p :=
    ((inferInstance : CovariantDerivative.ContMDiffCovariantDerivative cov ∞).contMDiffAt
      (m := 2) (hU.of_le (show (3 : WithTop ℕ∞) ≤ ∞ by simp)) (by norm_num)).clm_bundle_apply
        (hW.of_le (by simp))
  have hβ0 : β p = 0 := by
    dsimp only [β, A, D, cov, α]
    rw [radialTransportAlternatingSection_nabla_center_zero, map_zero]
  have hQ0 : Q p = 0 :=
    radialTransportSection_nabla_center_zero g p u (W p) (hU.mdifferentiableAt (by simp))
  have hDA (Z : TangentSpace I p) : D A p Z =
      (1 / 2 : ℝ) • riemannOp D p Z w a := by
    have hh := D.hessian_apply_of_contMDiffAt inferInstance cov
      (hα.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp))
      (hW.mdifferentiableAt (by simp)) Z
    change D.hessian cov α p Z (W p) = D A p Z - D α p (cov W p Z) at hh
    rw [radialTransportAlternatingSection_nabla_center_zero, sub_zero,
      hWp, radialTransportAlternatingSection_hessian_center_eq_half_curvature] at hh
    exact hh.symm
  have hDβ (Z : TangentSpace I p) : D β p Z =
      (1 / 2 : ℝ) • S p (riemannOp D p Z w a) := by
    rw [star_nabla_local g o (hA.mdifferentiableAt (by norm_num)), hDA, map_smul]
  have hDQ (Z : TangentSpace I p) : cov Q p Z =
      (1 / 2 : ℝ) • riemannOp cov p Z w u := by
    have hh := cov.hessian_apply_of_contMDiffAt inferInstance cov
      (hU.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp))
      (hW.mdifferentiableAt (by simp)) Z
    change cov.hessian cov U p Z (W p) = cov Q p Z - cov U p (cov W p Z) at hh
    rw [radialTransportSection_nabla_center_zero g p u _ (hU.mdifferentiableAt (by simp)),
      sub_zero, hWp, radialTransportSection_hessian_center_eq_half_curvature] at hh
    exact hh.symm
  have hh := CovariantDerivative.hessian_twoForm_apply_of_zero cov hβ hQ
    (hV.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)) hβ0 hQ0 X Y
  change (CovariantDerivative.trivial I M ℝ).hessian cov
    (fun y => β y ![Q y, V y]) p X Y = _
  rw [hh, hDβ, hDβ, hDQ, hDQ, product_radial_center]
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have hslot (b : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (z : TangentSpace I p) :
      b ![(1 / 2 : ℝ) • z, v] = (1 / 2 : ℝ) * b ![z, v] := by
    have h := b.map_update_smul ![z, v] 0 (1 / 2 : ℝ) z
    have hu (z' : TangentSpace I p) : Function.update ![z, v] (0 : Fin 2) z' = ![z', v] := by
      funext j
      fin_cases j <;> simp
    rw [hu, hu] at h
    exact h
  rw [hslot, hslot]
  ring

end IndexTheory
