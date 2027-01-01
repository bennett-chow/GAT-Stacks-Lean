import Continuation.SignatureScalarProduct.HessianProduct
import Continuation.SignatureAlternatingHessian.All
import Continuation.SignatureScalarHessian.Comparison

/-! # Alternating evaluation in an actual radial frame -/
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

private theorem twoForm_zero_right {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (v : V) : a ![v, 0] = 0 :=
  a.map_coord_zero 1 rfl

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


private theorem hessian_twoForm_apply_of_parallel_jets
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [hc : ContMDiffCovariantDerivative cov ∞]
    {a : ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ}
    {q r : ∀ y : M, TangentSpace I y} {p : M}
    (ha : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) 2
      (fun y => (⟨y, a y⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) p)
    (hq : ContMDiffAt I I.tangent 2 (T% q) p)
    (hr : ContMDiffAt I I.tangent 2 (T% r) p)
    (hq0 : ∀ V : TangentSpace I p, cov q p V = 0)
    (hr0 : ∀ V : TangentSpace I p, cov r p V = 0)
    (X : TangentSpace I p)
    (hq2 : cov.hessian cov q p X X = 0)
    (hr2 : cov.hessian cov r p X X = 0) :
    (trivial I M ℝ).hessian cov (fun y => a y ![q y, r y]) p X X =
      (cov.alternating 2).hessian cov a p X X ![q p, r p] := by
  let D := cov.alternating 2
  let f := fun y => a y ![q y, r y]
  have hf := twoForm_eval_contMDiff ha hq hr
  have ham := ha.mdifferentiableAt (by norm_num)
  have hqm := hq.mdifferentiableAt (by norm_num)
  have hrm := hr.mdifferentiableAt (by norm_num)
  have hdf (V : TangentSpace I p) : mvfderiv I f p V = D a p V ![q p, r p] := by
    rw [twoForm_eval_mvfderiv cov ham hqm hrm, hq0, hr0]
    simp only [twoForm_zero_left, twoForm_zero_right, add_zero, D]
  obtain ⟨Z, hZ⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) p X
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
  have hQ0 : Q p = 0 := hq0 (Z p)
  have hR0 : R p = 0 := hr0 (Z p)
  have hdQ : cov Q p X = 0 := by
    have h := cov.hessian_apply_of_contMDiffAt hc cov hq Z.mdifferentiableAt X
    rw [hZ, hq2, hq0, sub_zero] at h
    exact h.symm
  have hdR : cov R p X = 0 := by
    have h := cov.hessian_apply_of_contMDiffAt hc cov hr Z.mdifferentiableAt X
    rw [hZ, hr2, hr0, sub_zero] at h
    exact h.symm
  have hdF : mvfderiv I F p X = D A p X ![q p, r p] := by
    rw [twoForm_eval_mvfderiv cov (hA.mdifferentiableAt (by simp)) hqm hrm, hq0, hr0]
    simp only [twoForm_zero_left, twoForm_zero_right, add_zero, D]
  have hdG : mvfderiv I G p X = 0 := by
    rw [twoForm_eval_mvfderiv cov ham (hQ.mdifferentiableAt (by simp)) hrm, hQ0, hdQ, hr0]
    simp only [twoForm_zero_left, add_zero]
  have hdH : mvfderiv I H p X = 0 := by
    rw [twoForm_eval_mvfderiv cov ham hqm (hR.mdifferentiableAt (by simp)), hR0, hq0, hdR]
    simp only [twoForm_zero_right, add_zero]
  have hfS : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) 2 (T% f) p :=
    (contMDiffAt_section (F := ℝ) (E := Trivial M ℝ) p).mpr hf
  rw [← hZ, (trivial I M ℝ).hessian_apply_of_contMDiffAt inferInstance cov hfS
    Z.mdifferentiableAt (Z p),
    D.hessian_apply_of_contMDiffAt inferInstance cov ha Z.mdifferentiableAt (Z p)]
  change mvfderiv I (fun y => mvfderiv I f y (Z y)) p (Z p) -
    mvfderiv I f p (cov Z p (Z p)) =
    (D A p (Z p) - D a p (cov Z p (Z p))) ![q p, r p]
  rw [product_scalar_deriv_congr heq]
  have hadd := congrArg (fun L : TangentSpace I p →L[ℝ] ℝ => L X)
    (mvfderiv_add (I := I) (g := fun y => F y + G y) (g' := H) (hF.add hG) hH)
  have hadd' := congrArg (fun L : TangentSpace I p →L[ℝ] ℝ => L X)
    (mvfderiv_add (I := I) (g := F) (g' := G) hF hG)
  change mvfderiv I (fun y => F y + G y + H y) p X =
    mvfderiv I (fun y => F y + G y) p X + mvfderiv I H p X at hadd
  change mvfderiv I (fun y => F y + G y) p X = mvfderiv I F p X + mvfderiv I G p X at hadd'
  rw [hZ, hadd, hadd', hdF, hdG, hdH, hdf]
  simp only [add_zero, ContinuousAlternatingMap.sub_apply]

end CovariantDerivative

namespace DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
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

/-- At the center, evaluating a two-form on the actual radial frame identifies
its diagonal covariant Hessian with the scalar Hessian of its coefficients. -/
theorem alternating_hessian_apply_radial_center
    (g : SmoothRiemannianMetric I M) (p : M)
    {a : ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ}
    (ha : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) 2
      (fun y => (⟨y, a y⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) p)
    (u v X : TangentSpace I p) :
    ((LeviCivita g).alternating 2).hessian (LeviCivita g) a p X X ![u, v] =
      abstractHessian g (fun y => a y
        ![radialTransportSection g p u y, radialTransportSection g p v y]) p X X := by
  have hs (w : TangentSpace I p) :
      ContMDiffAt I I.tangent ∞ (T% (radialTransportSection g p w)) p := by
    obtain ⟨U, hU, _, hh⟩ := radialTransportSection_contMDiffOn g p w
    exact hh.contMDiffAt hU
  have hz (w V : TangentSpace I p) :
      LeviCivita g (radialTransportSection g p w) p V = 0 :=
    radialTransportSection_nabla_center_zero g p w V ((hs w).mdifferentiableAt (by simp))
  have h2 (w : TangentSpace I p) :
      (LeviCivita g).hessian (LeviCivita g) (radialTransportSection g p w) p X X = 0 := by
    rw [radialTransportSection_hessian_center_eq_half_curvature]
    have hh := riemannOp_swap (LeviCivita g) p X X w
    have hz : riemannOp (LeviCivita g) p X X w = 0 := by
      have ht : (2 : ℝ) • riemannOp (LeviCivita g) p X X w = 0 := by
        rw [two_smul]
        nth_rewrite 1 [hh]
        abel
      exact (smul_eq_zero.mp ht).resolve_left (by norm_num)
    rw [hz, smul_zero]
  have hc (w : TangentSpace I p) : radialTransportSection g p w p = w :=
    radialTransportSection_center g p w
  have h := CovariantDerivative.hessian_twoForm_apply_of_parallel_jets (LeviCivita g) ha
    ((hs u).of_le (by simp)) ((hs v).of_le (by simp)) (hz u) (hz v) X (h2 u) (h2 v)
  rw [hc, hc] at h
  have hf := CovariantDerivative.twoForm_eval_contMDiff ha ((hs u).of_le (by simp)) ((hs v).of_le
    (by simp))
  rw [CovariantDerivative.hessian_trivial_eq_cotangentCov (LeviCivita g) hf] at h
  exact h.symm

end DifferentialGeometry.Geometry.Riemannian.Variation
