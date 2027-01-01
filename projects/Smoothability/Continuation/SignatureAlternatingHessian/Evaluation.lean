import Continuation.SignatureRadialAlternating.All
import Continuation.SignatureRadialHessian.All

/-! Second jet of the original radial alternating section in its original slots. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x
private local instance (x : M) : FiniteDimensional ℝ (TangentSpace I x) :=
  inferInstanceAs (FiniteDimensional ℝ E)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (k : ℕ) : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
private theorem scalar_deriv_congr {f h : M → ℝ} {p : M}
    (heq : f =ᶠ[𝓝 p] h) : mvfderiv I f p = mvfderiv I h p := by
  unfold mvfderiv
  rw [heq.mfderiv_eq, heq.eq_of_nhds]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
private theorem scalar_sum_deriv {ι : Type*} [Fintype ι] (f : ι → M → ℝ)
    {p : M} (hf : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℝ) (f i) p) (X : TangentSpace I p) :
    mvfderiv I (fun y => ∑ i, f i y) p X = ∑ i, mvfderiv I (f i) p X := by
  have h := (HasMFDerivAt.sum (t := Finset.univ)
    (f' := fun i => mvfderiv I (f i) p)
    (fun i _ => (hf i).hasMFDerivAt)).mfderiv
  have hfun : (fun y => ∑ i, f i y) = ∑ i, f i := by
    funext y
    exact (Finset.sum_apply y Finset.univ f).symm
  rw [hfun]
  have hh : mvfderiv I (∑ i, f i) p = ∑ i, mvfderiv I (f i) p := h
  rw [hh]
  exact _root_.sum_apply Finset.univ (fun i => mvfderiv I (f i) p) X

omit [T2Space M] [I.Boundaryless] in
private theorem multilinear_eval_mdiff {k : ℕ}
    {A : ∀ y : M, Bundle.continuousMultilinearMap ℝ k E (TangentSpace I) y}
    {W : Fin k → ∀ y : M, TangentSpace I y} {p : M}
    (hA : MDifferentiableAt I (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ))
      (fun y => (⟨y, A y⟩ : TotalSpace (ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ)
        (Bundle.continuousMultilinearMap ℝ k E (TangentSpace I)))) p)
    (hW : ∀ i, MDifferentiableAt I I.tangent (T% (W i)) p) :
    MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => A y (fun i => W i y)) p := by
  induction k with
  | zero =>
    have h := (mdifferentiableAt_multilinear_bundle_zero.mp hA).2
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

private theorem radial_second (g : SmoothRiemannianMetric I M) (p : M)
    (v X : TangentSpace I p)
    (Y : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    (LeviCivita g) (fun y => (LeviCivita g) (radialTransportSection g p v) y (Y y)) p X =
      (1 / 2 : ℝ) • riemannOp (LeviCivita g) p X (Y p) v := by
  have hs := radialTransportSection_contMDiffAt_center g p v
  have hh := (LeviCivita g).hessian_apply_of_contMDiffAt inferInstance (LeviCivita g)
    (hs.of_le (by simp)) Y.mdifferentiableAt X
  rw [radialTransportSection_leviCivita_center g p v _,
    sub_zero] at hh
  exact hh.symm.trans (radialTransportSection_hessian_center_eq_half_curvature g p v X (Y p))

private theorem radial_hessian_eval (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) (X : TangentSpace I p)
    (Y : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (v : Fin k → TangentSpace I p) :
    ((LeviCivita g).alternating k).hessian (LeviCivita g)
      (radialTransportAlternatingSection g p a) p X (Y p) v =
      - ∑ i, a (Function.update v i ((1 / 2 : ℝ) • riemannOp (LeviCivita g) p X (Y p) (v i))) := by
  classical
  let D := (LeviCivita g).alternating k
  let A := radialTransportAlternatingSection g p a
  let W := fun i => radialTransportSection g p (v i)
  let Z := fun i y => (LeviCivita g) (W i) y (Y y)
  let f := fun i y => A y (Function.update (fun j => W j y) i (Z i y))
  have hA := radialTransportAlternatingSection_contMDiffAt g p a
  have hW (i : Fin k) := radialTransportSection_contMDiffAt_center g p (v i)
  have hWzero (i : Fin k) (U : TangentSpace I p) : (LeviCivita g) (W i) p U = 0 :=
    radialTransportSection_leviCivita_center g p (v i) U
  have hWval (i : Fin k) : W i p = v i := radialTransportSection_center g p (v i)
  have hZ (i : Fin k) : MDifferentiableAt I I.tangent (T% (Z i)) p :=
    (((inferInstance :
      CovariantDerivative.ContMDiffCovariantDerivative (LeviCivita g) ∞).contMDiffAt
      (m := 1) ((hW i).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp))
        (by norm_num)).mdifferentiableAt (by simp)).clm_bundle_apply
        Y.mdifferentiableAt
  have hV (i j : Fin k) : MDifferentiableAt I I.tangent
      (T% (Function.update W i (Z i) j)) p := by
    by_cases h : j = i
    · subst j; simpa only [Function.update_self] using hZ i
    · simpa only [Function.update_of_ne h] using (hW j).mdifferentiableAt (by simp)
  have hfun (i : Fin k) (y : M) :
      (fun j => Function.update W i (Z i) j y) = Function.update (fun j => W j y) i (Z i y) := by
    funext j
    by_cases h : j = i <;> simp [h]
  have hf (i : Fin k) : MDifferentiableAt I 𝓘(ℝ, ℝ) (f i) p := by
    simpa only [hfun, ContinuousAlternatingMap.coe_toContinuousMultilinearMap, A, f] using
      multilinear_eval_mdiff
      ((hA.mdifferentiableAt (by simp)).alternating_bundle_toMultilinear) (hV i)
  have hdf (i : Fin k) : mvfderiv I (f i) p X =
      a (Function.update v i ((1 / 2 : ℝ) • riemannOp (LeviCivita g) p X (Y p) (v i))) := by
    have hh := (LeviCivita g).alternating_apply_of_mdifferentiableAt k
      (Function.update W i (Z i)) (hA.mdifferentiableAt (by simp)) (hV i) X
    rw [radialTransportAlternatingSection_nabla_center_zero] at hh
    change (0 : ℝ) =
      mvfderiv I (fun y => A y (fun j => Function.update W i (Z i) j y)) p X - _ at hh
    simp only [hfun] at hh
    have heq : mvfderiv I (f i) p X =
        ∑ j, A p (Function.update (fun l => Function.update W i (Z i) l p) j
          ((LeviCivita g) (Function.update W i (Z i) j) p X)) := by
      simpa only [hfun, A, f] using sub_eq_zero.mp hh.symm
    rw [heq, Finset.sum_eq_single i]
    · simp only [Function.update_self, hfun, hWval, hWzero, Z, W,
        radial_second, Function.update_idem, radialTransportAlternatingSection_center, A]
    · intro j _ hji
      rw [Function.update_of_ne hji, hWzero]
      exact (A p).map_update_zero _ j
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hbeta : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ))
      (fun y => (⟨y, D A y (Y y)⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) p :=
    (((inferInstance : CovariantDerivative.ContMDiffCovariantDerivative D ∞).contMDiffAt
      (m := 1) (hA.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp))
        (by norm_num)).mdifferentiableAt (by simp)).clm_bundle_apply
        Y.mdifferentiableAt
  have heval : (fun y => A y (fun i => W i y)) =ᶠ[𝓝 p] fun _ => a v := by
    filter_upwards [(radialTransportSectionDomain_isOpen g p).mem_nhds
      (mem_radialTransportSectionDomain_self g p)] with y hy
    exact radialTransportAlternatingSection_apply_radial g p y a hy v
  have hAnear : ∀ᶠ y in 𝓝 p, MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ))
      (fun z => (⟨z, A z⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun z : M => TangentSpace I z [⋀^Fin k]→L[ℝ] ℝ))) y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp (hA.of_le (by simp))).mono
      (fun _ hy => hy.mdifferentiableAt (by simp))
  have hWnear : ∀ᶠ y in 𝓝 p, ∀ i, MDifferentiableAt I I.tangent (T% (W i)) y := by
    rw [Filter.eventually_all]
    intro i
    exact ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      ((hW i).of_le (by simp))).mono
      (fun _ hy => hy.mdifferentiableAt (by simp))
  have hbeval : (fun y => D A y (Y y) (fun i => W i y)) =ᶠ[𝓝 p] fun y => - ∑ i, f i y := by
    filter_upwards [hAnear, hWnear, heval.eventuallyEq_nhds] with y hay hwy hey
    have hh := (LeviCivita g).alternating_apply_of_mdifferentiableAt k W hay hwy (Y y)
    rw [scalar_deriv_congr hey, mvfderiv_const, zero_apply, zero_sub] at hh
    exact hh
  have hout := (LeviCivita g).alternating_apply_of_mdifferentiableAt k W hbeta
    (fun i => (hW i).mdifferentiableAt (by simp)) X
  simp only [hWval, hWzero, ContinuousAlternatingMap.map_update_zero,
    Finset.sum_const_zero, sub_zero] at hout
  rw [scalar_deriv_congr hbeval] at hout
  have hneg : mvfderiv I (fun y => - ∑ i, f i y) p X =
      - mvfderiv I (fun y => ∑ i, f i y) p X := by
    exact congrArg (fun L : TangentSpace I p →L[ℝ] ℝ => L X)
      (mvfderiv_neg (I := I) (g := fun y => ∑ i, f i y) (x := p))
  rw [hneg, scalar_sum_deriv f hf X] at hout
  rw [D.hessian_apply_of_contMDiffAt inferInstance (LeviCivita g)
    (hA.of_le (by simp)) Y.mdifferentiableAt X]
  simp only [radialTransportAlternatingSection_nabla_center_zero,
    sub_zero, D, A, hout, hdf]

/-- The actual radial alternating Hessian is the negative half-curvature action in every slot. -/
theorem radialTransportAlternatingSection_hessian_center_apply
    (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) (X Y : TangentSpace I p)
    (v : Fin k → TangentSpace I p) :
    ((LeviCivita g).alternating k).hessian (LeviCivita g)
      (radialTransportAlternatingSection g p a) p X Y v =
      - ∑ i, a (Function.update v i ((1 / 2 : ℝ) • riemannOp (LeviCivita g) p X Y (v i))) := by
  obtain ⟨B, hB⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) p Y
  rw [← hB]
  exact radial_hessian_eval g p a X B v

end DifferentialGeometry.Geometry.Riemannian.Variation
