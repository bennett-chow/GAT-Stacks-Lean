import IndexTheory.Connection.AlternatingCurvature
import IndexTheory.Connection.RadialConnectionJet
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Radial.TensorExtension
import DifferentialGeometry.Geometry.Connection.Hessian
import DifferentialGeometry.Bundle.FiberBundleHausdorff

/-! # Alternating forms in the canonical radial parallel frame -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (k : ℕ) : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- The alternating form obtained by the canonical radial transport inverse,
with the same zero extension as the tangent radial section. -/
def radialTransportAlternatingSection (g : SmoothRiemannianMetric I M) (p : M)
    {k : ℕ} (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) :
    ∀ y : M, TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ := by
  classical
  exact fun y => if h : y ∈ radialTransportSectionDomain g p then
    a.compContinuousLinearMap (radialTransportInverseAt g p y h) else 0

/-- The canonical radial form evaluated on radially transported slots. -/
theorem radialTransportAlternatingSection_apply_radial
    (g : SmoothRiemannianMetric I M) (p y : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ)
    (hy : y ∈ radialTransportSectionDomain g p) (v : Fin k → TangentSpace I p) :
    radialTransportAlternatingSection g p a y (fun i => radialTransportSection g p (v i) y) = a v := by
  simp only [radialTransportAlternatingSection, dite_eq_left hy,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  exact radialTransportInverseAt_left_inverse g p y hy (v i)

private theorem radial_center (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) : radialTransportSection g p v p = v :=
  radialTransportSection_center g p v (0 : TangentSpace I p)
    (by simpa only [norm_zero] using radialRadius_pos g p)

@[simp] theorem radialTransportAlternatingSection_center
    (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) :
    radialTransportAlternatingSection g p a p = a := by
  ext v
  simpa only [radial_center] using radialTransportAlternatingSection_apply_radial
    g p p a (mem_radialTransportSectionDomain_self g p) v

private theorem radial_smooth (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) :
    ContMDiffAt I I.tangent ∞ (T% (radialTransportSection g p v)) p := by
  obtain ⟨U, hU, _, hs⟩ := radialTransportSection_contMDiffOn g p v
  exact hs.contMDiffAt hU

/-- The zero extension of the canonical radial form is smooth near its center. -/
theorem radialTransportAlternatingSection_contMDiffAt
    (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun y => (⟨y, radialTransportAlternatingSection g p a y⟩ :
        TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
          (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) p := by
  let e := trivializationAt E (TangentSpace I) p
  have he : p ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) p
  let A : M → TangentSpace I p →L[ℝ] E := fun y =>
    (e.continuousLinearMapAt ℝ y).comp (radialTransportLinearMapAt g p y).toContinuousLinearMap
  have hA : ContMDiffAt I 𝓘(ℝ, TangentSpace I p →L[ℝ] E) ∞ A p := by
    apply contMDiffAt_clm_of_pointwise
    intro v
    have hv := (contMDiffAt_totalSpace.mp (radial_smooth g p v)).2
    apply hv.congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds he] with y hy
    exact e.continuousLinearMapAt_apply_of_mem ℝ hy (radialTransportSection g p v y)
  have hAp : A p = (e.continuousLinearEquivAt ℝ p he).toContinuousLinearMap := by
    ext v
    change e.continuousLinearMapAt ℝ p (radialTransportSection g p v p) = _
    rw [radial_center]
    exact congrArg (fun L : TangentSpace I p →L[ℝ] E => L v)
      (e.coe_continuousLinearEquivAt_eq' (R := ℝ) he).symm
  have hAi : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] TangentSpace I p) ∞
      (fun y => (A y).inverse) p := by
    have hi := contDiffAt_map_inverse (n := (∞ : WithTop ℕ∞))
      (e.continuousLinearEquivAt ℝ p he)
    rw [← hAp] at hi
    exact hi.comp_contMDiffAt hA
  have hcomp : ContMDiffAt I 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ) ∞
      (fun y => a.compContinuousLinearMap (A y).inverse) p :=
    (((ContinuousAlternatingMap.compContinuousLinearMapCLM_contMDiff_of_space_real
      (F₁ := E) (F₁' := TangentSpace I p) (F₂ := ℝ) (ι := Fin k)).of_le le_top).contMDiffAt.comp p hAi).clm_apply
        contMDiffAt_const
  rw [contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_id, hcomp.congr_of_eventuallyEq ?_⟩
  filter_upwards [e.open_baseSet.mem_nhds he,
    (radialTransportSectionDomain_isOpen g p).mem_nhds
      (mem_radialTransportSectionDomain_self g p)] with y hy hD
  let T : TangentSpace I p ≃L[ℝ] TangentSpace I y :=
    (LinearEquiv.ofBijective (radialTransportLinearMapAt g p y)
      ⟨radialTransportSection_injective g p y hD,
        radialTransportLinearMapAt_surjective g p y hD⟩).toContinuousLinearEquiv
  let C := T.trans (e.continuousLinearEquivAt ℝ y hy)
  have hAy : A y = C.toContinuousLinearMap := by
    exact (congrArg (fun L : TangentSpace I y →L[ℝ] E => L.comp T.toContinuousLinearMap)
      (e.coe_continuousLinearEquivAt_eq' (R := ℝ) hy)).symm
  rw [hAy, ContinuousLinearMap.inverse_equiv C]
  simp only [radialTransportAlternatingSection, dite_eq_left hD,
    FiberBundle.trivializationAt_continuousAlternatingMap_apply]
  ext v
  simp [ContinuousAlternatingMap.inCoordinates,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
    C, T, radialTransportInverseAt, e]
  congr 1
  funext i
  congr 1
  exact e.symmL_apply hy (v i)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
private theorem scalar_deriv_congr {f h : M → ℝ} {p : M}
    (heq : f =ᶠ[𝓝 p] h) : mvfderiv I f p = mvfderiv I h p := by
  unfold mvfderiv
  rw [heq.mfderiv_eq, heq.eq_of_nhds]
  rfl

/-- The canonical radial form has vanishing first covariant derivative at its center. -/
theorem radialTransportAlternatingSection_nabla_center_zero
    (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) (X : TangentSpace I p) :
    (LeviCivita g).alternating k (radialTransportAlternatingSection g p a) p X = 0 := by
  classical
  ext v
  have hs := radialTransportAlternatingSection_contMDiffAt g p a
  have heval : (fun y => radialTransportAlternatingSection g p a y
      (fun i => radialTransportSection g p (v i) y)) =ᶠ[𝓝 p] fun _ => a v := by
    filter_upwards [(radialTransportSectionDomain_isOpen g p).mem_nhds
      (mem_radialTransportSectionDomain_self g p)] with y hy
    exact radialTransportAlternatingSection_apply_radial g p y a hy v
  have hd := (LeviCivita g).alternating_apply_of_mdifferentiableAt k
    (fun i => radialTransportSection g p (v i)) (hs.mdifferentiableAt (by simp))
    (fun i => (radial_smooth g p (v i)).mdifferentiableAt (by simp)) X
  rw [scalar_deriv_congr heval, mvfderiv_const, zero_apply, zero_sub] at hd
  have hz (i : Fin k) : (LeviCivita g) (radialTransportSection g p (v i)) p X = 0 :=
    radialTransportSection_nabla_center_zero g p (v i) X
      ((radial_smooth g p (v i)).mdifferentiableAt (by simp))
  change ((LeviCivita g).alternating k (radialTransportAlternatingSection g p a) p X) v = 0
  simpa only [radial_center, hz, ContinuousAlternatingMap.map_update_zero,
    Finset.sum_const_zero, neg_zero] using hd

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
  have hs := radial_smooth g p v
  have hh := (LeviCivita g).hessian_apply_of_contMDiffAt inferInstance (LeviCivita g)
    (hs.of_le (by simp)) Y.mdifferentiableAt X
  rw [radialTransportSection_nabla_center_zero g p v _ (hs.mdifferentiableAt (by simp)),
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
  have hW (i : Fin k) := radial_smooth g p (v i)
  have hWzero (i : Fin k) (U : TangentSpace I p) : (LeviCivita g) (W i) p U = 0 :=
    radialTransportSection_nabla_center_zero g p (v i) U ((hW i).mdifferentiableAt (by simp))
  have hWval (i : Fin k) : W i p = v i := radial_center g p (v i)
  have hZ (i : Fin k) : MDifferentiableAt I I.tangent (T% (Z i)) p :=
    (((inferInstance : CovariantDerivative.ContMDiffCovariantDerivative (LeviCivita g) ∞).contMDiffAt
      (m := 1) ((hW i).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)) (by norm_num)).mdifferentiableAt (by simp)).clm_bundle_apply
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
    simpa only [hfun, ContinuousAlternatingMap.coe_toContinuousMultilinearMap, A, f] using multilinear_eval_mdiff
      ((hA.mdifferentiableAt (by simp)).alternating_bundle_toMultilinear) (hV i)
  have hdf (i : Fin k) : mvfderiv I (f i) p X =
      a (Function.update v i ((1 / 2 : ℝ) • riemannOp (LeviCivita g) p X (Y p) (v i))) := by
    have hh := (LeviCivita g).alternating_apply_of_mdifferentiableAt k
      (Function.update W i (Z i)) (hA.mdifferentiableAt (by simp)) (hV i) X
    rw [radialTransportAlternatingSection_nabla_center_zero] at hh
    change (0 : ℝ) = mvfderiv I (fun y => A y (fun j => Function.update W i (Z i) j y)) p X - _ at hh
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
      (m := 1) (hA.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)) (by norm_num)).mdifferentiableAt (by simp)).clm_bundle_apply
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
    exact ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp ((hW i).of_le (by simp))).mono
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
  rw [hneg, mvfderiv_finset_sum_apply_at Finset.univ f X (fun i _ => hf i)] at hout
  rw [D.hessian_apply_of_contMDiffAt inferInstance (LeviCivita g)
    (hA.of_le (by simp)) Y.mdifferentiableAt X]
  simp only [radialTransportAlternatingSection_nabla_center_zero,
    sub_zero, D, A, hout, hdf]

/-- The first connection jet in the canonical radial alternating frame is
one half of the curvature of the actual induced connection, in every degree. -/
theorem radialTransportAlternatingSection_hessian_center_eq_half_curvature
    (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) (X Y : TangentSpace I p) :
    ((LeviCivita g).alternating k).hessian (LeviCivita g)
      (radialTransportAlternatingSection g p a) p X Y =
      (1 / 2 : ℝ) • riemannOp ((LeviCivita g).alternating k) p X Y a := by
  obtain ⟨B, hB⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) p Y
  ext v
  rw [← hB, radial_hessian_eval]
  change - ∑ i, a (Function.update v i ((1 / 2 : ℝ) •
      riemannOp (LeviCivita g) p X (B p) (v i))) =
    (1 / 2 : ℝ) * riemannOp ((LeviCivita g).alternating k) p X (B p) a v
  rw [riemannOp_alternating_apply]
  simp only [ContinuousAlternatingMap.map_update_smul, smul_eq_mul,
    Finset.mul_sum, mul_neg]

end DifferentialGeometry.Geometry.Riemannian.Variation
