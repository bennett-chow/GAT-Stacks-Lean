import Continuation.SignatureSecondCoefficient.FirstTraceJet
import Continuation.SignatureSecondCoefficient.EvaluationHessian
import Continuation.SignatureSecondCoefficient.SecondSection
import Continuation.SignatureStarEndomorphism.Hessian

/-! # The actual second radial heat coefficient's inserted curvature trace -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry ContinuousAlternatingMap
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff Topology BigOperators
namespace IndexTheory
open CurvatureCoordinates4
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x

private local instance : FiniteDimensional ℝ (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) :=
  (elementaryCovectorBasis (k := 2) (Module.finBasis ℝ Euclidean4)).finiteDimensional_of_finite
private local instance starHomTopology :
    TopologicalSpace (TotalSpace ((Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ)
      (fun y : M => (TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
        TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ)) :=
  Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) (fun y : M => TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ)
    (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) (fun y : M => TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ)
private local instance starHomFiber :
    FiberBundle ((Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ)
      (fun y : M => (TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
        TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.fiberBundle (RingHom.id ℝ)
    (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) (fun y : M => TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ)
    (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) (fun y : M => TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ)
private theorem scalar_exp_contDiffAt (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) {p : M} {f
  : M → ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) 2 f p) :
    ContDiffAt ℝ 2 (fun z : Euclidean4 => f (expMap g p z)) 0 := by
  have he : ContMDiffAt 𝓘(ℝ, Euclidean4) 𝓘(ℝ, Euclidean4) 2
      (fun z : Euclidean4 => expMap g p (show TangentSpace 𝓘(ℝ, Euclidean4) p from z)) 0 :=
    (expMap_contMDiffAt_infty_of_norm_lt_radius g p
      (by simpa only [norm_zero] using expMapC2Radius_pos g p)).of_le (by simp)
  have hf' : ContMDiffAt 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) 2 f (expMap g p 0) := by
    simpa only [expMap_zero] using hf
  have hc : ContMDiffAt 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) 2
      (fun z : Euclidean4 => f (expMap g p z)) (0 : Euclidean4) := hf'.comp (0 : Euclidean4) he
  exact hc.contDiffAt

private theorem hessian_as_iterated (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) {p : M} {f :
  M → ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) 2 f p) (X Y : TangentSpace 𝓘(ℝ, Euclidean4) p) :
    abstractHessian g f p X Y =
      iteratedFDeriv ℝ 2 (fun z : Euclidean4 => f (expMap g p z)) 0 ![X, Y] := by
  rw [iteratedFDeriv_two_apply]
  exact abstractHessian_eq_fderiv_fderiv_expMap g hf X Y

private theorem scalar_hessian_sum {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) {p : M} {f : ι → M → ℝ}
    (hf : ∀ i, ContMDiffAt 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) 2 (f i) p) (X Y : TangentSpace 𝓘(ℝ,
      Euclidean4) p) :
    abstractHessian g (fun y => ∑ i, f i y) p X Y =
      ∑ i, abstractHessian g (f i) p X Y := by
  rw [hessian_as_iterated g (ContMDiffAt.sum (fun i _ => hf i))]
  rw [iteratedFDeriv_fun_sum_apply (fun i _ => scalar_exp_contDiffAt g (hf i))]
  simp only [_root_.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => (hessian_as_iterated g (hf i) X Y).symm)

private theorem trace_twoForm_eq_sum {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V]
    (b : Module.Basis (Fin 4) ℝ V)
    (A : (V [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] V [⋀^Fin 2]→L[ℝ] ℝ) :
    LinearMap.trace ℝ _ A = ∑ i : Fin 6,
      A (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])
        ![b (pairLeft i), b (pairRight i)] := by
  let : FiniteDimensional ℝ (V [⋀^Fin 2]→L[ℝ] ℝ) :=
    (elementaryCovectorBasis (k := 2) b).finiteDimensional_of_finite
  let ev (i : Fin 6) : (V [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun a => a ![b (pairLeft i), b (pairRight i)]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have heq : A = ∑ i : Fin 6, (ev i).smulRight
      (A (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])) := by
    apply LinearMap.ext
    intro a
    have h := congrArg A (twoFormOfCoordinates_coordinates b a)
    simpa only [twoFormOfCoordinates, _root_.map_sum, _root_.map_smul,
      LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.coe_mk, AddHom.coe_mk, ev,
        twoFormCoordinates] using h.symm
  have ht := congrArg (LinearMap.trace ℝ (V [⋀^Fin 2]→L[ℝ] ℝ)) heq
  simp only [_root_.map_sum, LinearMap.trace_smulRight] at ht
  exact ht

omit [T2Space M] in
private theorem multilinear_eval_contMDiff {k : ℕ} {n : ℕ∞ω}
    {A : ∀ y : M, Bundle.continuousMultilinearMap ℝ k Euclidean4 (TangentSpace 𝓘(ℝ, Euclidean4)) y}
    {W : Fin k → ∀ y : M, TangentSpace 𝓘(ℝ, Euclidean4) y} {p : M}
    (hA : ContMDiffAt 𝓘(ℝ, Euclidean4) (𝓘(ℝ, Euclidean4).prod 𝓘(ℝ, ContinuousMultilinearMap ℝ
      (fun _ : Fin k => Euclidean4) ℝ)) n
      (fun y => (⟨y, A y⟩ : TotalSpace (ContinuousMultilinearMap ℝ (fun _ : Fin k => Euclidean4) ℝ)
        (Bundle.continuousMultilinearMap ℝ k Euclidean4 (TangentSpace 𝓘(ℝ, Euclidean4))))) p)
    (hW : ∀ i, ContMDiffAt 𝓘(ℝ, Euclidean4) 𝓘(ℝ, Euclidean4).tangent n (T% (W i)) p) :
    ContMDiffAt 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) n (fun y => A y (fun i => W i y)) p := by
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
    {a : ∀ y : M, TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ}
    {q r : ∀ y : M, TangentSpace 𝓘(ℝ, Euclidean4) y} {p : M}
    (ha : ContMDiffAt 𝓘(ℝ, Euclidean4) (𝓘(ℝ, Euclidean4).prod 𝓘(ℝ, Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ)) n
      (fun y => (⟨y, a y⟩ : TotalSpace (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ)
        (fun y : M => TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ))) p)
    (hq : ContMDiffAt 𝓘(ℝ, Euclidean4) 𝓘(ℝ, Euclidean4).tangent n (T% q) p)
    (hr : ContMDiffAt 𝓘(ℝ, Euclidean4) 𝓘(ℝ, Euclidean4).tangent n (T% r) p) :
    ContMDiffAt 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) n (fun y => a y ![q y, r y]) p := by
  have h := multilinear_eval_contMDiff ha.alternating_bundle_toMultilinear
    (W := ![q, r]) (by intro j; fin_cases j <;> assumption)
  convert h using 1
  funext y
  change a y ![q y, r y] = a y (fun j => ![q, r] j y)
  congr 1
  funext j
  fin_cases j <;> rfl

private theorem star_hessian_eval (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    {a : ∀ y : M, TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ}
    (ha : ContMDiffAt 𝓘(ℝ, Euclidean4)
      (𝓘(ℝ, Euclidean4).prod 𝓘(ℝ, Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ)) 2
      (fun y => (⟨y, a y⟩ : TotalSpace (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ)
        (fun y : M => TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ))) p)
    (u v X : TangentSpace 𝓘(ℝ, Euclidean4) p) :
    metricHodgeStarTwoFormEndomorphism g o p
      (((LeviCivita g).alternating 2).hessian (LeviCivita g) a p X X) ![u, v] =
      abstractHessian g (fun y => metricHodgeStarTwoFormEndomorphism g o y (a y)
        ![radialTransportSection g p u y, radialTransportSection g p v y]) p X X := by
  rw [← metricHodgeStarTwoFormEndomorphism_hessian g o ha]
  exact alternating_hessian_apply_radial_center g p
    (((metricHodgeStarTwoFormEndomorphism g o).contMDiff.contMDiffAt.of_le
      (show (2 : WithTop ℕ∞) ≤ ∞ by simp)).clm_bundle_apply ha) u v X

private theorem star_eval_smooth (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    {a : ∀ y : M, TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ}
    (ha : ContMDiffAt 𝓘(ℝ, Euclidean4)
      (𝓘(ℝ, Euclidean4).prod 𝓘(ℝ, Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ)) 2
      (fun y => (⟨y, a y⟩ : TotalSpace (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ)
        (fun y : M => TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ))) p)
    (u v : TangentSpace 𝓘(ℝ, Euclidean4) p) :
    ContMDiffAt 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) 2
      (fun y => metricHodgeStarTwoFormEndomorphism g o y (a y)
        ![radialTransportSection g p u y, radialTransportSection g p v y]) p := by
  obtain ⟨V, hV, _, hL⟩ := radialTransportSection_contMDiffOn g p u
  obtain ⟨W, hW, _, hR⟩ := radialTransportSection_contMDiffOn g p v
  exact twoForm_eval_contMDiff
    (((metricHodgeStarTwoFormEndomorphism g o).contMDiff.contMDiffAt.of_le
      (show (2 : WithTop ℕ∞) ≤ ∞ by simp)).clm_bundle_apply ha)
    ((hL.contMDiffAt hV).of_le (by simp)) ((hR.contMDiffAt hW).of_le (by simp))

private theorem lap_expansion (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    {a : ∀ y : M, TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ}
    (ha : ContMDiffAt 𝓘(ℝ, Euclidean4)
      (𝓘(ℝ, Euclidean4).prod 𝓘(ℝ, Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ)) 2
      (fun y => (⟨y, a y⟩ : TotalSpace (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ)
        (fun y : M => TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ))) p)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0) :
    rawBundleConnLap g ((LeviCivita g).alternating 2) a p =
      ∑ r : Fin 4, ((LeviCivita g).alternating 2).hessian (LeviCivita g) a p (b r) (b r) := by
  let q : Fin (Module.finrank ℝ Euclidean4) ≃ Fin 4 := finCongr o.dimension_eq
  rw [rawBundleConnLap_eq_sum_hessian_of_orthonormal_of_contMDiffAt g
    ((LeviCivita g).alternating 2) inferInstance ha (fun r => b (q r)) (by
      intro r s
      simpa only [Equiv.apply_eq_iff_eq] using hON (q r) (q s))]
  exact q.sum_comp (fun r => ((LeviCivita g).alternating 2).hessian
    (LeviCivita g) a p (b r) (b r))

private theorem first_laplacian_trace_center
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation p) :
    (∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o p
      (rawBundleConnLap g ((LeviCivita g).alternating 2)
        (radialHeatFirstSection g p
          (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])) p)
      ![b (pairLeft i), b (pairRight i)]) =
      (1 / 6 : ℝ) * (∑ r : Fin 4, ∑ s : Fin 4,
        LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p [⋀^Fin 2]→L[ℝ] ℝ)
          ((metricHodgeStarTwoFormEndomorphism g o p).toLinearMap.comp
            ((riemannOp ((LeviCivita g).alternating 2) p (b r) (b s)).toLinearMap.comp
              (riemannOp ((LeviCivita g).alternating 2) p (b r) (b s)).toLinearMap))) := by
  let D := (LeviCivita g).alternating 2
  let S := metricHodgeStarTwoFormEndomorphism g o
  let a (i : Fin 6) := elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]
  let α (i : Fin 6) := radialHeatFirstSection g p (a i)
  let f (i : Fin 6) := fun y => S y (α i y)
    ![radialTransportSection g p (b (pairLeft i)) y,
      radialTransportSection g p (b (pairRight i)) y]
  obtain ⟨U, hU, hpU, _, hαU⟩ := radialHeatFirstSection_contMDiffOn g p
  have hα (i) : ContMDiffAt 𝓘(ℝ, Euclidean4)
      (𝓘(ℝ, Euclidean4).prod 𝓘(ℝ, Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ)) 2
      (fun y => (⟨y, α i y⟩ : TotalSpace (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ)
        (fun y : M => TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ))) p :=
    ((hαU (a i)).contMDiffAt (hU.mem_nhds hpU)).of_le (by simp)
  have hf (i) : ContMDiffAt 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) 2 (f i) p :=
    star_eval_smooth g o p (hα i) (b (pairLeft i)) (b (pairRight i))
  have hlap (i : Fin 6) : rawBundleConnLap g D (α i) p =
      ∑ r : Fin 4, D.hessian (LeviCivita g) (α i) p (b r) (b r) :=
    lap_expansion g o p (hα i) b hON
  have heval (i : Fin 6) (r : Fin 4) :
      S p (D.hessian (LeviCivita g) (α i) p (b r) (b r))
        ![b (pairLeft i), b (pairRight i)] = abstractHessian g (f i) p (b r) (b r) :=
    star_hessian_eval g o p (hα i) (b (pairLeft i)) (b (pairRight i)) (b r)
  have hL : (∑ i : Fin 6, S p (rawBundleConnLap g D (α i) p)
      ![b (pairLeft i), b (pairRight i)]) =
      (1 / 6 : ℝ) * (∑ r : Fin 4, ∑ s : Fin 4,
        LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p [⋀^Fin 2]→L[ℝ] ℝ)
          ((S p).toLinearMap.comp
            ((riemannOp D p (b r) (b s)).toLinearMap.comp
              (riemannOp D p (b r) (b s)).toLinearMap))) := by
    simp_rw [hlap, _root_.map_sum, ContinuousAlternatingMap.sum_apply, heval]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    have hh : (∑ i : Fin 6, abstractHessian g (f i) p (b r) (b r)) =
        abstractHessian g (fun y => ∑ i : Fin 6, f i y) p (b r) (b r) :=
      (scalar_hessian_sum g (f := f) hf (b r) (b r)).symm
    exact hh.trans (radialHeatFirstSection_hodgeStar_trace_hessian_center g o p b hON hpos (b r))
  exact hL

private theorem first_potential_trace_center
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p)) :
    (∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o p
      (metricTwoFormCurvaturePotential g p (radialHeatFirstSection g p
        (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) p))
      ![b (pairLeft i), b (pairRight i)]) =
      -LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p [⋀^Fin 2]→L[ℝ] ℝ)
        ((metricHodgeStarTwoFormEndomorphism g o p).toLinearMap.comp
          ((metricTwoFormCurvaturePotential g p).toLinearMap.comp
            (metricTwoFormCurvaturePotential g p).toLinearMap)) := by
  let S := metricHodgeStarTwoFormEndomorphism g o
  let K := metricTwoFormCurvaturePotential g p
  let a (i : Fin 6) := elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]
  have hc (w : TangentSpace 𝓘(ℝ, Euclidean4) p) : radialTransportSection g p w p = w :=
    radialTransportSection_center g p w
  have hK := metricHodgeStar_radialTwoForm_curvaturePotential_trace_eq_zero g o p p
    (mem_radialTransportSectionDomain_self g p) b
  simp only [radialTransportAlternatingSection_center, hc] at hK
  have hKK := trace_twoForm_eq_sum b ((S p).toLinearMap.comp (K.toLinearMap.comp K.toLinearMap))
  change LinearMap.trace ℝ _ ((S p).toLinearMap.comp (K.toLinearMap.comp K.toLinearMap)) =
    ∑ i : Fin 6, S p (K (K (a i))) ![b (pairLeft i), b (pairRight i)] at hKK
  simp only [radialHeatFirstSection_center, _root_.map_smul, _root_.map_sub,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
    smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [show (∑ i : Fin 6, S p (K (a i)) ![b (pairLeft i), b (pairRight i)]) = 0 from hK]
  rw [← hKK]
  ring

private theorem second_trace_formula
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p)) :
    (∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o p
      (radialHeatSecondSection g p
        (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) p)
      ![b (pairLeft i), b (pairRight i)]) = (1 / 2 : ℝ) *
      ((∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o p
        (rawBundleConnLap g ((LeviCivita g).alternating 2)
          (radialHeatFirstSection g p
            (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])) p)
        ![b (pairLeft i), b (pairRight i)]) -
      (∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o p
        (metricTwoFormCurvaturePotential g p (radialHeatFirstSection g p
          (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) p))
        ![b (pairLeft i), b (pairRight i)])) := by
  simp only [radialHeatSecondSection_center, _root_.map_smul, _root_.map_sub,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
    smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]

private theorem assemble_second_trace {a b c d e : ℝ}
    (hc : c = (1 / 2 : ℝ) * (a - b)) (ha : a = (1 / 6 : ℝ) * d) (hb : b = -e) :
    c = (1 / 12 : ℝ) * d + (1 / 2 : ℝ) * e := by
  rw [hc, ha, hb]
  ring

/-- The actual second coefficient has the Hodge-star inserted curvature-square
formula. Both terms come from the canonical radial transport recursion. -/
theorem radialHeatSecondSection_hodgeStar_trace_center
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation p) :
    (∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o p
      (radialHeatSecondSection g p
        (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) p)
      ![b (pairLeft i), b (pairRight i)]) =
      (1 / 12 : ℝ) * (∑ r : Fin 4, ∑ s : Fin 4,
        LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p [⋀^Fin 2]→L[ℝ] ℝ)
          ((metricHodgeStarTwoFormEndomorphism g o p).toLinearMap.comp
            ((riemannOp ((LeviCivita g).alternating 2) p (b r) (b s)).toLinearMap.comp
              (riemannOp ((LeviCivita g).alternating 2) p (b r) (b s)).toLinearMap))) +
      (1 / 2 : ℝ) * LinearMap.trace ℝ
        (TangentSpace 𝓘(ℝ, Euclidean4) p [⋀^Fin 2]→L[ℝ] ℝ)
        ((metricHodgeStarTwoFormEndomorphism g o p).toLinearMap.comp
          ((metricTwoFormCurvaturePotential g p).toLinearMap.comp
            (metricTwoFormCurvaturePotential g p).toLinearMap)) := by
  exact assemble_second_trace (second_trace_formula g o p b)
    (first_laplacian_trace_center g o p b hON hpos) (first_potential_trace_center g o p b)

end IndexTheory
