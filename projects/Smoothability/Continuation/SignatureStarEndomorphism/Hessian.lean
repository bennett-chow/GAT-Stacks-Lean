import Continuation.SignatureStarEndomorphism.Endomorphism
import Continuation.SignatureStarEndomorphism.FiniteHessian

/-! The actual Hodge star commutes with the original Hessian on C2 germs. -/
noncomputable section
open Bundle Manifold Filter DifferentialGeometry DifferentialGeometry.HomConnectionGen
open ContinuousAlternatingMap DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x
private local instance (g : SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivative (LeviCivita g) ∞ :=
  ⟨DifferentialGeometry.Geometry.Curvature.metricCov_smooth g isOpen_univ⟩

private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite
private local instance starHomTopology :
    TopologicalSpace (TotalSpace ((E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin 2]→L[ℝ] ℝ)
      (fun y : M => (TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
        TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)) :=
  Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    (E [⋀^Fin 2]→L[ℝ] ℝ) (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
    (E [⋀^Fin 2]→L[ℝ] ℝ) (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
private local instance starHomFiber :
    FiberBundle ((E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin 2]→L[ℝ] ℝ)
      (fun y : M => (TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
        TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.fiberBundle (RingHom.id ℝ)
    (E [⋀^Fin 2]→L[ℝ] ℝ) (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
    (E [⋀^Fin 2]→L[ℝ] ℝ) (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
private theorem star_nabla_local
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {a : ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ} {y : M}
    (ha : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun z => (⟨z, a z⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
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


/-- The actual parallel Hodge star commutes with the covariant Hessian on
locally twice differentiable two-forms. No global extension is required. -/
theorem metricHodgeStarTwoFormEndomorphism_hessian
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {a : ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ} {p : M}
    (ha : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) 2
      (fun y => (⟨y, a y⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) p)
    (X Y : TangentSpace I p) :
    ((LeviCivita g).alternating 2).hessian (LeviCivita g)
      (fun y => metricHodgeStarTwoFormEndomorphism g o y (a y)) p X Y =
      metricHodgeStarTwoFormEndomorphism g o p
        (((LeviCivita g).alternating 2).hessian (LeviCivita g) a p X Y) := by
  let D := (LeviCivita g).alternating 2
  let S := metricHodgeStarTwoFormEndomorphism g o
  have hSa : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) 2
      (fun y => (⟨y, S y (a y)⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) p :=
    (S.contMDiff.contMDiffAt.of_le (by simp)).clm_bundle_apply ha
  obtain ⟨Z, hZ⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) p Y
  let A := fun y => D a y (Z y)
  let B := fun y => D (fun z => S z (a z)) y (Z y)
  have hA : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y => (⟨y, A y⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) p :=
    (((inferInstance : CovariantDerivative.ContMDiffCovariantDerivative D ∞).contMDiffAt
      (m := 1) ha (by norm_num)).mdifferentiableAt (by simp)).clm_bundle_apply Z.mdifferentiableAt
  have hB : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y => (⟨y, B y⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) p :=
    (((inferInstance : CovariantDerivative.ContMDiffCovariantDerivative D ∞).contMDiffAt
      (m := 1) hSa (by norm_num)).mdifferentiableAt (by simp)).clm_bundle_apply Z.mdifferentiableAt
  have hSA := S.mdifferentiableAt.clm_bundle_apply hA
  have heq : (fun y => (show E [⋀^Fin 2]→L[ℝ] ℝ from B y)) =ᶠ[𝓝 p]
      (fun y => (show E [⋀^Fin 2]→L[ℝ] ℝ from S y (A y))) := by
    have han := ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      (ha.of_le (by norm_num))).mono (fun _ h => h.mdifferentiableAt (by simp))
    filter_upwards [han] with y hy
    exact star_nabla_local g o hy (Z y)
  have hd := D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hB hSA Filter.univ_mem heq
  rw [← hZ, D.hessian_apply_of_contMDiffAt inferInstance (LeviCivita g) hSa Z.mdifferentiableAt X,
    D.hessian_apply_of_contMDiffAt inferInstance (LeviCivita g) ha Z.mdifferentiableAt X]
  change D B p X - D (fun y => S y (a y)) p (LeviCivita g Z p X) =
    S p (D A p X - D a p (LeviCivita g Z p X))
  rw [hd, star_nabla_local g o hA X,
    star_nabla_local g o (ha.mdifferentiableAt (by norm_num)), map_sub]

/-- The original raw connection Laplacian commutes with the actual Hodge star on C2 germs. -/
theorem metricHodgeStarTwoFormEndomorphism_rawBundleConnLap
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {a : ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ} {p : M}
    (ha : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) 2
      (fun y => (⟨y, a y⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) p) :
    rawBundleConnLap g ((LeviCivita g).alternating 2)
      (fun y => metricHodgeStarTwoFormEndomorphism g o y (a y)) p =
      metricHodgeStarTwoFormEndomorphism g o p
        (rawBundleConnLap g ((LeviCivita g).alternating 2) a p) := by
  have hSa : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) 2
      (fun y => (⟨y, metricHodgeStarTwoFormEndomorphism g o y (a y)⟩ :
        TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) p :=
    ((metricHodgeStarTwoFormEndomorphism g o).contMDiff.contMDiffAt.of_le
      (by simp)).clm_bundle_apply ha
  rw [rawBundleConnLap_eq_sum_hessian_of_contMDiffAt g _ inferInstance hSa,
    rawBundleConnLap_eq_sum_hessian_of_contMDiffAt g _ inferInstance ha, _root_.map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    metricHodgeStarTwoFormEndomorphism_hessian g o ha _ _

end IndexTheory
