import IndexTheory.Geometry.MetricHodgeStarEndomorphism
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Alternating
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Hom
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Radial.TensorExtension
import DifferentialGeometry.Bundle.FiberBundleHausdorff

/-! # Hodge star in the canonical radial parallel frame -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open scoped Manifold ContDiff

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : T2Space (TangentBundle I M) := inferInstance
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

private def radialEquiv (g : SmoothRiemannianMetric I M) (p y : M)
    (hy : y ∈ radialTransportSectionDomain (I := I) g p) :
    TangentSpace I p ≃L[ℝ] TangentSpace I y :=
  (LinearEquiv.ofBijective (radialTransportLinearMapAt g p y)
    ⟨radialTransportSection_injective g p y hy,
      radialTransportLinearMapAt_surjective g p y hy⟩).toContinuousLinearEquiv

private theorem radialEquiv_apply (g : SmoothRiemannianMetric I M) (p y : M)
    (hy : y ∈ radialTransportSectionDomain (I := I) g p) (v : TangentSpace I p) :
    radialEquiv g p y hy v = radialTransportSection g p v y := rfl

private theorem radial_mem (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius (I := I) g p)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    expMap (I := I) g p (t • v) ∈ radialTransportSectionDomain (I := I) g p := by
  have hn : ‖t • (v : E)‖ < expMapC2Radius (I := I) g p :=
    norm_smul_lt_expMapC2Radius_of_lt_radialRadius g p hv
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hr : ‖t • (v : E)‖ < radialRadius (I := I) g p := by
    calc
      ‖t • (v : E)‖ = t * ‖(v : E)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      _ ≤ ‖(v : E)‖ := mul_le_of_le_one_left (norm_nonneg _) ht.2
      _ < _ := hv
  refine ⟨expMap_mem_normalChartAt_source_of_norm_lt_radialRadius g p hn, ?_⟩
  erw [normalChartAt_expMap_smul g p (v : E) t (ball_subset_normalChartAt_target g p hn)]
  exact hr

private theorem radial_pullback (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius (I := I) g p)
    (u : TangentSpace I p) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    radialTransportSection g p u (expMap (I := I) g p (t • v)) =
      radialParallelTransportSection g p hv u t := by
  by_cases ht1 : t = 1
  · subst t
    have hn : ‖(v : E)‖ < expMapC2Radius (I := I) g p := by
      have h := norm_smul_lt_expMapC2Radius_of_lt_radialRadius g p hv
        (show (1 : ℝ) ∈ Icc (-1 : ℝ) 2 by constructor <;> norm_num)
      simpa only [one_smul] using h
    have hcoord : normalChartAt (I := I) g p (expMap (I := I) g p ((1 : ℝ) • v)) =
        (v : E) := by
      calc
        _ = (1 : ℝ) • (v : E) := normalChartAt_expMap_smul g p (v : E) 1
          (ball_subset_normalChartAt_target g p (by
            change ‖(1 : ℝ) • (v : E)‖ < _
            simpa only [one_smul] using hn))
        _ = _ := one_smul ℝ (v : E)
    have hmem := radial_mem g p hv (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by constructor <;> norm_num)
    change expMap (I := I) g p ((1 : ℝ) • v) ∈ (normalChartAt (I := I) g p).source ∧
      ‖normalChartAt (I := I) g p (expMap (I := I) g p ((1 : ℝ) • v))‖ < radialRadius g p at hmem
    unfold radialTransportSection
    erw [dite_eq_left hmem]
    dsimp only
    apply (tangentSpaceModelContinuousLinearEquiv (I := I)
      (expMap (I := I) g p ((1 : ℝ) • v))).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    have hvec : (tangentSpaceModelContinuousLinearEquiv (I := I) p).symm
        (normalChartAt (I := I) g p (expMap (I := I) g p ((1 : ℝ) • v))) = v := by
      apply (tangentSpaceModelContinuousLinearEquiv (I := I) p).injective
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact hcoord
    have htransport {a b : TangentSpace I p}
        (ha : ‖(a : E)‖ < radialRadius (I := I) g p)
        (hb : ‖(b : E)‖ < radialRadius (I := I) g p) (hab : a = b) :
        (radialParallelTransportSection g p ha u 1 : E) =
          (radialParallelTransportSection g p hb u 1 : E) := by
      subst b
      rfl
    exact htransport (by rw [hvec]; exact hv) hv hvec
  · exact radialTransportSection_pullback_eq g p u hv
      ⟨by linarith [ht.1], lt_of_le_of_ne ht.2 ht1⟩

private def radialFamily (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius (I := I) g p) (t : ℝ) :
    TangentSpace I p ≃L[ℝ] TangentSpace I (expMap (I := I) g p (t • v)) := by
  classical
  exact if ht : t ∈ Icc (0 : ℝ) 1 then
    radialEquiv g p _ (radial_mem g p hv ht)
  else (VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) p).trans
    (VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) _).symm

private theorem radialFamily_apply (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius (I := I) g p)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (u : TangentSpace I p) :
    radialFamily g p hv t u = radialParallelTransportSection g p hv u t := by
  simp only [radialFamily, dite_eq_left ht, radialEquiv_apply]
  exact radial_pullback g p hv u ht

private theorem radialFamily_mdifferentiable (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius (I := I) g p)
    (u : TangentSpace I p) :
    MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E))
      (fun t => (⟨expMap (I := I) g p (t • v), radialFamily g p hv t u⟩ : TangentBundle I M))
      (Icc (0 : ℝ) 1) := by
  have hP : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E))
      (fun t => (⟨expMap (I := I) g p (t • v),
        radialParallelTransportSection g p hv u t⟩ : TangentBundle I M)) (Icc (0 : ℝ) 1) := by
    intro t ht
    apply (sectionAlongCurve_mdifferentiableAt_totalSpace _ _ ?_ ?_).mdifferentiableWithinAt
    · exact (radialCurve_contMDiffAt2 g p (v : E) t
        (norm_smul_lt_expMapC2Radius_of_lt_radialRadius g p hv
          ⟨by linarith [ht.1], by linarith [ht.2]⟩)).mdifferentiableAt (by norm_num)
    · exact radialParallelTransportSection_differentiableAt g p hv u
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
  apply hP.congr
  intro t ht
  congr 1
  exact radialFamily_apply g p hv ht u

private theorem radialFamily_parallel (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius (I := I) g p)
    (u : TangentSpace I p) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (LeviCivita g).derivAlongWithin (fun s => expMap (I := I) g p (s • v))
      (fun s => radialFamily g p hv s u) (Icc (0 : ℝ) 1) t = 0 := by
  rw [(LeviCivita g).derivAlongWithin_congr (fun s hs => radialFamily_apply g p hv hs u)
    (radialFamily_apply g p hv ht u)]
  erw [derivAlongWithin_leviCivita_eq_covDerivAlong_of_mdifferentiableAt g _ _
    (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) t ht)
    (sectionAlongCurve_mdifferentiableAt_totalSpace _ _
      ((radialCurve_contMDiffAt2 g p (v : E) t
        (norm_smul_lt_expMapC2Radius_of_lt_radialRadius g p hv
          ⟨by linarith [ht.1], by linarith [ht.2]⟩)).mdifferentiableAt (by norm_num))
      (radialParallelTransportSection_differentiableAt g p hv u
        ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    BoundarylessManifold.isInteriorPoint]
  exact radialParallelTransportSection_covDerivAlong g p hv u
    ⟨by linarith [ht.1], by linarith [ht.2]⟩

private theorem star_radialFamily (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (p : M)
    {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius (I := I) g p)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) :
    metricHodgeStarTwoFormEndomorphism g o (expMap (I := I) g p ((1 : ℝ) • v))
        ((radialFamily g p hv 1).continuousAlternatingMapCongrLeft a) =
      (radialFamily g p hv 1).continuousAlternatingMapCongrLeft
        (metricHodgeStarTwoFormEndomorphism g o p a) := by
  let γ : ℝ → M := fun t => expMap (I := I) g p (t • v)
  let T := radialFamily g p hv
  let S := metricHodgeStarTwoFormEndomorphism g o
  let D := (LeviCivita g).alternating 2
  have hS := S.contMDiff.mdifferentiable (by simp)
  have hγ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t :=
    radialCurve_contMDiffAt2 g p (v : E) t
      (norm_smul_lt_expMapC2Radius_of_lt_radialRadius g p hv
        ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hA (b : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) :
      MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
        (fun t => (⟨γ t, (T t).continuousAlternatingMapCongrLeft b⟩ :
          TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
            (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) (Icc (0 : ℝ) 1) := by
    intro t ht
    exact mdifferentiableWithinAt_alternating_congrLeft_of_pointwise 2 γ T b
      (fun u => radialFamily_mdifferentiable g p hv u t ht)
  have hpar (b : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (t : ℝ)
      (ht : t ∈ Icc (0 : ℝ) 1) :
      D.derivAlongWithin γ (fun s => (T s).continuousAlternatingMapCongrLeft b)
        (Icc (0 : ℝ) 1) t = 0 := by
    exact CovariantDerivative.derivAlongWithin_alternating_congrLeft_eq_zero
      (LeviCivita g) 2 γ T b
      (fun u => radialFamily_mdifferentiable g p hv u t ht)
      (fun u => radialFamily_parallel g p hv u ht)
  have hB : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun t => (⟨γ t, S (γ t) ((T t).continuousAlternatingMapCongrLeft a)⟩ :
        TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) (Icc (0 : ℝ) 1) := by
    intro t ht
    exact ((hS (γ t)).comp_mdifferentiableWithinAt t
      ((hγ t ht).mdifferentiableAt (by norm_num)).mdifferentiableWithinAt).clm_bundle_apply
        (hA a t ht)
  have hBp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      D.derivAlongWithin γ (fun s => S (γ s) ((T s).continuousAlternatingMapCongrLeft a))
        (Icc (0 : ℝ) 1) t = 0 := by
    rw [CovariantDerivative.derivAlongWithin_clm_section_apply_of_parallel D D S
      (hS (γ t)) (congrFun (metricHodgeStarTwoFormEndomorphism_covariantDerivative g o) (γ t))
      ((hγ t ht).mdifferentiableAt (by norm_num)).mdifferentiableWithinAt (hA a t ht),
      hpar a t ht, map_zero]
  have hT0 : T 0 = ContinuousLinearEquiv.refl ℝ (TangentSpace I p) := by
    ext u
    exact (radialFamily_apply g p hv (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by
      constructor <;> norm_num) u).trans (radialParallelTransportSection_initial g p hv u)
  have hinit : S (γ 0) ((T 0).continuousAlternatingMapCongrLeft a) =
      (T 0).continuousAlternatingMapCongrLeft (S p a) := by
    rw [hT0]
    change S (γ 0) a = S p a
    rw [show γ 0 = p from radialCurve_zero g p v]
  exact D.parallel_section_eq_on_Icc inferInstance
    (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by constructor <;> norm_num)
    (fun t ht => ((hγ t ht).of_le (by norm_num)).contMDiffWithinAt)
    hB (hA (S p a)) hBp (hpar (S p a)) hinit 1
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by constructor <;> norm_num)

/-- In the canonical radial parallel frame, the two-form Hodge star is constant.
The normal-domain hypothesis is exactly the domain of the existing radial inverse. -/
theorem metricHodgeStarTwoFormEndomorphism_radialTransport
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (p y : M)
    (hy : y ∈ radialTransportSectionDomain (I := I) g p)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) :
    metricHodgeStarTwoFormEndomorphism g o y
        (a.compContinuousLinearMap (radialTransportInverseAt g p y hy)) =
      (metricHodgeStarTwoFormEndomorphism g o p a).compContinuousLinearMap
        (radialTransportInverseAt g p y hy) := by
  have hcond : y ∈ (normalChartAt (I := I) g p).source ∧
      ‖normalChartAt (I := I) g p y‖ < radialRadius (I := I) g p := hy
  let v : TangentSpace I p := normalChartAt (I := I) g p y
  have hv : ‖(v : E)‖ < radialRadius (I := I) g p := hcond.2
  have h1 : expMap (I := I) g p ((1 : ℝ) • v) = y := by
    rw [one_smul, ← normalChartAt_symm_apply g p
      ((normalChartAt (I := I) g p).map_source hcond.1)]
    exact normalChartAt_left_inv g p hcond.1
  have hT1 : radialFamily g p hv 1 = radialEquiv g p y hy := by
    unfold radialFamily
    rw [dite_eq_left (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by constructor <;> norm_num)]
    ext u
    change radialTransportSection g p u (expMap (I := I) g p ((1 : ℝ) • v)) =
      radialTransportSection g p u y
    exact congrArg (fun z : M => (radialTransportSection g p u z : E)) h1
  have h := star_radialFamily g o p hv a
  rw [h1, hT1] at h
  exact h

end IndexTheory
