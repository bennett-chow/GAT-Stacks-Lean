import IndexTheory.Geometry.TwoFormPotentialSignatureTrace4
import IndexTheory.Geometry.MetricHodgeStarEndomorphism
import IndexTheory.Connection.ParallelEndomorphismLaplacian
import DifferentialGeometry.Geometry.Connection.Laplacian.Trace
import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Alternating

/-! # Vanishing of the derivative contribution to the inserted potential trace

These are differential identities for the actual heat-sign curvature potential.
They assert no heat-kernel expansion or remainder estimate.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry DifferentialGeometry.HomConnectionGen
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace IndexTheory.MetricCurvature4

private local instance : FiniteDimensional ℝ (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ Euclidean4)).finiteDimensional_of_finite

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

private theorem trace_inserted_potential_zero
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M) :
    LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ)
      ((metricHodgeStarTwoFormEndomorphism g o x).comp
        (-(metricTwoFormCurvaturePotential g x))).toLinearMap = 0 := by
  let S := metricHodgeStarTwoFormEndomorphism g o
  let A := -(metricTwoFormCurvaturePotential g x).toLinearMap
  let : NormedAddCommGroup (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  let m := (exteriorPower.musicalEquiv (E := TangentSpace 𝓘(ℝ, Euclidean4) x) 2).toLinearEquiv
  let s := (exteriorPower.hodgeStar (k := 2) (l := 2) (tangentFlatLinear g x)
    (tangentFlatEquiv g x).bijective (metricExteriorVolume g o x)
    o.dimension_eq.symm).toLinearMap
  have hS : (S x).toLinearMap = m.conj s := by
    apply LinearMap.ext
    intro a
    exact metricHodgeStarTwoFormEndomorphism_apply g o x a

  have hS' : m.symm.conj (S x).toLinearMap = s :=
    (congrArg (fun T => m.symm.conj T) hS).trans (LinearEquiv.conj_symm_conj m s)
  change LinearMap.trace ℝ _ ((S x).toLinearMap.comp A) = 0
  rw [← LinearMap.trace_conj' _ m.symm, LinearEquiv.conj_comp, hS']
  exact trace_hodgeStar_negative_twoFormCurvaturePotential g o x

private theorem trace_rawTwoFormEndomorphismConnLap
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (A : ContMDiffSection 𝓘(ℝ, Euclidean4)
      ((Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) ∞
      (fun y : M => (TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
        TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ)) (x : M) :
    LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ)
      (rawBundleEndomorphismConnLap g ((LeviCivita g).alternating 2) A x).toLinearMap =
      rawBundleConnLap g (CovariantDerivative.trivial 𝓘(ℝ, Euclidean4) M ℝ)
        (fun y => LinearMap.trace ℝ
          (TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ) (A y).toLinearMap) x := by
  let D := (LeviCivita g).alternating 2
  -- Keep the canonical evaluation law before introducing the metric fiber norms.
  have hDformula (a : ∀ y : M, TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ)
      (Y : Fin 2 → ∀ y : M, TangentSpace 𝓘(ℝ, Euclidean4) y) {y : M}
      (ha : MDifferentiableAt 𝓘(ℝ, Euclidean4)
        (𝓘(ℝ, Euclidean4).prod 𝓘(ℝ, Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ))
        (fun z => TotalSpace.mk' (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) z (a z)) y)
      (hY : ∀ i, MDifferentiableAt 𝓘(ℝ, Euclidean4)
        (𝓘(ℝ, Euclidean4).prod 𝓘(ℝ, Euclidean4))
        (fun z => TotalSpace.mk' Euclidean4 z (Y i z)) y)
      (X : TangentSpace 𝓘(ℝ, Euclidean4) y) :
      D a y X (fun i => Y i y) =
        mvfderiv (I := 𝓘(ℝ, Euclidean4)) (fun z => a z (fun i => Y i z)) y X -
          ∑ i, a y (Function.update (fun j => Y j y) i ((LeviCivita g) (Y i) y X)) :=
    CovariantDerivative.alternating_apply_of_mdifferentiableAt (LeviCivita g) 2 Y ha hY X
  let modelNorm : NormedAddCommGroup (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) := inferInstance
  let modelSpace : NormedSpace ℝ (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) := inferInstance
  let I := 𝓘(ℝ, Euclidean4)
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let tangentNorm : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := fun y =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      (E := (TangentSpace I : M → Type _)) y
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := tangentNorm
  let : ∀ y : M, SeminormedAddCommGroup (TangentSpace I y) :=
    fun y => (tangentNorm y).toSeminormedAddCommGroup
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) :=
    fun y => Bundle.instInnerProductSpaceReal (E := (TangentSpace I : M → Type _)) y
  let : IsContMDiffRiemannianBundle I 1 Euclidean4 (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.of_le (by simp), fun _ _ _ => rfl⟩
  have hc : @CovariantDerivative.IsMetricCompatible Euclidean4 _ _ Euclidean4 _ I M _ _
      Euclidean4 _ _ (TangentSpace I : M → Type _) _ tangentNorm _ _
      (LeviCivita g) _ _ _ _ := by
    apply (@CovariantDerivative.isMetricCompatible_iff
      Euclidean4 _ _ Euclidean4 _ I M _ _ Euclidean4 _ _
      (TangentSpace I) _ tangentNorm _ _ (LeviCivita g) _ _ _ _ _).mpr
    intro y X σ τ _ hσ hτ
    exact (LeviCivita_isMetricCompatible g).apply hσ hτ (X y)
  let Dg := @CovariantDerivative.alternating
    Euclidean4 _ _ _ Euclidean4 _ I M _ _ _ _ Euclidean4 _ _ _
    (TangentSpace I) _ tangentNorm _ _ _ _ (LeviCivita g) 2
  have hDeq (a : ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) {y : M}
      (ha : MDifferentiableAt I (I.prod 𝓘(ℝ, Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ))
        (fun z => TotalSpace.mk' (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) z (a z)) y)
      (X : TangentSpace I y) : D a y X = Dg a y X := by
    classical
    ext v
    choose Y hY using fun i : Fin 2 => ContMDiffSection.exists_eq_at
      (I := I) (F := Euclidean4) (V := TangentSpace I) (n := (⊤ : ℕ∞)) y (v i)
    have hs (i : Fin 2) := (Y i).mdifferentiableAt (x := y)
    have hOld := hDformula a (fun i => Y i) ha hs X
    have hNew := @CovariantDerivative.alternating_apply_of_mdifferentiableAt
      Euclidean4 _ _ _ Euclidean4 _ I M _ _ _ _ Euclidean4 _ _ _
      (TangentSpace I) _ tangentNorm _ _ _ _ (LeviCivita g) 2 a (fun i => Y i) y ha hs X
    exact (show D a y X v = Dg a y X v by
      simpa only [hY] using hOld.trans hNew.symm)
  let : RiemannianBundle
      (Bundle.continuousAlternatingMap ℝ (Fin 2) Euclidean4 (TangentSpace I) ℝ (Bundle.Trivial M ℝ)) :=
    ⟨(alternatingContMDiffRiemannianMetric (IB := I) (n := 1)
      (F := Euclidean4) (TangentSpace I) 2).toRiemannianMetric⟩
  let alternatingNorm : ∀ y, NormedAddCommGroup (TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) :=
    fun y => Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      (E := Bundle.continuousAlternatingMap ℝ (Fin 2) Euclidean4 (TangentSpace I) ℝ (Bundle.Trivial M ℝ)) y
  let : ∀ y, NormedAddCommGroup (TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) := alternatingNorm
  let : ∀ y, SeminormedAddCommGroup (TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) :=
    fun y => (alternatingNorm y).toSeminormedAddCommGroup
  let : ∀ y, InnerProductSpace ℝ (TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) :=
    fun y => Bundle.instInnerProductSpaceReal
      (E := Bundle.continuousAlternatingMap ℝ (Fin 2) Euclidean4 (TangentSpace I) ℝ (Bundle.Trivial M ℝ)) y
  let : IsContMDiffRiemannianBundle I 1 (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin 2) Euclidean4 (TangentSpace I) ℝ (Bundle.Trivial M ℝ)) :=
    ⟨(alternatingRiemannianMetric (F := Euclidean4) (TangentSpace I) 2).inner,
      contMDiff_alternatingRiemannianMetric_inner (IB := I) (n := 1) (TangentSpace I) 2,
      fun _ _ _ => rfl⟩
  have hDmetric : @CovariantDerivative.IsMetricCompatible
      Euclidean4 _ _ Euclidean4 _ I M _ _
      (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) modelNorm modelSpace
      (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) _ alternatingNorm _ _ D _ _ _ _ := by
    apply (@CovariantDerivative.isMetricCompatible_iff
      Euclidean4 _ _ Euclidean4 _ I M _ _
      (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) modelNorm modelSpace
      (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) _ alternatingNorm _ _ D _ _ _ _ _).mpr
    intro y X a b _ ha hb
    have hh := @CovariantDerivative.IsMetricCompatible.alternating_mvfderiv_inner
      Euclidean4 _ _ _ Euclidean4 _ I M _ _ _ _ Euclidean4 _ _ _
      (TangentSpace I) _ tangentNorm _ _ _ _ _ (LeviCivita g) hc 2 a b y ha hb (X y)
    exact hh.trans (congrArg₂
      (fun u v => inner ℝ u (b y) + inner ℝ (a y) v)
      (hDeq a ha (X y)).symm (hDeq b hb (X y)).symm)
  exact @trace_rawBundleEndomorphismConnLap_of_isMetricCompatible
    Euclidean4 _ _ _ Euclidean4 _ I M _ _ _ _
    (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) modelNorm modelSpace _
    (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) _ alternatingNorm _ _ _ _ _
    g D hDmetric
      inferInstance A (A.contMDiff.of_le (by simp)) x

/-- The Hodge-star inserted trace of the connection Laplacian of the actual
heat-sign potential vanishes pointwise. This is the differentiated zero-trace
identity, with all operators constructed from the metric and orientation. -/
theorem trace_hodgeStar_rawConnLap_negative_twoFormCurvaturePotential
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M) :
    LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ)
      ((metricHodgeStarTwoFormEndomorphism g o x).comp
        (rawBundleEndomorphismConnLap g ((LeviCivita g).alternating 2)
          (fun y => -(metricTwoFormCurvaturePotential g y)) x)).toLinearMap = 0 := by
  let S := metricHodgeStarTwoFormEndomorphism g o
  let A := -metricTwoFormCurvaturePotential g
  let B : ContMDiffSection 𝓘(ℝ, Euclidean4)
      ((Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) ∞
      (fun y : M => (TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
        TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ) :=
    ⟨fun y => (S y).comp (A y), S.contMDiff.clm_bundle_comp A.contMDiff⟩
  have hp := rawBundleEndomorphismConnLap_parallel_comp g ((LeviCivita g).alternating 2)
    S (metricHodgeStarTwoFormEndomorphism_covariantDerivative g o) A
    (A.contMDiff.of_le (by simp)) x
  refine (congrArg (fun T :
      (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
        TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ =>
      LinearMap.trace ℝ _ T.toLinearMap) hp.symm).trans ?_
  change LinearMap.trace ℝ _ (rawBundleEndomorphismConnLap g
    ((LeviCivita g).alternating 2) B x).toLinearMap = 0
  rw [trace_rawTwoFormEndomorphismConnLap]
  have hz : (fun y => LinearMap.trace ℝ
      (TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ) (B y).toLinearMap) = 0 :=
    funext (trace_inserted_potential_zero g o)
  rw [hz]
  exact rawBundleConnLap_eq_zero_of_eventually_zero g
    (CovariantDerivative.trivial 𝓘(ℝ, Euclidean4) M ℝ)
    (0 : ContMDiffSection 𝓘(ℝ, Euclidean4) ℝ ∞ (Bundle.Trivial M ℝ))
    isOpen_univ (Set.mem_univ x) (fun _ _ => rfl)

end IndexTheory.MetricCurvature4
