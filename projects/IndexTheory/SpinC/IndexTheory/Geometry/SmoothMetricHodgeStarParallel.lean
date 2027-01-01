import IndexTheory.Geometry.SmoothMetricHodgeStar
import IndexTheory.Integration.MetricVolumeCovariant
import IndexTheory.Tensor.TensorProductNabla
import DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.Linearity
import DifferentialGeometry.Geometry.Connection.TensorNabla.TotalPullback
import DifferentialGeometry.Geometry.Connection.TensorNabla.Alternating

/-! # Parallelness of the canonical metric Hodge star on two-forms -/

noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

private def starContractionSlots : Equiv.Perm (Fin 6) where
  toFun := ![4, 5, 0, 2, 1, 3]
  invFun := ![2, 4, 3, 5, 0, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def starContractionInput (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (α : DifferentialForm I M 2) :
    Tensor0SField (I := I) (M := M) (n := ∞) 6 := by
  letI : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  exact Tensor0SField.domDomCongr ∞ starContractionSlots
    (tensor0SFieldProduct ∞
      (⟨fun x => (metricVolumeForm g o x).toContinuousMultilinearMap,
        (metricVolumeForm g o).contMDiff.alternating_bundle_toMultilinear⟩)
      (⟨fun x => (α x).toContinuousMultilinearMap,
        α.contMDiff.alternating_bundle_toMultilinear⟩))

private def starContractionTensor (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (α : DifferentialForm I M 2) :
    Tensor0SField (I := I) (M := M) (n := ∞) 2 :=
  (1 / 2 : ℝ) • metricTraceFirstTwoField g
    (metricTraceFirstTwoField g (starContractionInput g o α))

private theorem traceFirstTwo_apply_orthonormal {s : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : Tensor0SField (I := I) (M := M) (n := ∞) (s + 2))
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : Fin s → TangentSpace I x) :
    metricTraceFirstTwoField g A x v =
      ∑ i, A x (Fin.cons (b i) (Fin.cons (b i) v)) := by
  rw [metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis g b _ (metricInverseInBasis_of_orthonormal g b hb)]
  simp [metricTrace0S2InBasis, identityInvMetric, diagonalInvMetric]
  rfl

private theorem starContractionTensor_apply_orthonormal
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : Fin 2 → TangentSpace I x) :
    starContractionTensor g o α x v =
      (1 / 2 : ℝ) * ∑ j, ∑ i,
        metricVolumeFormAt g o x ![v 0, v 1, b i, b j] * α x ![b i, b j] := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  change (1 / 2 : ℝ) * (metricTraceFirstTwoField g
    (metricTraceFirstTwoField g (starContractionInput g o α))) x v = _
  congr 1
  rw [traceFirstTwo_apply_orthonormal g x _ b hb]
  apply Finset.sum_congr rfl
  intro j _
  rw [traceFirstTwo_apply_orthonormal g x _ b hb]
  apply Finset.sum_congr rfl
  intro i _
  rw [starContractionInput, Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply]
  change Bundle.continuousMultilinearMap.productFun _ _ _ = _
  rw [Bundle.continuousMultilinearMap.product_fun_apply]
  congr 1
  · change metricVolumeForm g o x _ = _
    rw [metricVolumeForm_apply]
    congr 1
    funext k
    fin_cases k <;> rfl
  · change α x _ = _
    congr 1
    funext k
    fin_cases k <;> rfl


private theorem metricHodgeStarTwoForm_toMultilinear
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) :
    AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) (metricHodgeStarTwoForm g o α) =
        starContractionTensor g o α := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousMultilinearMap.ext
  intro v
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  exact (metricHodgeStarTwoForm_apply_orthonormal g o α x b hb v).trans
    (starContractionTensor_apply_orthonormal g o α x b hb v).symm

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Geodesic
variable [T2Space M] [I.Boundaryless]

omit [I.Boundaryless] in
private theorem totalNabla_trace_orthonormal {s : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : Tensor0SField (I := I) (M := M) (n := ∞) (s + 2))
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (X : TangentSpace I x) (v : Fin s → TangentSpace I x) :
    totalNabla0SFun s (LeviCivita g) (metricTraceFirstTwoField g A) x (Fin.cons X v) =
      ∑ i, totalNabla0SFun (s + 2) (LeviCivita g) A x
        (Fin.cons X (Fin.cons (b i) (Fin.cons (b i) v))) := by
  rw [nabla_metricTraceFirstTwo0S (LeviCivita g) g
    (leviCivitaConnectionOfMetric_isMetricCompatible g) A b _
    (metricInverseInBasis_of_orthonormal g b hb)]
  simp [identityInvMetric, diagonalInvMetric]
  rfl

private theorem metricHodgeStarTwoForm_totalNabla_apply_orthonormal
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (X : TangentSpace I x) (v : Fin 2 → TangentSpace I x) :
    totalNabla0SFun 2 (LeviCivita g)
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) (metricHodgeStarTwoForm g o α)) x (Fin.cons X v) =
      (1 / 2 : ℝ) * ∑ j, ∑ i, metricVolumeFormAt g o x ![v 0, v 1, b i, b j] *
        totalNabla0SFun 2 (LeviCivita g)
          (AlternatingSection.toMultilinearSection (IB := I) (F := E)
            (E := (TangentSpace I : M → Type _)) α) x (Fin.cons X ![b i, b j]) := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  rw [metricHodgeStarTwoForm_toMultilinear, starContractionTensor,
    totalNabla0SFun_smul, Tensor0SSpace.smul_apply]
  change (1 / 2 : ℝ) * _ = _
  congr 1
  rw [totalNabla_trace_orthonormal g x _ b hb]
  apply Finset.sum_congr rfl
  intro j _
  rw [totalNabla_trace_orthonormal g x _ b hb]
  apply Finset.sum_congr rfl
  intro i _
  rw [starContractionInput, totalNabla0SFun_domDomCongr, Tensor0SSpace.domDomCongr_apply]
  conv_lhs =>
    arg 2
    equals Fin.cons X ![v 0, v 1, b i, b j, b i, b j] =>
      funext k
      fin_cases k <;> rfl
  change totalNabla0SFun 6 (LeviCivita g)
    (tensor0SFieldProduct ∞ (AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) (metricVolumeForm g o))
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α))
      x (Fin.cons X ![v 0, v 1, b i, b j, b i, b j]) = _
  erw [totalNabla0SFun_product_apply (s := 4) (q := 2)
    (LeviCivita g) (metricCov_smooth g), metricVolumeForm_totalNabla_eq_zero]
  simp only [zero_apply, zero_mul, zero_add]
  have hhead : ![v 0, v 1, b i, b j, b i, b j] ∘ Fin.castAdd 2 =
      ![v 0, v 1, b i, b j] := by
    funext k
    fin_cases k <;> rfl
  have htail : ![v 0, v 1, b i, b j, b i, b j] ∘ Fin.natAdd 4 =
      ![b i, b j] := by
    funext k
    fin_cases k <;> rfl
  rw [hhead, htail]
  change metricVolumeForm g o x ![v 0, v 1, b i, b j] * _ = _
  rw [metricVolumeForm_apply]

omit [I.Boundaryless] in
private theorem totalNabla_form_apply
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 2)
    (x : M) (X : TangentSpace I x) (v : Fin 2 → TangentSpace I x) :
    totalNabla0SFun 2 (LeviCivita g)
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α) x (Fin.cons X v) =
      (LeviCivita g).alternating 2 (fun y => α y) x X v := by
  erw [totalNabla0SFun_apply_eq_multilinear]
  change (LeviCivita g).multilinear 2 (fun y => (α y).toContinuousMultilinearMap) x X v =
    ((LeviCivita g).alternating 2 (fun y => α y) x X).toContinuousMultilinearMap v
  rw [CovariantDerivative.alternating_toMultilinear (LeviCivita g) 2 α.mdifferentiableAt X]

/-- On a boundaryless manifold the canonical Hodge star is parallel for the
Levi–Civita connection: taking
the covariant derivative of its smooth two-form output equals the canonical
metric star of the covariant derivative of the input. -/
theorem metricHodgeStarTwoForm_covariantDerivative
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) (x : M) (X : TangentSpace I x) :
    let D := (LeviCivita g).alternating 2
    letI : NormedAddCommGroup (TangentSpace I x) :=
      (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
    letI : InnerProductSpace ℝ (TangentSpace I x) :=
      (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
    D (fun y => metricHodgeStarTwoForm g o α y) x X =
      exteriorPower.musicalEquiv 2
        (exteriorPower.hodgeStar (k := 2) (l := 2) (tangentFlatLinear g x)
          (tangentFlatEquiv g x).bijective (metricExteriorVolume g o x) o.dimension_eq.symm
          ((exteriorPower.musicalEquiv 2).symm
            (D (fun y => α y) x X))) := by
  let D := (LeviCivita g).alternating 2
  let : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
      (Module.finBasis ℝ E)).finiteDimensional_of_finite
  obtain ⟨β, hβ⟩ := ContMDiffSection.exists_eq_at (I := I)
    (F := E [⋀^Fin 2]→L[ℝ] ℝ)
    (V := fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
    (n := (⊤ : ℕ∞)) x (D (fun y => α y) x X)
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  have hs := metricHodgeStarTwoForm_apply g o β x
  rw [hβ] at hs
  change D (fun y => metricHodgeStarTwoForm g o α y) x X = _
  erw [← hs]
  apply ContinuousAlternatingMap.ext
  intro v
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  rw [metricHodgeStarTwoForm_apply_orthonormal g o β x b hb, hβ]
  have hd := metricHodgeStarTwoForm_totalNabla_apply_orthonormal g o α x b hb X v
  rw [totalNabla_form_apply] at hd
  simp_rw [totalNabla_form_apply] at hd
  exact hd

end IndexTheory
