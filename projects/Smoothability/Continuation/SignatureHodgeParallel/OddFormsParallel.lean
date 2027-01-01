import Continuation.SignatureHodgeParallel.TwoFormParallel

/-! Covariant differentiation of the original smooth Hodge stars in odd degrees. -/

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

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

private def parallelStarOneSlots : Equiv.Perm (Fin 5) where
  toFun := ![0, 2, 3, 4, 1]
  invFun := ![0, 4, 1, 2, 3]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def parallelStarThreeSlots : Equiv.Perm (Fin 7) where
  toFun := ![0, 2, 4, 6, 1, 3, 5]
  invFun := ![0, 4, 1, 5, 2, 6, 3]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def parallelStarInput {k : ℕ} (e : Equiv.Perm (Fin (4 + k)))
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M k) :
    Tensor0SField (I := I) (M := M) (n := ∞) (4 + k) := by
  letI : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  exact Tensor0SField.domDomCongr ∞ e
    (tensor0SFieldProduct ∞
      (⟨fun x => (metricVolumeForm g o x).toContinuousMultilinearMap,
        (metricVolumeForm g o).contMDiff.alternating_bundle_toMultilinear⟩)
      (⟨fun x => (α x).toContinuousMultilinearMap,
        α.contMDiff.alternating_bundle_toMultilinear⟩))

private def parallelStarOneTensor (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (α : DifferentialForm I M 1) :
    Tensor0SField (I := I) (M := M) (n := ∞) 3 :=
  metricTraceFirstTwoField g (parallelStarInput parallelStarOneSlots g o α)

private def parallelStarThreeTensor (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (α : DifferentialForm I M 3) :
    Tensor0SField (I := I) (M := M) (n := ∞) 1 :=
  (1 / 6 : ℝ) • metricTraceFirstTwoField (s := 1) g
    (metricTraceFirstTwoField (s := 3) g
      (metricTraceFirstTwoField (s := 5) g
        (parallelStarInput (k := 3) parallelStarThreeSlots g o α)))

private theorem parallelStarOneTensor_apply
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 1) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : Fin 3 → TangentSpace I x) :
    parallelStarOneTensor g o α x v =
      ∑ i, metricVolumeFormAt g o x (Fin.cons (b i) v) * α x ![b i] := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  rw [parallelStarOneTensor, metricTraceFirstTwoField_apply_orthonormal g x _ b hb]
  apply Finset.sum_congr rfl
  intro i _
  rw [parallelStarInput, Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply]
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
    fin_cases k
    rfl

private theorem parallelStarThreeTensor_apply
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 3) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : Fin 1 → TangentSpace I x) :
    parallelStarThreeTensor g o α x v =
      (1 / 6 : ℝ) * ∑ k, ∑ j, ∑ i,
        metricVolumeFormAt g o x ![b i, b j, b k, v 0] * α x ![b i, b j, b k] := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  change (1 / 6 : ℝ) * (metricTraceFirstTwoField (s := 1) g
    (metricTraceFirstTwoField (s := 3) g
      (metricTraceFirstTwoField (s := 5) g
        (parallelStarInput (k := 3) parallelStarThreeSlots g o α)))) x v = _
  congr 1
  rw [metricTraceFirstTwoField_apply_orthonormal g x _ b hb]
  apply Finset.sum_congr rfl
  intro k _
  rw [metricTraceFirstTwoField_apply_orthonormal g x _ b hb]
  apply Finset.sum_congr rfl
  intro j _
  rw [metricTraceFirstTwoField_apply_orthonormal g x _ b hb]
  apply Finset.sum_congr rfl
  intro i _
  rw [parallelStarInput, Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply]
  change Bundle.continuousMultilinearMap.productFun _ _ _ = _
  rw [Bundle.continuousMultilinearMap.product_fun_apply]
  congr 1
  · change metricVolumeForm g o x _ = _
    rw [metricVolumeForm_apply]
    congr 1
    funext a
    fin_cases a <;> rfl
  · change α x _ = _
    congr 1
    funext a
    fin_cases a <;> rfl

private theorem metricHodgeStarOneForm_toMultilinear
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 1) :
    AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) (metricHodgeStarOneForm g o α) =
        parallelStarOneTensor g o α := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousMultilinearMap.ext
  intro v
  obtain ⟨b, hb, _⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
  exact (metricHodgeStarOneForm_apply_orthonormal g o α x b hb v).trans
    (parallelStarOneTensor_apply g o α x b hb v).symm

private theorem metricHodgeStarThreeForm_toMultilinear
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 3) :
    AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) (metricHodgeStarThreeForm g o α) =
        parallelStarThreeTensor g o α := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousMultilinearMap.ext
  intro v
  obtain ⟨b, hb, _⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
  exact (metricHodgeStarThreeForm_apply_orthonormal g o α x b hb v).trans
    (parallelStarThreeTensor_apply g o α x b hb v).symm

open DifferentialGeometry.Geometry.Connection
variable [T2Space M]

/-- Parallelism of the original one-form Hodge star, in its actual metric contraction. -/
theorem metricHodgeStarOneForm_totalNabla_apply_orthonormal
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 1) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (X : TangentSpace I x) (v : Fin 3 → TangentSpace I x) :
    totalNabla0SFun 3 (LeviCivita g)
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) (metricHodgeStarOneForm g o α)) x (Fin.cons X v) =
      ∑ i, metricVolumeFormAt g o x (Fin.cons (b i) v) *
        totalNabla0SFun 1 (LeviCivita g)
          (AlternatingSection.toMultilinearSection (IB := I) (F := E)
            (E := (TangentSpace I : M → Type _)) α) x (Fin.cons X ![b i]) := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  rw [metricHodgeStarOneForm_toMultilinear, parallelStarOneTensor,
    nabla_metricTraceFirstTwo0S_orthonormal (LeviCivita g) g
      (leviCivitaConnectionOfMetric_isMetricCompatible g) x _ b hb]
  apply Finset.sum_congr rfl
  intro i _
  rw [parallelStarInput, totalNabla0SFun_domDomCongr_apply]
  conv_lhs =>
    arg 2
    equals Fin.cons X ![b i, v 0, v 1, v 2, b i] =>
      funext k
      fin_cases k <;> rfl
  change totalNabla0SFun 5 (LeviCivita g)
    (tensor0SFieldProduct ∞ (AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) (metricVolumeForm g o))
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α))
      x (Fin.cons X ![b i, v 0, v 1, v 2, b i]) = _
  erw [totalNabla0SFun_product_apply (s := 4) (q := 1)
    (LeviCivita g), metricVolumeForm_totalNabla_eq_zero]
  simp only [_root_.zero_apply, zero_mul, zero_add]
  have hhead : ![b i, v 0, v 1, v 2, b i] ∘ Fin.castAdd 1 = Fin.cons (b i) v := by
    funext k
    fin_cases k <;> rfl
  have htail : ![b i, v 0, v 1, v 2, b i] ∘ Fin.natAdd 4 = ![b i] := by
    funext k
    fin_cases k
    rfl
  rw [hhead, htail]
  change metricVolumeForm g o x (Fin.cons (b i) v) * _ = _
  rw [metricVolumeForm_apply]

/-- Parallelism of the original three-form Hodge star, with its one-sixth normalization. -/
theorem metricHodgeStarThreeForm_totalNabla_apply_orthonormal
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 3) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (X : TangentSpace I x) (v : Fin 1 → TangentSpace I x) :
    totalNabla0SFun 1 (LeviCivita g)
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) (metricHodgeStarThreeForm g o α)) x (Fin.cons X v) =
      (1 / 6 : ℝ) * ∑ k, ∑ j, ∑ i, metricVolumeFormAt g o x ![b i, b j, b k, v 0] *
        totalNabla0SFun 3 (LeviCivita g)
          (AlternatingSection.toMultilinearSection (IB := I) (F := E)
            (E := (TangentSpace I : M → Type _)) α) x (Fin.cons X ![b i, b j, b k]) := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  rw [metricHodgeStarThreeForm_toMultilinear, parallelStarThreeTensor,
    totalNabla0SFun_smul, Tensor0SSpace.smul_apply]
  change (1 / 6 : ℝ) * _ = _
  congr 1
  rw [nabla_metricTraceFirstTwo0S_orthonormal (LeviCivita g) g
    (leviCivitaConnectionOfMetric_isMetricCompatible g) x _ b hb]
  apply Finset.sum_congr rfl
  intro k _
  rw [nabla_metricTraceFirstTwo0S_orthonormal (LeviCivita g) g
    (leviCivitaConnectionOfMetric_isMetricCompatible g) x _ b hb]
  apply Finset.sum_congr rfl
  intro j _
  rw [nabla_metricTraceFirstTwo0S_orthonormal (LeviCivita g) g
    (leviCivitaConnectionOfMetric_isMetricCompatible g) x _ b hb]
  apply Finset.sum_congr rfl
  intro i _
  rw [parallelStarInput, totalNabla0SFun_domDomCongr_apply]
  conv_lhs =>
    arg 2
    equals Fin.cons X ![b i, b j, b k, v 0, b i, b j, b k] =>
      funext a
      fin_cases a <;> rfl
  change totalNabla0SFun 7 (LeviCivita g)
    (tensor0SFieldProduct ∞ (AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) (metricVolumeForm g o))
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α))
      x (Fin.cons X ![b i, b j, b k, v 0, b i, b j, b k]) = _
  erw [totalNabla0SFun_product_apply (s := 4) (q := 3)
    (LeviCivita g), metricVolumeForm_totalNabla_eq_zero]
  simp only [_root_.zero_apply, zero_mul, zero_add]
  have hhead : ![b i, b j, b k, v 0, b i, b j, b k] ∘ Fin.castAdd 3 =
      ![b i, b j, b k, v 0] := by
    funext a
    fin_cases a <;> rfl
  have htail : ![b i, b j, b k, v 0, b i, b j, b k] ∘ Fin.natAdd 4 =
      ![b i, b j, b k] := by
    funext a
    fin_cases a <;> rfl
  rw [hhead, htail]
  change metricVolumeForm g o x ![b i, b j, b k, v 0] * _ = _
  rw [metricVolumeForm_apply]

end IndexTheory
