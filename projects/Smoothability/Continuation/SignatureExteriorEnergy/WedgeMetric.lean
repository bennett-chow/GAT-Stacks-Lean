import Continuation.SignatureExteriorEnergy.MetricPairing
import Continuation.SignatureExteriorEnergy.OneThreeWedge
import Continuation.SignatureTwoFormCoordinates.WedgeComparison

/-! Original metric Hodge stars pair with the original wedge on one-, two- and three-forms. -/
noncomputable section
open Manifold DifferentialGeometry ContinuousAlternatingMap
open DifferentialGeometry.Tensor0SBundle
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

private theorem sum_fin_one {ι : Type*} [Fintype ι] {A : Type*} [AddCommMonoid A]
    (f : (Fin 1 → ι) → A) : (∑ u, f u) = ∑ i : ι, f (fun _ => i) := by
  classical
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) f (fun i : ι => f (fun _ => i))]
  intro u
  congr 1
  funext a
  simpa [Equiv.funUnique] using congrArg u (Subsingleton.elim a (0 : Fin 1))

private theorem metricExteriorInnerAt_one
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (α β : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x α β = ∑ i : Fin 4, α ![b i] * β ![b i] := by
  have h := factorial_mul_metricExteriorInnerAt g x b hb α β
  rw [sum_fin_one] at h
  simp only [Nat.factorial_one, Nat.cast_one, one_mul] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  have he : (fun _ : Fin 1 => b i) = ![b i] := by
    funext j
    fin_cases j
    rfl
  rw [he]

private theorem volume_eq_det {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : Module.Basis (Fin 4) ℝ V) (vol : V [⋀^Fin 4]→L[ℝ] ℝ)
    (hv : vol b = 1) (v : Fin 4 → V) : vol v = b.det v := by
  have h := congrArg (fun A => A v) (vol.toAlternatingMap.eq_smul_basis_det b)
  change vol v = vol b * b.det v at h
  simpa only [hv, one_mul] using h

/-- A one-form wedged with the metric star of a one-form is its exterior inner
product times metric volume. -/
theorem wedge_metricHodgeStarOneForm_apply
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α β : DifferentialForm I M 1) (x : M) :
    wedgeProduct (α x) (metricHodgeStarOneForm g o β x) (ContinuousLinearMap.mul ℝ ℝ) =
      metricExteriorInnerAt g x (α x) (β x) • metricVolumeFormAt g o x := by
  obtain ⟨b, hb, hp⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply sub_eq_zero.mp
  apply (AlternatingMap.map_basis_eq_zero_iff b _).mp
  change wedgeProduct (α x) (metricHodgeStarOneForm g o β x) (ContinuousLinearMap.mul ℝ ℝ) b -
    metricExteriorInnerAt g x (α x) (β x) * metricVolumeFormAt g o x b = 0
  rw [metricVolumeFormAt_apply_basis g o x b hb hp, mul_one, sub_eq_zero,
    wedge_one_three_apply, metricExteriorInnerAt_one g x b hb]
  simp_rw [metricHodgeStarOneForm_apply_orthonormal g o β x b hb,
    volume_eq_det b _ (metricVolumeFormAt_apply_basis g o x b hb hp)]
  simp [Fin.sum_univ_succ, Module.Basis.det_apply, Module.Basis.toMatrix_apply,
    Module.Basis.repr_self, Matrix.det_succ_row_zero, Fin.succAbove]
  ring


/-- The smooth one-form star is an isometry for the canonical exterior metrics. -/
theorem metricExteriorInnerAt_hodgeStarOneForm
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α β : DifferentialForm I M 1) (x : M) :
    metricExteriorInnerAt g x (metricHodgeStarOneForm g o α x)
      (metricHodgeStarOneForm g o β x) = metricExteriorInnerAt g x (α x) (β x) := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  obtain ⟨b, hb, hp⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
  let e := b.toOrthonormalBasis (orthonormal_iff_ite.mpr hb)
  have hv : metricExteriorVolume g o x e.toBasis.topVector = 1 := by
    simpa only [e, Module.Basis.toBasis_toOrthonormalBasis] using
      metricExteriorVolume_topVector g o x b hb hp
  rw [metricHodgeStarOneForm_apply, metricHodgeStarOneForm_apply]
  unfold metricExteriorInnerAt
  erw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
  have hn : ‖(metricExteriorVolume g o x).toLinearMap.toContinuousLinearMap‖ = 1 := by
    rw [exteriorPower.norm_volume_eq_norm_apply_topVector e
      (metricExteriorVolume g o x).toLinearMap]
    change ‖metricExteriorVolume g o x e.toBasis.topVector‖ = 1
    rw [hv, norm_one]
  have h := exteriorPower.hodgeStar_inner_map (k := 1) (l := 3)
    (metricExteriorVolume g o x) o.dimension_eq.symm
    ((exteriorPower.musicalEquiv 1).symm (α x)) ((exteriorPower.musicalEquiv 1).symm (β x))
  rw [hn, one_pow, one_mul] at h
  have hB : innerₗ (TangentSpace I x) = tangentFlatLinear g x := by
    ext a c
    rfl
  simpa only [hB] using h

/-- A two-form wedged with metric star is its canonical exterior inner product
 times metric volume. -/
theorem wedge_metricHodgeStarTwoForm_apply
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α β : DifferentialForm I M 2) (x : M) :
    wedgeProduct (α x) (metricHodgeStarTwoForm g o β x) (ContinuousLinearMap.mul ℝ ℝ) =
      metricExteriorInnerAt g x (α x) (β x) • metricVolumeFormAt g o x := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  have h := metric_wedge_musical_hodgeStar_eq_inner_smul_volume g o x
    ((exteriorPower.musicalEquiv 2).symm (α x))
    ((exteriorPower.musicalEquiv 2).symm (β x))
  erw [ContinuousLinearEquiv.apply_symm_apply] at h
  rw [metricHodgeStarTwoForm_apply]
  exact h


/-- The smooth two-form star is an isometry for the canonical exterior metric. -/
theorem metricExteriorInnerAt_hodgeStarTwoForm
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α β : DifferentialForm I M 2) (x : M) :
    metricExteriorInnerAt g x (metricHodgeStarTwoForm g o α x)
      (metricHodgeStarTwoForm g o β x) = metricExteriorInnerAt g x (α x) (β x) := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  let S := exteriorPower.hodgeStar (k := 2) (l := 2) (tangentFlatLinear g x)
    (tangentFlatEquiv g x).bijective (metricExteriorVolume g o x) o.dimension_eq.symm
  let u := (exteriorPower.musicalEquiv 2).symm (α x)
  let v := (exteriorPower.musicalEquiv 2).symm (β x)
  have h := metric_hodgeStar_isSymmetric g o x u (S v)
  change ⟪S u, S v⟫ = ⟪u, S (S v)⟫ at h
  have hs : S (S v) = v := metric_hodgeStar_apply_twice g o x v
  rw [hs] at h
  rw [metricHodgeStarTwoForm_apply, metricHodgeStarTwoForm_apply]
  unfold metricExteriorInnerAt
  erw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
  exact h

omit [FiniteDimensional ℝ E] in
private theorem form_neg_apply {k : ℕ} (α : DifferentialForm I M k) (x : M) :
    (-α) x = -(α x) := rfl

/-- The smooth three-form star preserves the canonical exterior inner product. -/
theorem metricExteriorInnerAt_hodgeStarThreeForm
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α β : DifferentialForm I M 3) (x : M) :
    metricExteriorInnerAt g x (metricHodgeStarThreeForm g o α x)
      (metricHodgeStarThreeForm g o β x) = metricExteriorInnerAt g x (α x) (β x) := by
  have h := metricExteriorInnerAt_hodgeStarOneForm g o
    (metricHodgeStarThreeForm g o α) (metricHodgeStarThreeForm g o β) x
  rw [metricHodgeStarOneForm_threeForm, metricHodgeStarOneForm_threeForm] at h
  simp only [form_neg_apply, metricExteriorInnerAt_neg_neg] at h
  exact h.symm

/-- A three-form wedged with metric star is its exterior inner product times
metric volume, with the same normalization as the other degrees. -/
theorem wedge_metricHodgeStarThreeForm_apply
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α β : DifferentialForm I M 3) (x : M) :
    wedgeProduct (α x) (metricHodgeStarThreeForm g o β x) (ContinuousLinearMap.mul ℝ ℝ) =
      metricExteriorInnerAt g x (α x) (β x) • metricVolumeFormAt g o x := by
  let U := metricHodgeStarThreeForm g o α
  let V := metricHodgeStarThreeForm g o β
  have ha : metricHodgeStarOneForm g o U x = -(α x) := by
    exact congrArg (fun η : DifferentialForm I M 3 => η x)
      (metricHodgeStarOneForm_threeForm g o α)
  have he (v : Fin 4 → TangentSpace I x) :
      wedgeProduct (α x) (V x) (ContinuousLinearMap.mul ℝ ℝ) v =
        -wedgeProduct (V x) (α x) (ContinuousLinearMap.mul ℝ ℝ) v := by
    rw [wedgeProduct_eq_pairedWedge, wedgeProduct_eq_pairedWedge]
    have hv : v ∘ Fin.cast (Nat.add_comm 1 3) = v := rfl
    have h := pairedWedge_comm (ContinuousLinearMap.mul ℝ ℝ).continuous₂
      (fun a b : ℝ => mul_comm a b) (α x) (V x) v
    simpa only [hv, show (-1 : ℝ) ^ (3 * 1) = -1 by norm_num, neg_one_smul] using h
  have hneg : wedgeProduct (V x) (-(α x)) (ContinuousLinearMap.mul ℝ ℝ) =
      -wedgeProduct (V x) (α x) (ContinuousLinearMap.mul ℝ ℝ) := by
    rw [wedgeProduct_eq_pairedWedge, wedgeProduct_eq_pairedWedge]
    simpa only [neg_one_smul] using pairedWedge_smul_right (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (-1 : ℝ) (V x) (α x)
  have heq : wedgeProduct (α x) (V x) (ContinuousLinearMap.mul ℝ ℝ) =
      wedgeProduct (V x) (metricHodgeStarOneForm g o U x) (ContinuousLinearMap.mul ℝ ℝ) := by
    rw [ha, hneg]
    ext v
    exact he v
  rw [show metricHodgeStarThreeForm g o β x = V x from rfl, heq]
  rw [wedge_metricHodgeStarOneForm_apply]
  exact congrArg (fun c : ℝ => c • metricVolumeFormAt g o x)
    ((metricExteriorInnerAt_hodgeStarThreeForm g o β α x).trans
      (metricExteriorInnerAt_symm g x _ _))

end IndexTheory
