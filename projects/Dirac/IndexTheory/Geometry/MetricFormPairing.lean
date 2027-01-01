import IndexTheory.Geometry.SmoothMetricHodgeStarOdd
import IndexTheory.Algebra.OneThreeWedge
import IndexTheory.Algebra.ExteriorHodgeIsometry
import DifferentialGeometry.Geometry.Metric.BundleAlternating

noncomputable section
open Manifold DifferentialGeometry ContinuousAlternatingMap
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

namespace IndexTheory


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- The canonical exterior inner product on covariant alternating tensors,
transported through the musical equivalence for the actual metric. -/
def metricExteriorInnerAt {k : ℕ} (g : SmoothRiemannianMetric I M) (x : M)
    (α β : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) : ℝ := by
  letI : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  letI : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  exact ⟪(exteriorPower.musicalEquiv k).symm α, (exteriorPower.musicalEquiv k).symm β⟫

theorem metricExteriorInnerAt_symm {k : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M)
    (α β : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x α β = metricExteriorInnerAt g x β α := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  unfold metricExteriorInnerAt
  exact real_inner_comm _ _

@[simp] theorem metricExteriorInnerAt_neg_neg {k : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M)
    (α β : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x (-α) (-β) = metricExteriorInnerAt g x α β := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  unfold metricExteriorInnerAt
  simp only [map_neg, inner_neg_left, inner_neg_right, neg_neg]

theorem metricExteriorInnerAt_add_left {k : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M)
    (α β γ : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x (α + β) γ =
      metricExteriorInnerAt g x α γ + metricExteriorInnerAt g x β γ := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  unfold metricExteriorInnerAt
  simp only [map_add, inner_add_left]

theorem metricExteriorInnerAt_smul_left {k : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M) (c : ℝ)
    (α β : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x (c • α) β = c * metricExteriorInnerAt g x α β := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  unfold metricExteriorInnerAt
  simp only [map_smul, real_inner_smul_left]

@[simp] theorem metricExteriorInnerAt_zero_left {k : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M)
    (α : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x 0 α = 0 := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  unfold metricExteriorInnerAt
  simp only [_root_.map_zero, inner_zero_left]

theorem metricExteriorInnerAt_self_nonneg {k : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M)
    (α : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    0 ≤ metricExteriorInnerAt g x α α := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  unfold metricExteriorInnerAt
  exact real_inner_self_nonneg

@[simp] theorem metricExteriorInnerAt_self_eq_zero {k : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M)
    (α : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x α α = 0 ↔ α = 0 := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  unfold metricExteriorInnerAt
  rw [inner_self_eq_zero]
  exact (exteriorPower.musicalEquiv k).symm.map_eq_zero_iff

/-- The exterior inner product is the ordered-tuple contraction divided by `k!`. -/
theorem factorial_mul_metricExteriorInnerAt {k : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (α β : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    (k.factorial : ℝ) * metricExteriorInnerAt g x α β =
      ∑ j : Fin k → ι, α (fun i => b (j i)) * β (fun i => b (j i)) := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  let e := b.toOrthonormalBasis (orthonormal_iff_ite.mpr hb)
  simpa only [metricExteriorInnerAt, e, Module.Basis.coe_toOrthonormalBasis] using
    (exteriorPower.sum_mul_eq_factorial_mul_inner k e α β).symm

private theorem metricExteriorInnerAt_one
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (α β : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x α β = ∑ i : Fin 4, α ![b i] * β ![b i] := by
  have h := factorial_mul_metricExteriorInnerAt g x b hb α β
  rw [DifferentialGeometry.Tensor0SBundle.sum_fin_one_fun] at h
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
    rw [exteriorPower.norm_volume_eq_norm_apply_topVector e (metricExteriorVolume g o x).toLinearMap]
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
    (-α) x = -(α x) := by
  apply ContinuousAlternatingMap.ext
  intro v
  change (-1 : ℝ) * α x v = -(α x v)
  ring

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
  have hcomm := wedge_antisymm (α x) (metricHodgeStarThreeForm g o β x)
  have hfin : (Fin.finAddCongr (m := 1) (n := 3)) = Equiv.refl (Fin 4) := by
    ext i
    rfl
  have ha : metricHodgeStarOneForm g o (metricHodgeStarThreeForm g o α) x = -(α x) := by
    rw [metricHodgeStarOneForm_threeForm, form_neg_apply]
  calc
    _ = -wedgeProduct (metricHodgeStarThreeForm g o β x) (α x)
        (ContinuousLinearMap.mul ℝ ℝ) := by
      simpa only [hfin, domDomCongr_refl, show (-1 : ℝ) ^ (3 * 1) = -1 by norm_num,
        neg_one_smul] using hcomm
    _ = wedgeProduct (metricHodgeStarThreeForm g o β x)
        (metricHodgeStarOneForm g o (metricHodgeStarThreeForm g o α) x)
        (ContinuousLinearMap.mul ℝ ℝ) := by
      rw [ha]
      exact (map_neg ((wedgeProductL (ContinuousLinearMap.mul ℝ ℝ))
        (metricHodgeStarThreeForm g o β x)) (α x)).symm
    _ = metricExteriorInnerAt g x (metricHodgeStarThreeForm g o β x)
        (metricHodgeStarThreeForm g o α x) • metricVolumeFormAt g o x :=
      wedge_metricHodgeStarOneForm_apply g o (metricHodgeStarThreeForm g o β)
        (metricHodgeStarThreeForm g o α) x
    _ = _ := by
      rw [metricExteriorInnerAt_hodgeStarThreeForm, metricExteriorInnerAt_symm]

end IndexTheory

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- The canonical exterior inner product is the inherited alternating tensor
inner product divided by the degree factorial. -/
theorem metricExteriorInnerAt_eq_inv_factorial_alternatingInner {k : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M)
    (α β : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    letI : ∀ y : M, NormedAddCommGroup (TangentSpace I y) :=
      fun y => (tangentMetricData g y).metric.toNormedAddCommGroupOfTopology
    letI : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) :=
      fun y => (tangentMetricData g y).metric.toInnerProductSpaceOfTopology
    metricExteriorInnerAt g x α β = (k.factorial : ℝ)⁻¹ *
      (Bundle.alternatingRiemannianMetric (F := E) (TangentSpace I) k).inner x α β := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) :=
    fun y => (tangentMetricData g y).metric.toNormedAddCommGroupOfTopology
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) :=
    fun y => (tangentMetricData g y).metric.toInnerProductSpaceOfTopology
  rw [Bundle.alternatingRiemannianMetric_inner_eq_factorial_mul_exterior_inner]
  change _ = (k.factorial : ℝ)⁻¹ * ((k.factorial : ℝ) * metricExteriorInnerAt g x α β)
  rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast k.factorial_ne_zero), one_mul]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- The canonical exterior inner product of smooth forms is smooth in every degree. -/
theorem contMDiff_metricExteriorInnerAt {k : ℕ} (g : SmoothRiemannianMetric I M)
    (α β : DifferentialForm I M k) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => metricExteriorInnerAt g x (α x) (β x)) := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) :=
    fun y => (tangentMetricData g y).metric.toNormedAddCommGroupOfTopology
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) :=
    fun y => (tangentMetricData g y).metric.toInnerProductSpaceOfTopology
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  have hi := (Bundle.contMDiff_alternatingRiemannianMetric_inner
    (IB := I) (n := ∞) (F := E) (TangentSpace I) k).clm_bundle_apply₂ α.contMDiff β.contMDiff
  have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x =>
      (Bundle.alternatingRiemannianMetric (F := E) (TangentSpace I) k).inner x (α x) (β x)) := by
    intro x
    have hx := hi x
    simp only [Bundle.contMDiffAt_totalSpace] at hx
    exact hx.2
  convert (contMDiff_const.mul hs) using 1
  funext x
  exact metricExteriorInnerAt_eq_inv_factorial_alternatingInner g x (α x) (β x)

end IndexTheory
