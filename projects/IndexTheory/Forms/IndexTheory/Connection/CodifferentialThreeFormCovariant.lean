import IndexTheory.Geometry.HodgeLaplacianTwoForm
import IndexTheory.Geometry.SmoothMetricHodgeStarOddParallel
import IndexTheory.Connection.AlternatingCovariantDerivative
import IndexTheory.Connection.ExteriorDerivativeCovariant

noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

private theorem volume_complementary_basis
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation x) (r i : Fin 4) :
    metricVolumeFormAt g o x (Fin.cons (b i) (r.removeNth b)) =
      if i = r then (-1 : ℝ) ^ (r : ℕ) else 0 := by
  classical
  change metricVolumeFormAt g o x (Matrix.vecCons (b i) (r.removeNth b)) = _
  rw [← ContinuousAlternatingMap.neg_one_pow_smul_map_insertNth (metricVolumeFormAt g o x) r (b i) (r.removeNth b),
    Fin.insertNth_removeNth]
  by_cases h : i = r
  · subst i
    rw [Function.update_eq_self, metricVolumeFormAt_apply_basis g o x b hON hpos]
    simp [zsmul_eq_mul]
  · have hz : metricVolumeFormAt g o x (Function.update (⇑b) r (b i)) = 0 := by
      apply (metricVolumeFormAt g o x).map_eq_zero_of_eq _ (i := r) (j := i) _ (by intro he; exact h he.symm)
      simp only [Function.update_self, Function.update_of_ne h]
    simp only [hz, smul_zero, h, ite_false]

private theorem starOne_complementary_basis
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 1) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation x) (r : Fin 4) :
    metricHodgeStarOneForm g o α x (r.removeNth b) =
      (-1 : ℝ) ^ (r : ℕ) * α x ![b r] := by
  rw [metricHodgeStarOneForm_apply_orthonormal g o α x b hON]
  simp only [volume_complementary_basis g o x b hON hpos]
  simp

private theorem starThree_basis
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (β : DifferentialForm I M 3) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation x) (r : Fin 4) :
    metricHodgeStarThreeForm g o β x ![b r] =
      (-1 : ℝ) ^ ((r : ℕ) + 1) * β x (r.removeNth b) := by
  have h := starOne_complementary_basis g o (metricHodgeStarThreeForm g o β)
    x b hON hpos r
  rw [metricHodgeStarOneForm_threeForm] at h
  simp only [DifferentialForm.neg_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, neg_one_mul] at h
  change -(β x (r.removeNth b)) =
    (-1 : ℝ) ^ (r : ℕ) * metricHodgeStarThreeForm g o β x ![b r] at h
  fin_cases r <;> norm_num at h ⊢ <;> linarith

variable [T2Space M] [I.Boundaryless]

private theorem starThree_derivative_basis
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 3) (x : M) (X : TangentSpace I x)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation x) (r : Fin 4) :
    (LeviCivita g).alternating 1 (fun y => metricHodgeStarThreeForm g o α y) x X ![b r] =
      (-1 : ℝ) ^ ((r : ℕ) + 1) *
        (LeviCivita g).alternating 3 (fun y => α y) x X (r.removeNth b) := by
  let : FiniteDimensional ℝ (E [⋀^Fin 3]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.elementaryCovectorBasis (k := 3)
      (Module.finBasis ℝ E)).finiteDimensional_of_finite
  obtain ⟨β, hβ⟩ := ContMDiffSection.exists_eq_at (I := I)
    (F := E [⋀^Fin 3]→L[ℝ] ℝ)
    (V := fun y : M => TangentSpace I y [⋀^Fin 3]→L[ℝ] ℝ)
    (n := (⊤ : ℕ∞)) x ((LeviCivita g).alternating 3 (fun y => α y) x X)
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  have he : (LeviCivita g).alternating 1
      (fun y => metricHodgeStarThreeForm g o α y) x X = metricHodgeStarThreeForm g o β x := by
    rw [metricHodgeStarThreeForm_covariantDerivative, metricHodgeStarThreeForm_apply, hβ]
  rw [he, starThree_basis g o β x b hON hpos r, hβ]

omit [T2Space M] [I.Boundaryless] in
private theorem starTwo_coordinates
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation x) :
    twoFormCoordinates (metricHodgeStarTwoForm g o α x) b =
      let a := twoFormCoordinates (α x) b
      ![a 5, -a 4, a 3, a 2, -a 1, a 0] := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  rw [metricHodgeStarTwoForm_apply]
  have hc := metric_hodgeStar_twoFormCoordinates g o x b hON hpos
    ((exteriorPower.musicalEquiv 2).symm (α x))
  unfold twoFormCoordinates at hc ⊢
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using hc

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] [IsManifold I ∞ M] in
private theorem threeForm_swap_first {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : V [⋀^Fin 3]→L[ℝ] ℝ) (a b c : V) :
    A ![b, a, c] = -A ![a, b, c] := by
  have h := A.toAlternatingMap.map_swap ![a, b, c] (show (0 : Fin 3) ≠ 1 by decide)
  have hv : ![a, b, c] ∘ Equiv.swap (0 : Fin 3) 1 = ![b, a, c] := by
    funext i
    fin_cases i <;> rfl
  simpa only [hv, ContinuousAlternatingMap.coe_toAlternatingMap] using h

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] [IsManifold I ∞ M] in
private theorem threeForm_rotate {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : V [⋀^Fin 3]→L[ℝ] ℝ) (a b c : V) :
    A ![c, a, b] = A ![a, b, c] := by
  have h := A.toAlternatingMap.map_swap ![a, b, c] (show (1 : Fin 3) ≠ 2 by decide)
  have hv : ![a, b, c] ∘ Equiv.swap (1 : Fin 3) 2 = ![a, c, b] := by
    funext i
    fin_cases i <;> rfl
  have hs : A ![a, c, b] = -A ![a, b, c] := by
    simpa only [hv, ContinuousAlternatingMap.coe_toAlternatingMap] using h
  rw [threeForm_swap_first, hs, neg_neg]

private theorem codifferentialThree_sum_basis
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 3) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation x) :
    metricCodifferentialThreeForm g o α x =
      -∑ i, ((LeviCivita g).alternating 3 (fun y => α y) x (b i)).curryLeft (b i) := by
  have hremove (r : Fin 4) : r.removeNth (⇑b) =
      ![b (r.succAbove 0), b (r.succAbove 1), b (r.succAbove 2)] := by
    funext i
    fin_cases i <;> rfl
  have hrepeat_first (A : TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ)
      (u v : TangentSpace I x) : A ![u, u, v] = 0 :=
    A.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  have hrepeat_outer (A : TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ)
      (u v : TangentSpace I x) : A ![u, v, u] = 0 :=
    A.map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)
  have h102 (A : TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ) :
      A ![b 1, b 0, b 2] = -A ![b 0, b 1, b 2] := threeForm_swap_first A _ _ _
  have h201 (A : TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ) :
      A ![b 2, b 0, b 1] = A ![b 0, b 1, b 2] := threeForm_rotate A _ _ _
  have h103 (A : TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ) :
      A ![b 1, b 0, b 3] = -A ![b 0, b 1, b 3] := threeForm_swap_first A _ _ _
  have h301 (A : TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ) :
      A ![b 3, b 0, b 1] = A ![b 0, b 1, b 3] := threeForm_rotate A _ _ _
  have h203 (A : TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ) :
      A ![b 2, b 0, b 3] = -A ![b 0, b 2, b 3] := threeForm_swap_first A _ _ _
  have h302 (A : TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ) :
      A ![b 3, b 0, b 2] = A ![b 0, b 2, b 3] := threeForm_rotate A _ _ _
  have h213 (A : TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ) :
      A ![b 2, b 1, b 3] = -A ![b 1, b 2, b 3] := threeForm_swap_first A _ _ _
  have h312 (A : TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ) :
      A ![b 3, b 1, b 2] = A ![b 1, b 2, b 3] := threeForm_rotate A _ _ _
  apply (twoFormCoordinatesEquiv b).injective
  change twoFormCoordinates (metricCodifferentialThreeForm g o α x) b =
    twoFormCoordinates (-∑ i, ((LeviCivita g).alternating 3
      (fun y => α y) x (b i)).curryLeft (b i)) b
  funext p
  rw [metricCodifferentialThreeForm_apply]
  change (-metricHodgeStarTwoForm g o
      (DifferentialForm.exteriorDerivative (metricHodgeStarThreeForm g o α))) x
        ![b (CurvatureCoordinates4.pairLeft p), b (CurvatureCoordinates4.pairRight p)] = _
  simp only [DifferentialForm.neg_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, neg_one_mul, twoFormCoordinates, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.curryLeft_apply_apply]
  have hs := congrFun (starTwo_coordinates g o
    (DifferentialForm.exteriorDerivative (metricHodgeStarThreeForm g o α)) x b hON hpos) p
  unfold twoFormCoordinates at hs
  rw [hs]
  simp_rw [DifferentialForm.exteriorDerivative_one_eq_leviCivita g,
    starThree_derivative_basis g o α x _ b hON hpos, hremove]
  fin_cases p <;>
    norm_num [Fin.sum_univ_succ, Fin.succAbove, CurvatureCoordinates4.pairLeft,
      CurvatureCoordinates4.pairRight, hrepeat_first, hrepeat_outer,
      h102, h201, h103, h301, h203, h302, h213, h312] <;> ring

omit [I.Boundaryless] in
private theorem threeForm_nabla_trace_orthonormal
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 3) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (u v : TangentSpace I x) :
    metricTraceFirstTwo0SAt g (totalNabla0SFun 3 (LeviCivita g)
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α) x) ![u, v] =
      ∑ i, (LeviCivita g).alternating 3 (fun y => α y) x (b i) ![b i, u, v] := by
  rw [metricTraceFirstTwo0SAt_eq_sum_basis g b _ (metricInverseInBasis_of_orthonormal g b hON)]
  simp only [metricTrace0S2InBasis, identityInvMetric, diagonalInvMetric]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  apply Finset.sum_congr rfl
  intro i _
  exact totalNabla0SFun_toMultilinearSection_apply (LeviCivita g) α x (b i) ![b i, u, v]

/-- The metric codifferential of a smooth three-form is the negative metric
trace of its Levi–Civita derivative. This statement has no chosen frame. -/
theorem metricCodifferentialThreeForm_eq_neg_trace
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 3) (x : M) (u v : TangentSpace I x) :
    metricCodifferentialThreeForm g o α x ![u, v] =
      -metricTraceFirstTwo0SAt g (totalNabla0SFun 3 (LeviCivita g)
        (AlternatingSection.toMultilinearSection (IB := I) (F := E)
          (E := (TangentSpace I : M → Type _)) α) x) ![u, v] := by
  obtain ⟨b, hON, hpos⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
  rw [codifferentialThree_sum_basis g o α x b hON hpos,
    threeForm_nabla_trace_orthonormal g α x b hON u v]
  simp only [ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply]

/-- In any orthonormal basis, the three-form codifferential is the negative
contraction of the covariant derivative. The basis need not be positively oriented. -/
theorem metricCodifferentialThreeForm_apply_orthonormal
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 3) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (u v : TangentSpace I x) :
    metricCodifferentialThreeForm g o α x ![u, v] =
      -∑ i, (LeviCivita g).alternating 3 (fun y => α y) x (b i) ![b i, u, v] := by
  rw [metricCodifferentialThreeForm_eq_neg_trace,
    threeForm_nabla_trace_orthonormal g α x b hON]

end IndexTheory
