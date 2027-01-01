import IndexTheory.Geometry.HodgeLaplacianTwoForm
import IndexTheory.Geometry.SmoothMetricHodgeStarParallel
import IndexTheory.Connection.ExteriorDerivativeCovariant
import IndexTheory.Connection.AlternatingCovariantDerivative

/-! # Covariant trace formula for the metric codifferential -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

private theorem volume_basis_cons_removeNth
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

private theorem star_one_complementary_basis
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 1) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation x) (r : Fin 4) :
    metricHodgeStarOneForm g o α x (r.removeNth b) =
      (-1 : ℝ) ^ (r : ℕ) * α x ![b r] := by
  rw [metricHodgeStarOneForm_apply_orthonormal g o α x b hON]
  simp only [volume_basis_cons_removeNth g o x b hON hpos]
  simp

private theorem star_three_basis
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (β : DifferentialForm I M 3) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation x) (r : Fin 4) :
    metricHodgeStarThreeForm g o β x ![b r] =
      (-1 : ℝ) ^ ((r : ℕ) + 1) * β x (r.removeNth b) := by
  have h := star_one_complementary_basis g o (metricHodgeStarThreeForm g o β)
    x b hON hpos r
  rw [metricHodgeStarOneForm_threeForm] at h
  simp only [DifferentialForm.neg_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, neg_one_mul] at h
  change -(β x (r.removeNth b)) =
    (-1 : ℝ) ^ (r : ℕ) * metricHodgeStarThreeForm g o β x ![b r] at h
  fin_cases r <;> norm_num at h ⊢ <;> linarith

variable [T2Space M] [I.Boundaryless]

private theorem star_two_derivative_coordinates
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) (x : M) (X : TangentSpace I x)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation x) :
    twoFormCoordinates ((LeviCivita g).alternating 2
      (fun y => metricHodgeStarTwoForm g o α y) x X) b =
      let a := twoFormCoordinates ((LeviCivita g).alternating 2 (fun y => α y) x X) b
      ![a 5, -a 4, a 3, a 2, -a 1, a 0] := by
  let A := (LeviCivita g).alternating 2 (fun y => α y) x X
  have hd := metricHodgeStarTwoForm_covariantDerivative g o α x X
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  have hc := metric_hodgeStar_twoFormCoordinates g o x b hON hpos
    ((exteriorPower.musicalEquiv 2).symm A)
  rw [hd]
  unfold twoFormCoordinates at hc ⊢
  simpa only [A, ContinuousLinearEquiv.apply_symm_apply] using hc

private theorem codifferential_two_basis
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation x) (r : Fin 4) :
    metricCodifferentialTwoForm g o α x ![b r] =
      -∑ i, (LeviCivita g).alternating 2 (fun y => α y) x (b i) ![b i, b r] := by
  rw [metricCodifferentialTwoForm_apply]
  simp only [DifferentialForm.neg_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, neg_one_mul]
  rw [star_three_basis g o _ x b hON hpos r]
  have hv : r.removeNth (⇑b) =
      ![b (r.succAbove 0), b (r.succAbove 1), b (r.succAbove 2)] := by
    funext i
    fin_cases i <;> rfl
  rw [hv, DifferentialForm.exteriorDerivative_two_eq_leviCivita g]
  have hs (i j k : Fin 4) :
      (LeviCivita g).alternating 2 (fun y => metricHodgeStarTwoForm g o α y)
        x (b i) ![b j, b k] =
      let a := twoFormCoordinates ((LeviCivita g).alternating 2
        (fun y => α y) x (b i)) b
      CurvatureCoordinates4.twoFormValue ![a 5, -a 4, a 3, a 2, -a 1, a 0] j k := by
    rw [← twoFormValue_twoFormCoordinates, star_two_derivative_coordinates g o α x (b i) b hON hpos]
  simp_rw [hs]
  simp_rw [← twoFormValue_twoFormCoordinates
    ((LeviCivita g).alternating 2 (fun y => α y) x _) b]
  fin_cases r <;>
    norm_num [Fin.sum_univ_succ, Fin.succAbove, CurvatureCoordinates4.twoFormValue,
      twoFormCoordinates, CurvatureCoordinates4.pairLeft, CurvatureCoordinates4.pairRight] <;> ring

open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator

omit [I.Boundaryless] in
private theorem form_nabla_trace_orthonormal
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 2) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : TangentSpace I x) :
    metricTraceFirstTwo0SAt g (totalNabla0SFun 2 (LeviCivita g)
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α) x) ![v] =
      ∑ i, (LeviCivita g).alternating 2 (fun y => α y) x (b i) ![b i, v] := by
  rw [metricTraceFirstTwo0SAt_eq_sum_basis g b _ (metricInverseInBasis_of_orthonormal g b hON)]
  simp only [metricTrace0S2InBasis, identityInvMetric, diagonalInvMetric]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  apply Finset.sum_congr rfl
  intro i _
  exact totalNabla0SFun_toMultilinearSection_apply (LeviCivita g) α x (b i) ![b i, v]

/-- The actual metric codifferential is the negative metric trace of the
Levi–Civita derivative. The formula is intrinsic and needs no chosen frame. -/
theorem metricCodifferentialTwoForm_eq_neg_trace
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) (x : M) (v : TangentSpace I x) :
    metricCodifferentialTwoForm g o α x ![v] =
      -metricTraceFirstTwo0SAt g (totalNabla0SFun 2 (LeviCivita g)
        (AlternatingSection.toMultilinearSection (IB := I) (F := E)
          (E := (TangentSpace I : M → Type _)) α) x) ![v] := by
  let T := metricTraceFirstTwo0STensor g (totalNabla0SFun 2 (LeviCivita g)
    (AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) α) x)
  have he : (metricCodifferentialTwoForm g o α x).toContinuousMultilinearMap = -T := by
    obtain ⟨b, hON, hpos⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    apply Module.Basis.ext_multilinear (fun _ => b)
    intro slots
    have hv : (fun i => b (slots i)) = ![b (slots 0)] := by
      funext i
      fin_cases i
      rfl
    change metricCodifferentialTwoForm g o α x (fun i => b (slots i)) =
      -(T (fun i => b (slots i)))
    rw [hv, codifferential_two_basis g o α x b hON hpos]
    congr 1
    dsimp only [T]
    rw [metricTraceFirstTwo0STensor_apply]
    exact (form_nabla_trace_orthonormal g α x b hON (b (slots 0))).symm
  have h := congrArg (fun f => f ![v]) he
  change metricCodifferentialTwoForm g o α x ![v] = -(T ![v]) at h
  dsimp only [T] at h
  rw [metricTraceFirstTwo0STensor_apply] at h
  exact h

/-- In any orthonormal basis the codifferential is the negative contraction
of its covariant derivative. No orientation condition is required of the basis. -/
theorem metricCodifferentialTwoForm_apply_orthonormal
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : TangentSpace I x) :
    metricCodifferentialTwoForm g o α x ![v] =
      -∑ i, (LeviCivita g).alternating 2 (fun y => α y) x (b i) ![b i, v] := by
  rw [metricCodifferentialTwoForm_eq_neg_trace,
    form_nabla_trace_orthonormal g α x b hON]

end IndexTheory
