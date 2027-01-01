import Continuation.SignatureHodgeParallel.All
import Continuation.SignatureExteriorCovariant.All
/-! # Covariant trace formula for the metric codifferential -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff BigOperators

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

private def formDerivative {n : ℕ} (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M n) (x : M) (X : TangentSpace I x) :
    TangentSpace I x [⋀^Fin n]→L[ℝ] ℝ :=
  ContinuousMultilinearMap.normalizedAlternatizationCLM
    ((totalNabla0SFun n (LeviCivita g)
      (AlternatingSection.toMultilinearSection α) x).curryLeft X)

private theorem formDerivative_apply [T2Space M] {n : ℕ}
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M n)
    (x : M) (X : TangentSpace I x) (v : Fin n → TangentSpace I x) :
    formDerivative g α x X v = totalNabla0SFun n (LeviCivita g)
      (AlternatingSection.toMultilinearSection α) x (Fin.cons X v) :=
  congrArg (fun L => L v) (totalNabla0SFun_form_normalizedAlternatization (LeviCivita g) α x X)

private theorem volume_basis_cons_removeNth
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation x) (r i : Fin 4) :
    metricVolumeFormAt g o x (Fin.cons (b i) (r.removeNth b)) =
      if i = r then (-1 : ℝ) ^ (r : ℕ) else 0 := by
  classical
  change metricVolumeFormAt g o x (Matrix.vecCons (b i) (r.removeNth b)) = _
  rw [← ContinuousAlternatingMap.neg_one_pow_smul_map_insertNth
    (metricVolumeFormAt g o x) r (b i) (r.removeNth b),
    Fin.insertNth_removeNth]
  by_cases h : i = r
  · subst i
    rw [Function.update_eq_self, metricVolumeFormAt_apply_basis g o x b hON hpos]
    simp [zsmul_eq_mul]
  · have hz : metricVolumeFormAt g o x (Function.update (⇑b) r (b i)) = 0 := by
      apply (metricVolumeFormAt g o x).map_eq_zero_of_eq _ (i := r) (j := i) _
        (by intro he; exact h he.symm)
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
  change -(β x (r.removeNth b)) =
    (-1 : ℝ) ^ (r : ℕ) * metricHodgeStarThreeForm g o β x ![b r] at h
  fin_cases r <;> norm_num at h ⊢ <;> linarith

variable [T2Space M] [BoundarylessManifold I M]

omit [BoundarylessManifold I M] in
private theorem star_two_derivative_coordinates
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) (x : M) (X : TangentSpace I x)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation x) :
    twoFormCoordinates (formDerivative g (metricHodgeStarTwoForm g o α) x X) b =
      let a := twoFormCoordinates (formDerivative g α x X) b
      ![a 5, -a 4, a 3, a 2, -a 1, a 0] := by
  let : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
      (Module.finBasis ℝ E)).finiteDimensional_of_finite
  obtain ⟨β, hβ⟩ := ContMDiffSection.exists_eq_at (I := I)
    (F := E [⋀^Fin 2]→L[ℝ] ℝ)
    (V := fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
    (n := (⊤ : ℕ∞)) x (formDerivative g α x X)
  have hβv (v : Fin 2 → TangentSpace I x) : β x v =
      totalNabla0SFun 2 (LeviCivita g)
        (AlternatingSection.toMultilinearSection α) x (Fin.cons X v) := by
    rw [hβ, formDerivative_apply]
  have he : formDerivative g (metricHodgeStarTwoForm g o α) x X =
      metricHodgeStarTwoForm g o β x := by
    apply ContinuousAlternatingMap.ext
    intro v
    rw [formDerivative_apply,
      metricHodgeStarTwoForm_totalNabla_apply_orthonormal g o α x b hON,
      metricHodgeStarTwoForm_apply_orthonormal g o β x b hON]
    simp only [hβv]
  rw [he, metricHodgeStarTwoForm_twoFormCoordinates g o β x b hON hpos, hβ]

private theorem codifferential_two_basis
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation x) (r : Fin 4) :
    metricCodifferentialTwoForm g o α x ![b r] =
      -∑ i, formDerivative g α x (b i) ![b i, b r] := by
  rw [metricCodifferentialTwoForm_apply]
  change -metricHodgeStarThreeForm g o
    (DifferentialForm.exteriorDerivative (metricHodgeStarTwoForm g o α)) x ![b r] = _
  rw [star_three_basis g o _ x b hON hpos r]
  have hv : r.removeNth (⇑b) =
      ![b (r.succAbove 0), b (r.succAbove 1), b (r.succAbove 2)] := by
    funext i
    fin_cases i <;> rfl
  rw [hv, DifferentialForm.exteriorDerivative_two_eq_metricNabla g]
  have hs (i j k : Fin 4) :
      metricNabla0S g (AlternatingSection.toMultilinearSection
        (metricHodgeStarTwoForm g o α)) x ![b i, b j, b k] =
      let a := twoFormCoordinates (formDerivative g α x (b i)) b
      CurvatureCoordinates4.twoFormValue ![a 5, -a 4, a 3, a 2, -a 1, a 0] j k := by
    change totalNabla0SFun 2 (LeviCivita g)
      (AlternatingSection.toMultilinearSection (metricHodgeStarTwoForm g o α)) x
        (Fin.cons (b i) ![b j, b k]) = _
    rw [← formDerivative_apply, ← twoFormValue_twoFormCoordinates,
      star_two_derivative_coordinates g o α x (b i) b hON hpos]
  simp_rw [hs]
  simp_rw [← twoFormValue_twoFormCoordinates
    (formDerivative g α x _) b]
  fin_cases r <;>
    norm_num [Fin.sum_univ_succ, Fin.succAbove, CurvatureCoordinates4.twoFormValue,
      twoFormCoordinates, CurvatureCoordinates4.pairLeft, CurvatureCoordinates4.pairRight] <;> ring

open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator

omit [BoundarylessManifold I M] in
private theorem form_nabla_trace_orthonormal
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 2) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : TangentSpace I x) :
    metricTraceFirstTwo0SAt g (totalNabla0SFun 2 (LeviCivita g)
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α) x) ![v] =
      ∑ i, formDerivative g α x (b i) ![b i, v] := by
  have h := metricTraceFirstTwo0STensor_apply_orthonormal (s := 1) g x
    (totalNabla0SFun 2 (LeviCivita g) (AlternatingSection.toMultilinearSection α) x)
    b hON ![v]
  rw [metricTraceFirstTwo0STensor_apply] at h
  simp only [formDerivative_apply]
  exact h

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
      -∑ i, totalNabla0SFun 2 (LeviCivita g)
        (AlternatingSection.toMultilinearSection α) x (Fin.cons (b i) ![b i, v]) := by
  rw [metricCodifferentialTwoForm_eq_neg_trace,
    form_nabla_trace_orthonormal g α x b hON]
  simp only [formDerivative_apply]

omit [BoundarylessManifold I M] in
private theorem starThree_derivative_basis
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 3) (x : M) (X : TangentSpace I x)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation x) (r : Fin 4) :
    metricNabla0S g (AlternatingSection.toMultilinearSection
      (metricHodgeStarThreeForm g o α)) x ![X, b r] =
      (-1 : ℝ) ^ ((r : ℕ) + 1) * formDerivative g α x X (r.removeNth b) := by
  let : FiniteDimensional ℝ (E [⋀^Fin 3]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.elementaryCovectorBasis (k := 3)
      (Module.finBasis ℝ E)).finiteDimensional_of_finite
  obtain ⟨β, hβ⟩ := ContMDiffSection.exists_eq_at (I := I)
    (F := E [⋀^Fin 3]→L[ℝ] ℝ)
    (V := fun y : M => TangentSpace I y [⋀^Fin 3]→L[ℝ] ℝ)
    (n := (⊤ : ℕ∞)) x (formDerivative g α x X)
  have hβv (v : Fin 3 → TangentSpace I x) : β x v =
      totalNabla0SFun 3 (LeviCivita g)
        (AlternatingSection.toMultilinearSection α) x (Fin.cons X v) := by
    rw [hβ, formDerivative_apply]
  have he : formDerivative g (metricHodgeStarThreeForm g o α) x X =
      metricHodgeStarThreeForm g o β x := by
    apply ContinuousAlternatingMap.ext
    intro v
    rw [formDerivative_apply,
      metricHodgeStarThreeForm_totalNabla_apply_orthonormal g o α x b hON,
      metricHodgeStarThreeForm_apply_orthonormal g o β x b hON]
    simp only [hβv]
  have hc := congrArg (fun A => A ![b r]) he
  rw [formDerivative_apply, star_three_basis g o β x b hON hpos r, hβ] at hc
  exact hc

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [IsManifold I ∞ M] in
private theorem threeForm_swap_first {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : V [⋀^Fin 3]→L[ℝ] ℝ) (a b c : V) :
    A ![b, a, c] = -A ![a, b, c] := by
  have h := A.toAlternatingMap.map_swap ![a, b, c] (show (0 : Fin 3) ≠ 1 by decide)
  have hv : ![a, b, c] ∘ Equiv.swap (0 : Fin 3) 1 = ![b, a, c] := by
    funext i
    fin_cases i <;> rfl
  simpa only [hv, ContinuousAlternatingMap.coe_toAlternatingMap] using h

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [IsManifold I ∞ M] in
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
      -∑ i, (formDerivative g α x (b i)).curryLeft (b i) := by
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
    twoFormCoordinates (-∑ i, (formDerivative g α x (b i)).curryLeft (b i)) b
  funext p
  rw [metricCodifferentialThreeForm_apply]
  change (-metricHodgeStarTwoForm g o
      (DifferentialForm.exteriorDerivative (metricHodgeStarThreeForm g o α))) x
        ![b (CurvatureCoordinates4.pairLeft p), b (CurvatureCoordinates4.pairRight p)] = _
  simp only [ContMDiffSection.coe_neg, Pi.neg_apply,
    twoFormCoordinates, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.curryLeft_apply_apply]
  have hs := congrFun (metricHodgeStarTwoForm_twoFormCoordinates g o
    (DifferentialForm.exteriorDerivative (metricHodgeStarThreeForm g o α)) x b hON hpos) p
  unfold twoFormCoordinates at hs
  rw [hs]
  simp_rw [DifferentialForm.exteriorDerivative_one_eq_metricNabla g,
    starThree_derivative_basis g o α x _ b hON hpos, hremove]
  fin_cases p <;>
    norm_num [Fin.sum_univ_succ, Fin.succAbove, CurvatureCoordinates4.pairLeft,
      CurvatureCoordinates4.pairRight, hrepeat_first, hrepeat_outer,
      h102, h201, h103, h301, h203, h302, h213, h312] <;> ring

omit [BoundarylessManifold I M] in
private theorem threeForm_nabla_trace_orthonormal
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 3) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (u v : TangentSpace I x) :
    metricTraceFirstTwo0SAt g (totalNabla0SFun 3 (LeviCivita g)
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α) x) ![u, v] =
      ∑ i, formDerivative g α x (b i) ![b i, u, v] := by
  have h := metricTraceFirstTwo0STensor_apply_orthonormal (s := 2) g x
    (totalNabla0SFun 3 (LeviCivita g) (AlternatingSection.toMultilinearSection α) x)
    b hON ![u, v]
  rw [metricTraceFirstTwo0STensor_apply] at h
  simp only [formDerivative_apply]
  exact h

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
      -∑ i, totalNabla0SFun 3 (LeviCivita g)
        (AlternatingSection.toMultilinearSection α) x (Fin.cons (b i) ![b i, u, v]) := by
  rw [metricCodifferentialThreeForm_eq_neg_trace,
    threeForm_nabla_trace_orthonormal g α x b hON]
  simp only [formDerivative_apply]

end IndexTheory
