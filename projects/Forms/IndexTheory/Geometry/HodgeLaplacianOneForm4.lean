import IndexTheory.Geometry.OddSignatureOperator3
import IndexTheory.Integration.TopFormDensityAlgebra
import IndexTheory.Connection.ExteriorDerivativeCovariant
import IndexTheory.Connection.ExteriorDerivativeSecondCovariant
import IndexTheory.Connection.CodifferentialCovariant
import IndexTheory.Connection.MetricCovariantCommutator
import IndexTheory.Geometry.SmoothMetricHodgeStarOddParallel
import DifferentialGeometry.Geometry.Curvature.Contractions.CurvatureActionLowering
import DifferentialGeometry.Geometry.Curvature.Components.RicciTrace
import DifferentialGeometry.Geometry.Operator.CovariantTensor

/-!
# The codifferential, Hodge Laplacian and Bochner formula on one-forms in dimension four

The star from four-forms to functions, the codifferential `δ₁ = -⋆d⋆` on one-forms of a closed
oriented four-manifold proved to be the `L²` adjoint of `d` and equal to `-tr ∇`, the Hodge
Laplacians `Δ₀` and `Δ₁` with energy identities, the Levi-Civita formula for `d` of three-forms,
and the Bochner formula `Δ₁ = ∇*∇ + Ric` in an orthonormal frame.
-/
noncomputable section


/-! ## The exterior derivative of a three-form via the Levi-Civita connection -/

namespace IndexTheory

open Bundle Set Function Filter FiberBundle DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff

open private exteriorDerivative_apply_extend mlieBracket_extend_extend_eq_zero from
  IndexTheory.Connection.ExteriorDerivativeCovariant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ E] [T2Space M]

private theorem alternating_three_apply_extend
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (α : DifferentialForm I M 3) (x : M) (a p q r : TangentSpace I x) :
    cov.alternating 3 (fun y => α y) x a ![p, q, r] =
      mvfderiv (I := I)
        (fun y => α y ![FiberBundle.extend E p y, FiberBundle.extend E q y,
          FiberBundle.extend E r y]) x a -
      α x ![cov (FiberBundle.extend E p) x a, q, r] -
      α x ![p, cov (FiberBundle.extend E q) x a, r] -
      α x ![p, q, cov (FiberBundle.extend E r) x a] := by
  have h := CovariantDerivative.alternating_apply_of_mdifferentiableAt cov 3
    (fun i y => FiberBundle.extend E (![p, q, r] i) y)
    α.mdifferentiableAt (fun i => mdifferentiableAt_extend I E (![p, q, r] i)) a
  simp only [FiberBundle.extend_apply_self, Fin.sum_univ_three] at h
  have hvec (y : M) : (fun i => FiberBundle.extend E (![p, q, r] i) y) =
      ![FiberBundle.extend E p y, FiberBundle.extend E q y, FiberBundle.extend E r y] := by
    ext i
    fin_cases i <;> rfl
  have hu0 (c : TangentSpace I x) :
      Function.update (fun i => ![p, q, r] i) 0 c = ![c, q, r] := by
    ext i
    fin_cases i <;> simp
  have hu1 (c : TangentSpace I x) :
      Function.update (fun i => ![p, q, r] i) 1 c = ![p, c, r] := by
    ext i
    fin_cases i <;> simp
  have hu2 (c : TangentSpace I x) :
      Function.update (fun i => ![p, q, r] i) 2 c = ![p, q, c] := by
    ext i
    fin_cases i <;> simp
  simp only [hvec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, hu0, hu1, hu2] at h
  rw [h]
  ring

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
private theorem three_swap01 {x : M} (A : TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ)
    (a b c : TangentSpace I x) : A ![b, a, c] = -A ![a, b, c] := by
  have h := A.toAlternatingMap.map_swap ![a, b, c] (show (0 : Fin 3) ≠ 1 by decide)
  have hs : ![a, b, c] ∘ Equiv.swap (0 : Fin 3) 1 = ![b, a, c] := by
    ext i
    fin_cases i <;> rfl
  simpa only [hs, ContinuousAlternatingMap.coe_toAlternatingMap] using h

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
private theorem three_swap12 {x : M} (A : TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ)
    (a b c : TangentSpace I x) : A ![a, c, b] = -A ![a, b, c] := by
  have h := A.toAlternatingMap.map_swap ![a, b, c] (show (1 : Fin 3) ≠ 2 by decide)
  have hs : ![a, b, c] ∘ Equiv.swap (1 : Fin 3) 2 = ![a, c, b] := by
    ext i
    fin_cases i <;> rfl
  simpa only [hs, ContinuousAlternatingMap.coe_toAlternatingMap] using h

variable [BoundarylessManifold I M]

/-- On a torsion-free connection, the exterior derivative of a three-form is the alternating
sum of its covariant derivative. -/
theorem exteriorDerivative_three_eq_covariant_of_torsion_eq_zero
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (htorsion : cov.torsion = 0) (α : DifferentialForm I M 3)
    (x : M) (u v w z : TangentSpace I x) :
    exteriorDerivative α x ![u, v, w, z] =
      cov.alternating 3 (fun y => α y) x u ![v, w, z] -
      cov.alternating 3 (fun y => α y) x v ![u, w, z] +
      cov.alternating 3 (fun y => α y) x w ![u, v, z] -
      cov.alternating 3 (fun y => α y) x z ![u, v, w] := by
  have hc (a b : TangentSpace I x) :
      cov (FiberBundle.extend E a) x b = cov (FiberBundle.extend E b) x a := by
    have h := cov.torsion_apply_eq_extend a b
    rw [htorsion, mlieBracket_extend_extend_eq_zero] at h
    simp only [FiberBundle.extend_apply_self, sub_zero] at h
    exact (sub_eq_zero.mp h.symm).symm
  have hd := exteriorDerivative_apply_extend α x ![u, v, w, z]
  have hr0 : (0 : Fin 4).removeNth ![u, v, w, z] = ![v, w, z] := by
    ext i
    fin_cases i <;> rfl
  have hr1 : (1 : Fin 4).removeNth ![u, v, w, z] = ![u, w, z] := by
    ext i
    fin_cases i <;> rfl
  have hr2 : (2 : Fin 4).removeNth ![u, v, w, z] = ![u, v, z] := by
    ext i
    fin_cases i <;> rfl
  have hr3 : (3 : Fin 4).removeNth ![u, v, w, z] = ![u, v, w] := by
    ext i
    fin_cases i <;> rfl
  have hext (a b c : TangentSpace I x) (y : M) :
      (fun i => FiberBundle.extend E (![a, b, c] i) y) =
        ![FiberBundle.extend E a y, FiberBundle.extend E b y, FiberBundle.extend E c y] := by
    ext i
    fin_cases i <;> rfl
  rw [Fin.sum_univ_four] at hd
  simp only [hr0, hr1, hr2, hr3, hext] at hd
  norm_num [Matrix.vecHead, Matrix.vecTail] at hd
  have a0 := alternating_three_apply_extend cov α x u v w z
  have a1 := alternating_three_apply_extend cov α x v u w z
  have a2 := alternating_three_apply_extend cov α x w u v z
  have a3 := alternating_three_apply_extend cov α x z u v w
  rw [hc u v] at a1
  rw [hc u w, hc v w] at a2
  rw [hc u z, hc v z, hc w z] at a3
  have s1 := three_swap01 (α x) (cov (FiberBundle.extend E w) x u) v z
  have s2a := three_swap12 (α x) v (cov (FiberBundle.extend E z) x u) w
  have s2b := three_swap01 (α x) (cov (FiberBundle.extend E z) x u) v w
  have s3 := three_swap12 (α x) u (cov (FiberBundle.extend E z) x v) w
  rw [exteriorDerivative_apply, hd]
  linear_combination -a0 + a1 - a2 + a3 + s1 + s2a - s2b - s3

/-- The Levi-Civita specialization for three-forms. -/
theorem exteriorDerivative_three_eq_leviCivita
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 3)
    (x : M) (u v w z : TangentSpace I x) :
    exteriorDerivative α x ![u, v, w, z] =
      (Geometry.Connection.LeviCivita (I := I) g).alternating 3 (fun y => α y) x u ![v, w, z] -
      (Geometry.Connection.LeviCivita (I := I) g).alternating 3 (fun y => α y) x v ![u, w, z] +
      (Geometry.Connection.LeviCivita (I := I) g).alternating 3 (fun y => α y) x w ![u, v, z] -
      (Geometry.Connection.LeviCivita (I := I) g).alternating 3 (fun y => α y) x z ![u, v, w] :=
  exteriorDerivative_three_eq_covariant_of_torsion_eq_zero
    (Geometry.Connection.LeviCivita (I := I) g)
    (Geometry.Connection.LeviCivita_torsion_eq_zero (I := I) g) α x u v w z

end IndexTheory -- three-form d


/-!
# The codifferential on one-forms and the Hodge Laplacian `Δ₁` in dimension four

On an oriented Riemannian four-manifold: the star `*₄ : Ω⁴ → Ω⁰` (the density of a top form
against the metric volume), the codifferential `δ₁ = -*₄ d₃ *₁ : Ω¹ → Ω⁰`, the Hodge Laplacians
`Δ₀ = δ₁ d₀` and `Δ₁ = d₀ δ₁ + δ₂ d₁`; on a closed manifold `δ₁` is the formal `L²` adjoint of
`d₀`, and `⟨Δ₁ α, β⟩ = ⟨δα, δβ⟩ + ⟨dα, dβ⟩`, so `Δ₁` is symmetric and nonnegative and its kernel
consists of the closed and coclosed one-forms.
-/

noncomputable section
open Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff DifferentialForm

namespace IndexTheory

section WedgeZeroFour
open ContinuousAlternatingMap
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem tensorProduct_zero_four
    (α : V [⋀^Fin 0]→L[ℝ] ℝ) (β : V [⋀^Fin 4]→L[ℝ] ℝ) (v : Fin 4 → V) :
    tensorProductMap α β (ContinuousLinearMap.mul ℝ ℝ) v = α ![] * β v := by
  rw [tensorProductMap_apply, ContinuousLinearMap.mul_apply']
  congr 1
  · congr 1
    funext i
    exact Fin.elim0 i
  · congr 1
    funext i
    fin_cases i <;> rfl

/-- A zero-form (a scalar) wedged with a four-form is scalar multiplication. -/
theorem wedge_zero_four_apply (α : V [⋀^Fin 0]→L[ℝ] ℝ)
    (β : V [⋀^Fin 4]→L[ℝ] ℝ) (e : Fin 4 → V) :
    wedgeProduct α β (ContinuousLinearMap.mul ℝ ℝ) e = α ![] * β e := by
  rw [wedge_product_eq_alternatization, MultilinearMap.alternatization_apply]
  simp_rw [MultilinearMap.domDomCongr_apply, ContinuousMultilinearMap.coe_coe,
    tensorProduct_zero_four]
  have hσ (σ : Equiv.Perm (Fin 4)) :
      Equiv.Perm.sign σ • (α ![] * β (fun i => e (σ i))) = α ![] * β e := by
    have hp : β (fun i => e (σ i)) = Equiv.Perm.sign σ • β e :=
      β.toAlternatingMap.map_perm e σ
    rw [hp, mul_smul_comm, smul_smul, Int.units_mul_self, one_smul]
  simp only [hσ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  norm_num
  ring

end WedgeZeroFour

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The canonical exterior inner product of zero-forms is the product of their values. -/
theorem metricExteriorInnerAt_zeroForm (g : SmoothRiemannianMetric I M) {n : ℕ}
    (o : ManifoldOrientation I M n) (hn : 0 < n) (x : M)
    (α β : TangentSpace I x [⋀^Fin 0]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x α β = α ![] * β ![] := by
  obtain ⟨b, hb, -⟩ := exists_pos_metricOrthonormalBasis g o x hn
  have h := factorial_mul_metricExteriorInnerAt g x b hb α β
  simp only [Nat.factorial_zero, Nat.cast_one, one_mul, Fintype.sum_unique] at h
  rw [h]
  congr 1
  · congr 1
    funext a
    exact Fin.elim0 a
  · congr 1
    funext a
    exact Fin.elim0 a

/-- The metric star on top forms in dimension four: the density of a four-form against the
metric volume form, as a smooth function (`*₄ w = w / vol`). -/
def metricHodgeStarFourForm (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    DifferentialForm I M 4 →ₗ[ℝ] DifferentialForm I M 0 where
  toFun w := by
    letI : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [o.dimension_eq]; norm_num)
    exact ofFunction (topFormDensity g o w) (topFormDensity g o w).contMDiff
  map_add' w η := by
    let : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [o.dimension_eq]; norm_num)
    apply ContMDiffSection.ext
    intro x
    ext v
    change topFormDensity g o (w + η) x = topFormDensity g o w x + topFormDensity g o η x
    exact topFormDensity_add g o w η x
  map_smul' r w := by
    let : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [o.dimension_eq]; norm_num)
    apply ContMDiffSection.ext
    intro x
    ext v
    change topFormDensity g o (r • w) x = r * topFormDensity g o w x
    exact topFormDensity_smul g o r w x

theorem metricHodgeStarFourForm_apply_apply (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (w : DifferentialForm I M 4) (x : M)
    (v : Fin 0 → TangentSpace I x) :
    let : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [o.dimension_eq]; norm_num)
    metricHodgeStarFourForm g o w x v = topFormDensity g o w x := rfl

/-- The codifferential on one-forms in dimension four: `δ₁ = -*₄ d₃ *₁`. -/
def metricCodifferentialOneForm [BoundarylessManifold I M] (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) : DifferentialForm I M 1 →ₗ[ℝ] DifferentialForm I M 0 :=
  -((metricHodgeStarFourForm g o).comp
    ((exteriorDerivativeLinearMap (IM := I) (M := M) 3).comp
      (metricHodgeStarOneForm g o).toLinearMap))

theorem metricCodifferentialOneForm_apply [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 1) :
    metricCodifferentialOneForm g o α =
      -metricHodgeStarFourForm g o (exteriorDerivative (metricHodgeStarOneForm g o α)) := rfl

/-- The Hodge Laplacian on functions in dimension four, `Δ₀ = δ₁ d₀`. -/
def metricHodgeLaplacianZeroForm [BoundarylessManifold I M] (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) : DifferentialForm I M 0 →ₗ[ℝ] DifferentialForm I M 0 :=
  (metricCodifferentialOneForm g o).comp (exteriorDerivativeLinearMap (IM := I) (M := M) 0)

/-- The Hodge Laplacian on one-forms in dimension four, `Δ₁ = d₀ δ₁ + δ₂ d₁`. -/
def metricHodgeLaplacianOneForm [BoundarylessManifold I M] (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) : DifferentialForm I M 1 →ₗ[ℝ] DifferentialForm I M 1 :=
  (exteriorDerivativeLinearMap (IM := I) (M := M) 0).comp (metricCodifferentialOneForm g o) +
    (metricCodifferentialTwoForm g o).comp (exteriorDerivativeLinearMap (IM := I) (M := M) 1)

theorem metricHodgeLaplacianOneForm_apply [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 1) :
    metricHodgeLaplacianOneForm g o α = exteriorDerivative (metricCodifferentialOneForm g o α) +
      metricCodifferentialTwoForm g o (exteriorDerivative α) := rfl

open ContinuousAlternatingMap in
/-- `f ∧ *₀ h = ⟨f, h⟩ vol` in dimension four, with `*₀ h = h vol` written as `w` with
`*₄ w = h`. -/
private theorem wedge_star4_apply (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (f : DifferentialForm I M 0) (w : DifferentialForm I M 4)
    (x : M) :
    let : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [o.dimension_eq]; norm_num)
    wedgeProduct (f x) (w x) (ContinuousLinearMap.mul ℝ ℝ) =
      metricExteriorInnerAt g x (f x) (metricHodgeStarFourForm g o w x) •
        metricVolumeFormAt g o x := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [o.dimension_eq]; norm_num)
  apply ContinuousAlternatingMap.ext
  intro v
  rw [wedge_zero_four_apply, metricExteriorInnerAt_zeroForm g o (by norm_num) x,
    metricHodgeStarFourForm_apply_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    eq_topFormDensity_smul g o w x, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  ring

variable [T2Space M] in
private theorem integral_wedge_star4 [SigmaCompactSpace M] (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (f : DifferentialForm I M 0) (w : DifferentialForm I M 4) :
    let : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [o.dimension_eq]; norm_num)
    integralTopForm g o (f ∧ w) = metricFormL2Inner g f (metricHodgeStarFourForm g o w) := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [o.dimension_eq]; norm_num)
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall fun x => topFormDensity_eq_of_eq_smul g o _ x _
    (wedge_star4_apply g o f w x)

variable [T2Space M] in
private theorem inner_neg_right0 [SigmaCompactSpace M] {k : ℕ} (g : SmoothRiemannianMetric I M)
    (α β : DifferentialForm I M k) :
    metricFormL2Inner g α (-β) = -metricFormL2Inner g α β := by
  rw [← neg_one_smul ℝ β, metricFormL2Inner_smul_right, neg_one_mul]

section ClosedAdjoint
variable [I.Boundaryless] [CompactSpace M] [T2Space M]

/-- **`δ₁` is the formal `L²` adjoint of `d₀`** on a closed oriented Riemannian four-manifold. -/
theorem metricCodifferentialOneForm_formalAdjoint (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (f : DifferentialForm I M 0) (α : DifferentialForm I M 1) :
    metricFormL2Inner g (exteriorDerivative f) α =
      metricFormL2Inner g f (metricCodifferentialOneForm g o α) := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [o.dimension_eq]; norm_num)
  have h := integralTopForm_exteriorDerivative_eq_zero g o (f ∧ metricHodgeStarOneForm g o α)
  have hd := exteriorDerivative_wedge f (metricHodgeStarOneForm g o α)
  have h₁ : finCongr (Nat.add_assoc 0 3 1) = Equiv.refl (Fin 4) := by
    ext i
    rfl
  have h₂ : Fin.finAddFlipAssoc (m := 0) (p := 1) (n := 3) = Equiv.refl (Fin 4) := by
    ext i
    rfl
  simp only [h₁, h₂, reindex_refl, pow_zero, one_smul] at hd
  rw [hd, integralTopForm_add_of_compactSpace, integralTopForm_wedge_metricHodgeStarOneForm,
    integral_wedge_star4] at h
  rw [metricCodifferentialOneForm_apply, inner_neg_right0]
  linarith

/-- **Energy identity for `Δ₁`:** `⟨Δ₁ α, β⟩ = ⟨δα, δβ⟩ + ⟨dα, dβ⟩`. -/
theorem metricHodgeLaplacianOneForm_pairing (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (α β : DifferentialForm I M 1) :
    metricFormL2Inner g (metricHodgeLaplacianOneForm g o α) β =
      metricFormL2Inner g (metricCodifferentialOneForm g o α) (metricCodifferentialOneForm g o β) +
        metricFormL2Inner g (exteriorDerivative α) (exteriorDerivative β) := by
  rw [metricHodgeLaplacianOneForm_apply, metricFormL2Inner_add_left,
    metricCodifferentialOneForm_formalAdjoint, metricFormL2Inner_symm g
      (metricCodifferentialTwoForm g o (exteriorDerivative α)),
    ← metricCodifferentialTwoForm_formalAdjoint, metricFormL2Inner_symm g (exteriorDerivative β)]

/-- `Δ₁` is symmetric for the `L²` pairing. -/
theorem metricHodgeLaplacianOneForm_symmetric (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (α β : DifferentialForm I M 1) :
    metricFormL2Inner g (metricHodgeLaplacianOneForm g o α) β =
      metricFormL2Inner g α (metricHodgeLaplacianOneForm g o β) := by
  rw [metricHodgeLaplacianOneForm_pairing, metricFormL2Inner_symm g α,
    metricHodgeLaplacianOneForm_pairing, metricFormL2Inner_symm g (metricCodifferentialOneForm g o β),
    metricFormL2Inner_symm g (exteriorDerivative β)]

/-- `Δ₁` is nonnegative. -/
theorem metricHodgeLaplacianOneForm_nonneg (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (α : DifferentialForm I M 1) :
    0 ≤ metricFormL2Inner g (metricHodgeLaplacianOneForm g o α) α := by
  rw [metricHodgeLaplacianOneForm_pairing]
  exact add_nonneg (metricFormL2Inner_self_nonneg g _) (metricFormL2Inner_self_nonneg g _)

/-- `Δ₀ = δ₁ d₀` energy identity: `⟨Δ₀ f, h⟩ = ⟨df, dh⟩`. -/
theorem metricHodgeLaplacianZeroForm_pairing (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (f h : DifferentialForm I M 0) :
    metricFormL2Inner g (metricHodgeLaplacianZeroForm g o f) h =
      metricFormL2Inner g (exteriorDerivative f) (exteriorDerivative h) := by
  change metricFormL2Inner g (metricCodifferentialOneForm g o (exteriorDerivative f)) h = _
  rw [metricFormL2Inner_symm, ← metricCodifferentialOneForm_formalAdjoint,
    metricFormL2Inner_symm]

end ClosedAdjoint



/-! ## `δ₁` as the negative trace of the Levi-Civita derivative -/

section CodifferentialOneTrace
open Bundle DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Geometry.Operator
open scoped BigOperators

private theorem volume_basis_cons_removeNth1
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation x) (r i : Fin 4) :
    metricVolumeFormAt g o x (Fin.cons (b i) (r.removeNth b)) =
      if i = r then (-1 : ℝ) ^ (r : ℕ) else 0 := by
  classical
  change metricVolumeFormAt g o x (Matrix.vecCons (b i) (r.removeNth b)) = _
  rw [← ContinuousAlternatingMap.neg_one_pow_smul_map_insertNth (metricVolumeFormAt g o x) r
    (b i) (r.removeNth b), Fin.insertNth_removeNth]
  by_cases h : i = r
  · subst i
    rw [Function.update_eq_self, metricVolumeFormAt_apply_basis g o x b hON hpos]
    simp [zsmul_eq_mul]
  · have hz : metricVolumeFormAt g o x (Function.update (⇑b) r (b i)) = 0 := by
      apply (metricVolumeFormAt g o x).map_eq_zero_of_eq _ (i := r) (j := i) _
        (by intro he; exact h he.symm)
      simp only [Function.update_self, Function.update_of_ne h]
    simp only [hz, smul_zero, h, ite_false]

private theorem star_one_complementary1
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 1) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation x) (r : Fin 4) :
    metricHodgeStarOneForm g o α x (r.removeNth b) = (-1 : ℝ) ^ (r : ℕ) * α x ![b r] := by
  rw [metricHodgeStarOneForm_apply_orthonormal g o α x b hON]
  simp only [volume_basis_cons_removeNth1 g o x b hON hpos]
  simp

variable [T2Space M] [I.Boundaryless]

/-- The Levi-Civita derivative of `*₁α`, evaluated on a complementary positive frame. -/
private theorem nabla_star_one_complementary
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 1) (x : M) (X : TangentSpace I x)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation x) (r : Fin 4) :
    (LeviCivita g).alternating 3 (fun y => metricHodgeStarOneForm g o α y) x X (r.removeNth b) =
      (-1 : ℝ) ^ (r : ℕ) * (LeviCivita g).alternating 1 (fun y => α y) x X ![b r] := by
  let : FiniteDimensional ℝ (E [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.elementaryCovectorBasis (k := 1)
      (Module.finBasis ℝ E)).finiteDimensional_of_finite
  obtain ⟨β, hβ⟩ := ContMDiffSection.exists_eq_at (I := I)
    (F := E [⋀^Fin 1]→L[ℝ] ℝ)
    (V := fun y : M => TangentSpace I y [⋀^Fin 1]→L[ℝ] ℝ)
    (n := (⊤ : ℕ∞)) x ((LeviCivita g).alternating 1 (fun y => α y) x X)
  have hd := metricHodgeStarOneForm_covariantDerivative g o α x X
  have hs := metricHodgeStarOneForm_apply g o β x
  rw [hβ] at hs
  have hsd : (LeviCivita g).alternating 3 (fun y => metricHodgeStarOneForm g o α y) x X =
      metricHodgeStarOneForm g o β x := by
    rw [hs]
    exact hd
  rw [hsd, star_one_complementary1 g o β x b hON hpos r, hβ]

/-- **`δ₁ = -tr ∇`** in a positive orthonormal frame. -/
private theorem codifferentialOne_basis
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 1) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation x) (v : Fin 0 → TangentSpace I x) :
    metricCodifferentialOneForm g o α x v =
      -∑ i, (LeviCivita g).alternating 1 (fun y => α y) x (b i) ![b i] := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [o.dimension_eq]; norm_num)
  rw [metricCodifferentialOneForm_apply, DifferentialForm.neg_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, neg_one_mul,
    metricHodgeStarFourForm_apply_apply,
    topFormDensity_apply_eq_div g o _ x b, metricVolumeFormAt_apply_basis g o x b hON hpos,
    div_one]
  have hb : (⇑b : Fin 4 → TangentSpace I x) = ![b 0, b 1, b 2, b 3] := by
    funext i
    fin_cases i <;> rfl
  conv_lhs => rw [hb, exteriorDerivative_three_eq_leviCivita g]
  have h0 : ![b 1, b 2, b 3] = (0 : Fin 4).removeNth b := by
    funext i
    fin_cases i <;> rfl
  have h1 : ![b 0, b 2, b 3] = (1 : Fin 4).removeNth b := by
    funext i
    fin_cases i <;> rfl
  have h2 : ![b 0, b 1, b 3] = (2 : Fin 4).removeNth b := by
    funext i
    fin_cases i <;> rfl
  have h3 : ![b 0, b 1, b 2] = (3 : Fin 4).removeNth b := by
    funext i
    fin_cases i <;> rfl
  conv_lhs => rw [h0, h1, h2, h3]
  rw [nabla_star_one_complementary g o α x _ b hON hpos,
    nabla_star_one_complementary g o α x _ b hON hpos,
    nabla_star_one_complementary g o α x _ b hON hpos,
    nabla_star_one_complementary g o α x _ b hON hpos, Fin.sum_univ_four]
  have e0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have e1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have e2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have e3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [e0, e1, e2, e3]
  ring

omit [I.Boundaryless] in
private theorem oneForm_nabla_trace_orthonormal
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 1) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    metricTraceFirstTwo0SAt g (totalNabla0SFun 1 (LeviCivita g)
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α) x) ![] =
      ∑ i, (LeviCivita g).alternating 1 (fun y => α y) x (b i) ![b i] := by
  rw [metricTraceFirstTwo0SAt_eq_sum_basis g b _ (metricInverseInBasis_of_orthonormal g b hON)]
  simp only [metricTrace0S2InBasis, identityInvMetric, diagonalInvMetric]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  apply Finset.sum_congr rfl
  intro i _
  exact totalNabla0SFun_toMultilinearSection_apply (LeviCivita g) α x (b i) ![b i]

/-- **`δ₁ = -tr ∇`**: the codifferential of a one-form is the negative metric trace of its
Levi-Civita derivative (frame-free). -/
theorem metricCodifferentialOneForm_eq_neg_trace
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 1) (x : M) (v : Fin 0 → TangentSpace I x) :
    metricCodifferentialOneForm g o α x v =
      -metricTraceFirstTwo0SAt g (totalNabla0SFun 1 (LeviCivita g)
        (AlternatingSection.toMultilinearSection (IB := I) (F := E)
          (E := (TangentSpace I : M → Type _)) α) x) ![] := by
  obtain ⟨b, hON, hpos⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
  rw [codifferentialOne_basis g o α x b hON hpos, oneForm_nabla_trace_orthonormal g α x b hON]

/-- **`δ₁ = -tr ∇`** in any orthonormal frame. -/
theorem metricCodifferentialOneForm_apply_orthonormal
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 1) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : Fin 0 → TangentSpace I x) :
    metricCodifferentialOneForm g o α x v =
      -∑ i, (LeviCivita g).alternating 1 (fun y => α y) x (b i) ![b i] := by
  rw [metricCodifferentialOneForm_eq_neg_trace, oneForm_nabla_trace_orthonormal g α x b hON]

end CodifferentialOneTrace


/-! ## Covariant expansion of `Δ₁` and the Bochner–Weitzenböck formula -/

section OneFormWeitzenbock
open Bundle DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open scoped BigOperators

variable [T2Space M]

private theorem metricNabla_form_apply1 {k : ℕ}
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M k)
    (x : M) (X : TangentSpace I x) (v : Fin k → TangentSpace I x) :
    metricNabla0S g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) α) x (Fin.cons X v) =
      (LeviCivita g).alternating k (fun y => α y) x X v :=
  totalNabla0SFun_toMultilinearSection_apply (LeviCivita g) α x X v

private theorem metricNabla_domDomCongr_apply1 {s s' : ℕ}
    (g : SmoothRiemannianMetric I M) (e : Fin s ≃ Fin s')
    (T : Tensor0SField (I := I) (M := M) (n := ∞) s)
    (x : M) (X : TangentSpace I x) (v : Fin s' → TangentSpace I x) :
    metricNabla0S g (Tensor0SField.domDomCongr ∞ e T) x (Fin.cons X v) =
      metricNabla0S g T x (Fin.cons X (v ∘ e)) := by
  change totalNabla0SFun s' (metricCov g) (Tensor0SField.domDomCongr ∞ e T)
    x (Fin.cons X v) = _
  rw [totalNabla0SFun_domDomCongr, Tensor0SSpace.domDomCongr_apply]
  simp only [cons_apply_frontExtendEquiv]
  rfl

variable [I.Boundaryless]

private theorem codifferentialOne_tensor_field
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 1) :
    AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) (metricCodifferentialOneForm g o α) =
      (-1 : ℝ) • metricTraceFirstTwoField g (metricNabla0S g
        (AlternatingSection.toMultilinearSection (IB := I) (F := E)
          (E := (TangentSpace I : M → Type _)) α)) := by
  apply DFunLike.ext _ _
  intro x
  apply ContinuousMultilinearMap.ext
  intro v
  have hv : v = ![] := Subsingleton.elim _ _
  change metricCodifferentialOneForm g o α x v =
    (-1 : ℝ) * (metricTraceFirstTwoField g (metricNabla0S g
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α)) x v)
  rw [neg_one_mul, hv, metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply]
  exact metricCodifferentialOneForm_eq_neg_trace g o α x ![]

/-- The covariant derivative of `δ₁ α` is the negative contraction of `∇²α`. -/
theorem metricCodifferentialOneForm_covariantDerivative_apply_orthonormal
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 1) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) (X : TangentSpace I x) :
    (LeviCivita g).alternating 0 (fun y => metricCodifferentialOneForm g o α y) x X ![] =
      -∑ i, metricNabla0S g (metricNabla0S g
        (AlternatingSection.toMultilinearSection (IB := I) (F := E)
          (E := (TangentSpace I : M → Type _)) α)) x ![X, b i, b i] := by
  rw [← metricNabla_form_apply1 g (metricCodifferentialOneForm g o α) x X ![],
    codifferentialOne_tensor_field, metricNabla0S_smul]
  change (-1 : ℝ) * (totalNabla0SFun 0 (LeviCivita g)
    (metricTraceFirstTwoField g (metricNabla0S g
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α))) x ![X]) = _
  rw [neg_one_mul]
  congr 1
  exact nabla_metricTraceFirstTwo0S_orthonormal (LeviCivita g) g
    (leviCivitaConnectionOfMetric_isMetricCompatible g) x _ b hON X ![]

private theorem exteriorDerivative_one_tensor_field
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 1) :
    AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) (DifferentialForm.exteriorDerivative α) =
      metricNabla0S g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α) -
      Tensor0SField.domDomCongr ∞ (Equiv.swap (0 : Fin 2) 1)
        (metricNabla0S g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
          (E := (TangentSpace I : M → Type _)) α)) := by
  apply DFunLike.ext _ _
  intro x
  apply ContinuousMultilinearMap.ext
  intro slots
  have hslots : slots = ![slots 0, slots 1] := by
    funext i
    fin_cases i <;> rfl
  have hswap : slots ∘ Equiv.swap (0 : Fin 2) 1 = ![slots 1, slots 0] := by
    funext i
    fin_cases i <;> rfl
  change DifferentialForm.exteriorDerivative α x slots =
    metricNabla0S g (AlternatingSection.toMultilinearSection α) x slots -
      metricNabla0S g (AlternatingSection.toMultilinearSection α) x
        (slots ∘ Equiv.swap (0 : Fin 2) 1)
  rw [hswap, hslots, DifferentialForm.exteriorDerivative_one_eq_leviCivita g]
  erw [metricNabla_form_apply1, metricNabla_form_apply1]
  rfl

omit [I.Boundaryless] in
private theorem metricNabla_alternating_two_apply
    (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (x : M) (X u v : TangentSpace I x) :
    metricNabla0S g (A - Tensor0SField.domDomCongr ∞ (Equiv.swap (0 : Fin 2) 1) A)
        x ![X, u, v] =
      metricNabla0S g A x ![X, u, v] - metricNabla0S g A x ![X, v, u] := by
  rw [metricNabla0S_sub]
  change metricNabla0S g A x ![X, u, v] -
    metricNabla0S g (Tensor0SField.domDomCongr ∞ (Equiv.swap (0 : Fin 2) 1) A)
      x ![X, u, v] = _
  erw [metricNabla_domDomCongr_apply1 g (Equiv.swap (0 : Fin 2) 1) A x X ![u, v]]
  have hswap : ![u, v] ∘ Equiv.swap (0 : Fin 2) 1 = ![v, u] := by
    funext i
    fin_cases i <;> rfl
  rw [hswap]
  rfl

/-- Differentiating the exterior derivative of a one-form alternates `∇²α`. -/
theorem exteriorDerivative_one_covariantDerivative
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 1)
    (x : M) (X u v : TangentSpace I x) :
    (LeviCivita g).alternating 2 (fun y => DifferentialForm.exteriorDerivative α y) x X ![u, v] =
      metricNabla0S g (metricNabla0S g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
          (E := (TangentSpace I : M → Type _)) α)) x ![X, u, v] -
      metricNabla0S g (metricNabla0S g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
          (E := (TangentSpace I : M → Type _)) α)) x ![X, v, u] := by
  rw [← metricNabla_form_apply1 g (DifferentialForm.exteriorDerivative α) x X ![u, v],
    exteriorDerivative_one_tensor_field]
  exact metricNabla_alternating_two_apply g _ x X u v

/-- **Covariant expansion of `Δ₁`:** `Δ₁ α (v) = -Σ ∇²α(eᵢ, eᵢ, v) + Σ (∇²α(eᵢ, v, eᵢ) -
∇²α(v, eᵢ, eᵢ))` in an orthonormal frame. -/
theorem metricHodgeLaplacianOneForm_covariant_expansion
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 1) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) (v : TangentSpace I x) :
    metricHodgeLaplacianOneForm g o α x ![v] =
      let A := metricNabla0S g (metricNabla0S g
        (AlternatingSection.toMultilinearSection (IB := I) (F := E)
          (E := (TangentSpace I : M → Type _)) α));
      -(∑ i, A x ![b i, b i, v]) + ∑ i, (A x ![b i, v, b i] - A x ![v, b i, b i]) := by
  rw [metricHodgeLaplacianOneForm_apply]
  change DifferentialForm.exteriorDerivative (metricCodifferentialOneForm g o α) x ![v] +
    metricCodifferentialTwoForm g o (DifferentialForm.exteriorDerivative α) x ![v] = _
  rw [exteriorDerivative_zero_eq_leviCivita g, metricCodifferentialTwoForm_apply_orthonormal g o _ x b hON,
    metricCodifferentialOneForm_covariantDerivative_apply_orthonormal g o α x b hON]
  simp_rw [exteriorDerivative_one_covariantDerivative g α]
  simp only [Finset.sum_sub_distrib]
  ring

/-- **Bochner–Weitzenböck formula for `Δ₁` (curvature-action form):**
`Δ₁ α = -∇*∇ α + Σᵢ R(eᵢ, ·)·α (eᵢ)`. -/
theorem metricHodgeLaplacianOneForm_weitzenbock_apply
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 1) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) (v : TangentSpace I x) :
    metricHodgeLaplacianOneForm g o α x ![v] =
      -(roughLap0SField g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α) x ![v]) +
      ∑ k, curvatureAction0SAt (metricRm13 g) (α x).toContinuousMultilinearMap
        (b k) v ![b k] := by
  rw [metricHodgeLaplacianOneForm_covariant_expansion g o α x b hON]
  have ht := metricTraceFirstTwoField_apply_orthonormal g x
    (metricNabla0S g (metricNabla0S g
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α))) b hON ![v]
  change roughLap0SField g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
    (E := (TangentSpace I : M → Type _)) α) x ![v] = _ at ht
  rw [ht]
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  exact metricNabla0S_commutator g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
    (E := (TangentSpace I : M → Type _)) α) x (b k) v ![b k]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [I.Boundaryless] in
/-- The curvature-action term of the one-form Weitzenböck formula is the Ricci contraction:
`Σᵢ R(eᵢ, eⱼ)·a (eᵢ) = Σₚ a(eₚ) Ric(eⱼ, eₚ)`. -/
theorem sum_curvatureAction_oneForm_basis
    (g : SmoothRiemannianMetric I M) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (a : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) (j : ι) :
    ∑ k, curvatureAction0SAt (metricRm13 g) a.toContinuousMultilinearMap (b k) (b j) ![b k] =
      ∑ p, a ![b p] * metricRicciAt g x ![b j, b p] := by
  let R := fun a' b' c d : ι => metricRm04At g x ![b a', b b', b c, b d]
  have hvec (a' b' c d : TangentSpace I x) : vec4 a' b' c d = ![a', b', c, d] := by
    funext z; fin_cases z <;> rfl
  have hvec2 (u v : TangentSpace I x) : vec2 u v = ![u, v] := by
    funext z; fin_cases z <;> rfl
  have hlast (a' b' c d : ι) : R a' b' c d = -R a' b' d c := by
    simpa only [R, metricRm04_apply, hvec] using
      Geometry.Connection.rm04OutputSkewAt_of_leviCivita_realizes g (metricRm04 g)
        (metricCurvatureSections g).rm04Realizes (b a') (b b') (b c) (b d)
  have hLower := rm04LowersRm13At_of_realizes g (metricCov g) (metricRm13 g)
    (metricRm04 g) (metricCurvatureSections g).rm13Realizes
    (metricCurvatureSections g).rm04Realizes x
  have hRic (p q : ι) : metricRicciAt g x ![b p, b q] = ∑ k, R k p q k := by
    have h := ricci_diag_eq_sum_rm04_diag_of_orthonormal g b (metricRicci g)
      (metricRm13 g) (metricRm04 g) (metricCurvatureSections g).ricciRealizes hLower hON p q
    simpa only [R, metricRm04_apply, metricRicci_apply, hvec2, hvec] using h
  have hk (k : ι) : curvatureAction0SAt (metricRm13 g) a.toContinuousMultilinearMap
      (b k) (b j) ![b k] = -∑ p, a ![b p] * R k j k p := by
    have h := curvatureAction0SAt_eq_rm04 g b (fun p q => if p = q then 1 else 0)
      (metricInverseInBasis_of_orthonormal g b hON) (metricRm13 g)
      (metricRm04 g x) hLower a.toContinuousMultilinearMap (b k) (b j) ![b k]
    have hu (w : TangentSpace I x) : Function.update ![b k] 0 w = ![w] := by
      funext z; fin_cases z; simp
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, Fin.sum_univ_one, hu, Matrix.cons_val_zero, metricRm04_apply, hvec] at h
    rw [h]
    rfl
  simp_rw [hk]
  have hR2 (p : ι) : metricRicciAt g x ![b j, b p] = ∑ k, -R k j k p := by
    rw [hRic]
    exact Finset.sum_congr rfl (fun k _ => hlast k j p k)
  simp_rw [hR2]
  simp only [Finset.sum_neg_distrib, mul_neg, Finset.mul_sum]
  rw [Finset.sum_comm]

end OneFormWeitzenbock

end IndexTheory
