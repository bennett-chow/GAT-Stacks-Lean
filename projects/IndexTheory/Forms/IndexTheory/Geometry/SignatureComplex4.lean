import IndexTheory.Geometry.HodgeLaplacianOneForm4
import IndexTheory.Algebra.StarComplex4

/-!
# The signature complex of a closed oriented four-manifold

The four-dimensional star on functions, inverse to the star on four-forms, both isometries; the
codifferential on four-forms; and the de Rham complex with its stars as an abstract star complex,
whose codifferentials agree with the established ones in every degree, with `D = d + δ` and the
eigenspaces `Ω^±` of the APS involution.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry

namespace IndexTheory

section HodgeStarZero4
open DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff DifferentialForm

section VolumeNorm
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- `∑_{j : Fin n → Fin n} det_b(b ∘ j)² = n!`. -/
private theorem s6_sum_det_sq {n : ℕ} (b : Module.Basis (Fin n) ℝ V) :
    ∑ j : Fin n → Fin n, (b.det (fun i => b (j i))) ^ 2 = (n.factorial : ℝ) := by
  classical
  have hterm : ∀ j : Fin n → Fin n,
      (b.det (fun i => b (j i))) ^ 2 = if Function.Injective j then 1 else 0 := by
    intro j
    split_ifs with hj
    · let σ : Equiv.Perm (Fin n) := Equiv.ofBijective j (Finite.injective_iff_bijective.mp hj)
      have hv : (fun i => b (j i)) = (⇑b) ∘ σ := rfl
      rw [hv, b.det.map_perm, b.det_self]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    · have hni : ¬ Function.Injective (fun i => b (j i)) := fun h =>
        hj fun x y hxy => h (by simp only [hxy])
      rw [b.det.map_eq_zero_of_not_injective _ hni]
      norm_num
  simp only [hterm]
  rw [Finset.sum_boole, Nat.cast_inj]
  have hc : (Finset.univ.filter (fun j : Fin n → Fin n => Function.Injective j)).card =
      Fintype.card (Fin n ↪ Fin n) := by
    rw [Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin n) (Fin n)).symm,
      Fintype.card_subtype]
  rw [hc, Fintype.card_embedding_eq, Fintype.card_fin, Nat.descFactorial_self]

end VolumeNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The metric volume form has unit length. -/
theorem metricExteriorInnerAt_metricVolumeFormAt {n : ℕ} (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M n) (hn : 0 < n) (x : M) :
    metricExteriorInnerAt g x (metricVolumeFormAt g o x) (metricVolumeFormAt g o x) = 1 := by
  obtain ⟨b, hb, hp⟩ := exists_pos_metricOrthonormalBasis g o x hn
  have h := factorial_mul_metricExteriorInnerAt g x b hb (metricVolumeFormAt g o x)
    (metricVolumeFormAt g o x)
  have hdet : ∀ v, metricVolumeFormAt g o x v = b.det v := by
    intro v
    have h1 := congrArg (fun A => A v)
      ((metricVolumeFormAt g o x).toAlternatingMap.eq_smul_basis_det b)
    change metricVolumeFormAt g o x v = metricVolumeFormAt g o x b * b.det v at h1
    rwa [metricVolumeFormAt_apply_basis g o x b hb hp, one_mul] at h1
  simp only [hdet, ← sq] at h
  rw [s6_sum_det_sq b] at h
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  exact (mul_eq_left₀ hf).mp h

/-- **The Hodge star on functions in dimension four**: `⋆₀ f = f ∧ vol = f · vol`. -/
def metricHodgeStarZeroForm4 (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    DifferentialForm I M 0 →ₗ[ℝ] DifferentialForm I M 4 := by
  letI : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [o.dimension_eq]; norm_num)
  exact
    { toFun := fun f => (f ∧ metricVolumeForm g o : DifferentialForm I M (0 + 4))
      map_add' := fun f h => DifferentialForm.add_wedge f h _
      map_smul' := fun c f => DifferentialForm.smul_wedge c f _ }

theorem metricHodgeStarZeroForm4_apply (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (f : DifferentialForm I M 0) (x : M) :
    metricHodgeStarZeroForm4 g o f x = f x ![] • metricVolumeFormAt g o x := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [o.dimension_eq]; norm_num)
  apply ContinuousAlternatingMap.ext
  intro v
  change ContinuousAlternatingMap.wedgeProduct (f x) (metricVolumeForm g o x)
    (ContinuousLinearMap.mul ℝ ℝ) v = _
  rw [wedge_zero_four_apply, metricVolumeForm_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul]

omit [FiniteDimensional ℝ E] in
private theorem s6_zero_eval {f : DifferentialForm I M 0} (x : M) (v : Fin 0 → TangentSpace I x) :
    f x v = f x ![] := by
  congr 1
  funext i
  exact Fin.elim0 i

/-- `⋆₄ ⋆₀ = 1`. -/
@[simp] theorem metricHodgeStarFourForm_zeroForm4 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (f : DifferentialForm I M 0) :
    metricHodgeStarFourForm g o (metricHodgeStarZeroForm4 g o f) = f := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [o.dimension_eq]; norm_num)
  apply ContMDiffSection.ext
  intro x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [metricHodgeStarFourForm_apply_apply, s6_zero_eval x v]
  exact topFormDensity_eq_of_eq_smul g o _ x _ (metricHodgeStarZeroForm4_apply g o f x)

/-- `⋆₀ ⋆₄ = 1`. -/
@[simp] theorem metricHodgeStarZeroForm4_fourForm (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (w : DifferentialForm I M 4) :
    metricHodgeStarZeroForm4 g o (metricHodgeStarFourForm g o w) = w := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [o.dimension_eq]; norm_num)
  apply ContMDiffSection.ext
  intro x
  rw [metricHodgeStarZeroForm4_apply, eq_topFormDensity_smul g o w x]
  congr 1

/-- The four-dimensional star as a linear equivalence `Ω⁰ ≃ Ω⁴` (inverse `⋆₄`). -/
def metricHodgeStarZeroFormEquiv4 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) : DifferentialForm I M 0 ≃ₗ[ℝ] DifferentialForm I M 4 :=
  { metricHodgeStarZeroForm4 g o with
    invFun := metricHodgeStarFourForm g o
    left_inv := metricHodgeStarFourForm_zeroForm4 g o
    right_inv := metricHodgeStarZeroForm4_fourForm g o }

/-- `⋆₀` is an isometry for the canonical exterior metrics. -/
theorem metricExteriorInnerAt_hodgeStarZeroForm4 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (f h : DifferentialForm I M 0) (x : M) :
    metricExteriorInnerAt g x (metricHodgeStarZeroForm4 g o f x)
      (metricHodgeStarZeroForm4 g o h x) = metricExteriorInnerAt g x (f x) (h x) := by
  rw [metricHodgeStarZeroForm4_apply, metricHodgeStarZeroForm4_apply,
    metricExteriorInnerAt_smul_left, metricExteriorInnerAt_symm,
    metricExteriorInnerAt_smul_left, metricExteriorInnerAt_metricVolumeFormAt g o (by norm_num),
    metricExteriorInnerAt_zeroForm g o (by norm_num)]
  ring

/-- `⋆₄` is an isometry for the canonical exterior metrics. -/
theorem metricExteriorInnerAt_hodgeStarFourForm (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (w η : DifferentialForm I M 4) (x : M) :
    metricExteriorInnerAt g x (metricHodgeStarFourForm g o w x)
      (metricHodgeStarFourForm g o η x) = metricExteriorInnerAt g x (w x) (η x) := by
  conv_rhs => rw [← metricHodgeStarZeroForm4_fourForm g o w,
    ← metricHodgeStarZeroForm4_fourForm g o η]
  rw [metricExteriorInnerAt_hodgeStarZeroForm4]

variable [BoundarylessManifold I M]

/-- The codifferential on four-forms in dimension four: `δ₄ = -⋆₁ d₀ ⋆₄`. -/
def metricCodifferentialFourForm (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) : DifferentialForm I M 4 →ₗ[ℝ] DifferentialForm I M 3 :=
  -((metricHodgeStarOneForm g o).toLinearMap.comp
    ((exteriorDerivativeLinearMap (IM := I) (M := M) 0).comp (metricHodgeStarFourForm g o)))

theorem metricCodifferentialFourForm_apply (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (w : DifferentialForm I M 4) :
    metricCodifferentialFourForm g o w =
      -metricHodgeStarOneForm g o (exteriorDerivative (metricHodgeStarFourForm g o w)) := rfl

end HodgeStarZero4

section SignatureComplex4
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- The de Rham complex of an oriented Riemannian four-manifold with its Hodge stars, as a
four-dimensional star complex. -/
def signatureComplex4 (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    StarComplex4.Data (DifferentialForm I M 0) (DifferentialForm I M 1) (DifferentialForm I M 2)
      (DifferentialForm I M 3) (DifferentialForm I M 4) where
  d₀ := DifferentialForm.exteriorDerivativeLinearMap (IM := I) (M := M) 0
  d₁ := DifferentialForm.exteriorDerivativeLinearMap (IM := I) (M := M) 1
  d₂ := DifferentialForm.exteriorDerivativeLinearMap (IM := I) (M := M) 2
  d₃ := DifferentialForm.exteriorDerivativeLinearMap (IM := I) (M := M) 3
  s₀ := metricHodgeStarZeroForm4 g o
  s₁ := (metricHodgeStarOneForm g o).toLinearMap
  s₂ := (metricHodgeStarTwoForm g o).toLinearMap
  s₃ := (metricHodgeStarThreeForm g o).toLinearMap
  s₄ := metricHodgeStarFourForm g o
  s₄₀ := metricHodgeStarFourForm_zeroForm4 g o
  s₀₄ := metricHodgeStarZeroForm4_fourForm g o
  s₃₁ := metricHodgeStarThreeForm_oneForm g o
  s₁₃ := metricHodgeStarOneForm_threeForm g o
  s₂₂ := metricHodgeStarTwoForm_apply_twice g o

theorem signatureComplex4_δ₁ (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    (signatureComplex4 g o).δ₁ = metricCodifferentialOneForm g o := rfl

theorem signatureComplex4_δ₂ (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    (signatureComplex4 g o).δ₂ = metricCodifferentialTwoForm g o := rfl

theorem signatureComplex4_δ₃ (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    (signatureComplex4 g o).δ₃ = metricCodifferentialThreeForm g o := rfl

theorem signatureComplex4_δ₄ (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    (signatureComplex4 g o).δ₄ = metricCodifferentialFourForm g o := rfl

/-- The signature operator `D = d + d*` on all forms of an oriented Riemannian four-manifold. -/
theorem signatureComplex4_dirac_apply (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4)
    (φ : DifferentialForm I M 0 × DifferentialForm I M 1 × DifferentialForm I M 2 ×
      DifferentialForm I M 3 × DifferentialForm I M 4) :
    (signatureComplex4 g o).dirac φ =
      (metricCodifferentialOneForm g o φ.2.1,
        DifferentialForm.exteriorDerivative φ.1 + metricCodifferentialTwoForm g o φ.2.2.1,
        DifferentialForm.exteriorDerivative φ.2.1 + metricCodifferentialThreeForm g o φ.2.2.2.1,
        DifferentialForm.exteriorDerivative φ.2.2.1 + metricCodifferentialFourForm g o φ.2.2.2.2,
        DifferentialForm.exteriorDerivative φ.2.2.2.1) := rfl

/-- Membership in `Ω⁺`, the `+1` eigenspace of `τ = (-⋆, -⋆, ⋆, ⋆, -⋆)` (by input degree). -/
theorem mem_signatureComplex4_plus (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (a : DifferentialForm I M 0) (b : DifferentialForm I M 1)
    (c : DifferentialForm I M 2) (e : DifferentialForm I M 3) (f : DifferentialForm I M 4) :
    (a, b, c, e, f) ∈ (signatureComplex4 g o).plus ↔
      -metricHodgeStarFourForm g o f = a ∧ metricHodgeStarThreeForm g o e = b ∧
        metricHodgeStarTwoForm g o c = c ∧ -metricHodgeStarOneForm g o b = e ∧
          -metricHodgeStarZeroForm4 g o a = f := by
  rw [StarComplex4.Data.mem_plus, StarComplex4.Data.tau_apply]
  simp only [Prod.mk.injEq]
  rfl

/-- Membership in `Ω⁻`, the `-1` eigenspace of `τ`. -/
theorem mem_signatureComplex4_minus (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (a : DifferentialForm I M 0) (b : DifferentialForm I M 1)
    (c : DifferentialForm I M 2) (e : DifferentialForm I M 3) (f : DifferentialForm I M 4) :
    (a, b, c, e, f) ∈ (signatureComplex4 g o).minus ↔
      -metricHodgeStarFourForm g o f = -a ∧ metricHodgeStarThreeForm g o e = -b ∧
        metricHodgeStarTwoForm g o c = -c ∧ -metricHodgeStarOneForm g o b = -e ∧
          -metricHodgeStarZeroForm4 g o a = -f := by
  rw [StarComplex4.Data.mem_minus, StarComplex4.Data.tau_apply]
  simp only [Prod.neg_mk, Prod.mk.injEq]
  rfl

end SignatureComplex4

end IndexTheory
