import IndexTheory.Geometry.ClosedHodgeHeatColumns
import IndexTheory.Geometry.WhitneyFormOperator

/-! # Linear operators on the full closed Hodge heat columns -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory.A4Geom
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]
variable (W : Whitney.Data Euclidean4 M) (g : SmoothRiemannianMetric (𝓡 4) M)
  (o : ManifoldOrientation (𝓡 4) M 4)
local notation "FormsM" => DifferentialForm (𝓡 4) M 0 × DifferentialForm (𝓡 4) M 1 ×
  DifferentialForm (𝓡 4) M 2 × DifferentialForm (𝓡 4) M 3 × DifferentialForm (𝓡 4) M 4

private local instance (k : ℕ) :
    FiniteDimensional ℝ (EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin W.n)))).finiteDimensional_of_finite

private local instance : FiniteDimensional ℝ (Whitney.FormFibre4 W.n) :=
  inferInstanceAs (FiniteDimensional ℝ ((EuclideanSpace ℝ (Fin W.n) [⋀^Fin 0]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 1]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 3]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 4]→L[ℝ] ℝ)))

omit [T2Space M] [CompactSpace M] in
private def tupleLift : Whitney.FormFibre4 W.n →ₗ[ℝ] FormsM where
  toFun b := (W.constForm 0 b.1, W.constForm 1 b.2.1, W.constForm 2 b.2.2.1,
    W.constForm 3 b.2.2.2.1, W.constForm 4 b.2.2.2.2)
  map_add' a b := Prod.ext (W.constForm_add 0 a.1 b.1)
    (Prod.ext (W.constForm_add 1 a.2.1 b.2.1)
      (Prod.ext (W.constForm_add 2 a.2.2.1 b.2.2.1)
        (Prod.ext (W.constForm_add 3 a.2.2.2.1 b.2.2.2.1)
          (W.constForm_add 4 a.2.2.2.2 b.2.2.2.2))))
  map_smul' r b := Prod.ext (W.constForm_smul 0 r b.1)
    (Prod.ext (W.constForm_smul 1 r b.2.1)
      (Prod.ext (W.constForm_smul 2 r b.2.2.1)
        (Prod.ext (W.constForm_smul 3 r b.2.2.2.1)
          (W.constForm_smul 4 r b.2.2.2.2))))

omit [T2Space M] [CompactSpace M] in
private def tupleEvaluation (x : M) : FormsM →ₗ[ℝ] Whitney.FormFibre4 W.n where
  toFun Φ := Collar.formVec4 W Φ x
  map_add' Φ Ψ := by
    simp only [Collar.formVec4, Prod.fst_add, Prod.snd_add, DifferentialForm.add_apply]
    rfl
  map_smul' r Φ := by
    simp only [Collar.formVec4, Prod.smul_fst, Prod.smul_snd, DifferentialForm.smul_apply,
      RingHom.id_apply]
    rfl

omit [T2Space M] [CompactSpace M] in
private theorem tupleLift_at (Φ : FormsM) (y : M) :
    Collar.formVec4 W (tupleLift W (Collar.formVec4 W Φ y)) y = Collar.formVec4 W Φ y := by
  exact Prod.ext (congrArg (W.ι 0 y) (W.ρ_ι 0 y (Φ.1 y)))
    (Prod.ext (congrArg (W.ι 1 y) (W.ρ_ι 1 y (Φ.2.1 y)))
      (Prod.ext (congrArg (W.ι 2 y) (W.ρ_ι 2 y (Φ.2.2.1 y)))
        (Prod.ext (congrArg (W.ι 3 y) (W.ρ_ι 3 y (Φ.2.2.2.1 y)))
          (congrArg (W.ι 4 y) (W.ρ_ι 4 y (Φ.2.2.2.2 y))))))

omit [T2Space M] [CompactSpace M] in
private theorem tuple_ext {Φ Ψ : FormsM} (he : ∀ x, Collar.formVec4 W Φ x = Collar.formVec4 W Ψ x) :
    Φ = Ψ := by
  have hinj (k : ℕ) (x : M) (α β : TangentSpace (𝓡 4) x [⋀^Fin k]→L[ℝ] ℝ)
      (h : W.ι k x α = W.ι k x β) : α = β :=
    (W.ρ_ι k x α).symm.trans ((congrArg (W.ρ k x) h).trans (W.ρ_ι k x β))
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;>
    apply ContMDiffSection.ext <;> intro x
  · exact hinj 0 x _ _ (congrArg (fun v => v.1) (he x))
  · exact hinj 1 x _ _ (congrArg (fun v => v.2.1) (he x))
  · exact hinj 2 x _ _ (congrArg (fun v => v.2.2.1) (he x))
  · exact hinj 3 x _ _ (congrArg (fun v => v.2.2.2.1) (he x))
  · exact hinj 4 x _ _ (congrArg (fun v => v.2.2.2.2) (he x))

private theorem column_tupleLift (t : ℝ) (ht : 0 < t) (y : M) (Φ : FormsM) :
    closedHodgeHeatColumn g o t ht y (tupleLift W (Collar.formVec4 W Φ y)) =
      closedHodgeHeatColumn g o t ht y Φ := by
  apply tuple_ext W
  intro x
  rw [formVec4_closedHodgeHeatColumn, formVec4_closedHodgeHeatColumn, tupleLift_at]

/-- Apply a linear operator on full smooth forms to the actual closed heat column,
then read the output in the Whitney fibre. Nonpositive times are zero. -/
def closedHodgeHeatOperatorKernel (S : FormsM →ₗ[ℝ] FormsM) (t : ℝ) (x y : M) :
    Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n :=
  if ht : 0 < t then LinearMap.toContinuousLinearMap ((tupleEvaluation W x).comp
    (S.comp ((closedHodgeHeatColumn g o t ht y).comp (tupleLift W)))) else 0

/-- The operator kernel uses the canonical smooth tuple realizing the source's
physical Whitney components. -/
theorem closedHodgeHeatOperatorKernel_apply (S : FormsM →ₗ[ℝ] FormsM)
    {t : ℝ} (ht : 0 < t) (x y : M) (b : Whitney.FormFibre4 W.n) :
    closedHodgeHeatOperatorKernel W g o S t x y b =
      Collar.formVec4 W (S (closedHodgeHeatColumn g o t ht y
        (W.constForm 0 b.1, W.constForm 1 b.2.1, W.constForm 2 b.2.2.1,
          W.constForm 3 b.2.2.2.1, W.constForm 4 b.2.2.2.2))) x := by
  rw [closedHodgeHeatOperatorKernel, dite_eq_left ht]
  rfl

/-- On actual form values, the operator kernel evaluates on the same smooth heat column. -/
theorem closedHodgeHeatOperatorKernel_apply_form (S : FormsM →ₗ[ℝ] FormsM)
    {t : ℝ} (ht : 0 < t) (x y : M) (Φ : FormsM) :
    closedHodgeHeatOperatorKernel W g o S t x y (Collar.formVec4 W Φ y) =
      Collar.formVec4 W (S (closedHodgeHeatColumn g o t ht y Φ)) x := by
  rw [closedHodgeHeatOperatorKernel, dite_eq_left ht]
  change Collar.formVec4 W (S (closedHodgeHeatColumn g o t ht y
    (tupleLift W (Collar.formVec4 W Φ y)))) x = _
  rw [column_tupleLift]

/-- The same operator kernel is zero at nonpositive times. -/
theorem closedHodgeHeatOperatorKernel_eq_zero (S : FormsM →ₗ[ℝ] FormsM)
    {t : ℝ} (ht : t ≤ 0) (x y : M) : closedHodgeHeatOperatorKernel W g o S t x y = 0 := by
  exact dite_eq_right (not_lt.mpr ht)

end IndexTheory.A4Geom
