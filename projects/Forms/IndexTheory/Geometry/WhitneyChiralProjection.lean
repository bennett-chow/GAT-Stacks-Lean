import IndexTheory.Geometry.WhitneyChiralRealization
import IndexTheory.Geometry.CollarNeckPush
import IndexTheory.Analysis.InteriorParametrixStar

/-! # Whitney chirality projections on actual differential forms -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory.Collar
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold (𝓡 4) ∞ M]
  (W : Whitney.Data Euclidean4 M) (g : SmoothRiemannianMetric (𝓡 4) M)
  (o : ManifoldOrientation (𝓡 4) M 4)
local notation "FormsM" => DifferentialForm (𝓡 4) M 0 × DifferentialForm (𝓡 4) M 1 ×
  DifferentialForm (𝓡 4) M 2 × DifferentialForm (𝓡 4) M 3 × DifferentialForm (𝓡 4) M 4

private def chiralValueLinear (x : M) : FormsM →ₗ[ℝ] Whitney.FormFibre4 W.n where
  toFun Φ := formVec4 W Φ x
  map_add' Φ Ψ := by
    simp only [formVec4, Prod.fst_add, Prod.snd_add, DifferentialForm.add_apply]
    rfl
  map_smul' r Φ := by
    simp only [formVec4, Prod.smul_fst, Prod.smul_snd, DifferentialForm.smul_apply]
    rfl

private theorem chiralValue_neg {k : ℕ} (α : DifferentialForm (𝓡 4) M k) (x : M) :
    W.formVec k (-α) x = -W.formVec k α x := by
  rw [← neg_one_smul ℝ α]
  unfold Whitney.Data.formVec
  rw [DifferentialForm.smul_apply]
  exact ((W.ι k x).map_smul (-1 : ℝ) (α x)).trans (neg_one_smul ℝ _)

/-- The tangent-image projection fixes the Whitney value of every actual form. -/
theorem projFibre_formVec4 (Φ : FormsM) (x : M) :
    A4Geom.projFibre W x (formVec4 W Φ x) = formVec4 W Φ x := by
  exact Prod.ext (congrArg (W.ι 0 x) (W.ρ_ι 0 x (Φ.1 x)))
    (Prod.ext (congrArg (W.ι 1 x) (W.ρ_ι 1 x (Φ.2.1 x)))
      (Prod.ext (congrArg (W.ι 2 x) (W.ρ_ι 2 x (Φ.2.2.1 x)))
        (Prod.ext (congrArg (W.ι 3 x) (W.ρ_ι 3 x (Φ.2.2.2.1 x)))
          (congrArg (W.ι 4 x) (W.ρ_ι 4 x (Φ.2.2.2.2 x))))))

private theorem chiralTwoStar_pointwise (α α' : DifferentialForm (𝓡 4) M 2)
    (y : M) (hy : α y = α' y) :
    metricHodgeStarTwoForm g o α y = metricHodgeStarTwoForm g o α' y := by
  have hz := metricHodgeStarTwoForm_apply_eq_zero g o
    (α := α - α') (x := y) (by
      apply ContinuousAlternatingMap.ext
      intro v
      change α y v + (-1 : ℝ) * α' y v = 0
      rw [hy]
      ring)
  rw [map_sub] at hz
  apply ContinuousAlternatingMap.ext
  intro v
  have hv := congrArg (fun a => a v) hz
  change (metricHodgeStarTwoForm g o α) y v +
    (-1 : ℝ) * (metricHodgeStarTwoForm g o α') y v = 0 at hv
  linarith


/-- The Whitney signature involution is the value of the actual form involution. -/
theorem tauFibre_formVec4 (Φ : FormsM) (x : M) :
    W.tauFibre g o x (formVec4 W Φ x) =
      formVec4 W ((signatureComplex4 g o).tau Φ) x := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · change -(W.opCoord (metricHodgeStarFourForm g o) x (W.formVec 4 Φ.2.2.2.2 x)) =
      W.formVec 0 (-metricHodgeStarFourForm g o Φ.2.2.2.2) x
    rw [W.opCoord_formVec _ (metricHodgeStarFourForm_pointwise g o), chiralValue_neg]
  · exact W.opCoord_formVec (metricHodgeStarThreeForm g o).toLinearMap
      (metricHodgeStarThreeForm_pointwise g o) Φ.2.2.2.1 x
  · exact W.opCoord_formVec (metricHodgeStarTwoForm g o).toLinearMap
      (chiralTwoStar_pointwise g o) Φ.2.2.1 x
  · change -(W.opCoord (metricHodgeStarOneForm g o).toLinearMap x (W.formVec 1 Φ.2.1 x)) =
      W.formVec 3 (-metricHodgeStarOneForm g o Φ.2.1) x
    rw [W.opCoord_formVec _ (metricHodgeStarOneForm_pointwise g o), chiralValue_neg]
    rfl
  · change -(W.opCoord (metricHodgeStarZeroForm4 g o) x (W.formVec 0 Φ.1 x)) =
      W.formVec 4 (-metricHodgeStarZeroForm4 g o Φ.1) x
    rw [W.opCoord_formVec _ (metricHodgeStarZeroForm4_pointwise g o), chiralValue_neg]

/-- The positive Whitney projection fixes every actual positive-chirality value. -/
theorem projPlusW_formVec4 {Φ : FormsM} (hΦ : Φ ∈ (signatureComplex4 g o).plus) (x : M) :
    A4Geom.projPlusW W g o x (formVec4 W Φ x) = formVec4 W Φ x := by
  rw [StarComplex4.Data.mem_plus] at hΦ
  change (1 / 2 : ℝ) • (A4Geom.projFibre W x (formVec4 W Φ x) +
    W.tauFibre g o x (formVec4 W Φ x)) = _
  rw [projFibre_formVec4, tauFibre_formVec4, hΦ, ← two_smul ℝ, smul_smul]
  norm_num

/-- The negative Whitney projection fixes every actual negative-chirality value. -/
theorem projMinusW_formVec4 {Φ : FormsM} (hΦ : Φ ∈ (signatureComplex4 g o).minus) (x : M) :
    A4Geom.projMinusW W g o x (formVec4 W Φ x) = formVec4 W Φ x := by
  rw [StarComplex4.Data.mem_minus] at hΦ
  change (1 / 2 : ℝ) • (A4Geom.projFibre W x (formVec4 W Φ x) -
    W.tauFibre g o x (formVec4 W Φ x)) = _
  rw [projFibre_formVec4, tauFibre_formVec4, hΦ]
  change (1 / 2 : ℝ) • (chiralValueLinear W x Φ - chiralValueLinear W x (-Φ)) = _
  rw [map_neg, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
  norm_num
  rfl

end IndexTheory.Collar
