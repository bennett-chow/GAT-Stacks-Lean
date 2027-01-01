import IndexTheory.Hodge.WeylGlue
import IndexTheory.Geometry.CollarOmegaPlusWhitney
import IndexTheory.Geometry.CollarHalfBoundary

/-! # Smooth scalar cutoffs preserve signature chirality -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace IndexTheory
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
local notation "FormsM" => DifferentialForm (𝓡 4) M 0 × DifferentialForm (𝓡 4) M 1 ×
  DifferentialForm (𝓡 4) M 2 × DifferentialForm (𝓡 4) M 3 × DifferentialForm (𝓡 4) M 4

/-- Multiplication of a full form tuple by a smooth scalar function. -/
def signatureTupleCutoff (χ : M → ℝ) (hχ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ)
    (Φ : FormsM) : FormsM :=
  (Weyl.formCutoff χ hχ Φ.1, Weyl.formCutoff χ hχ Φ.2.1, Weyl.formCutoff χ hχ Φ.2.2.1,
    Weyl.formCutoff χ hχ Φ.2.2.2.1, Weyl.formCutoff χ hχ Φ.2.2.2.2)

/-- Scalar cutoffs commute with the pointwise signature involution. -/
theorem tau_signatureTupleCutoff (g : SmoothRiemannianMetric (𝓡 4) M)
    (o : ManifoldOrientation (𝓡 4) M 4)
    (χ : M → ℝ) (hχ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ) (Φ : FormsM) :
    (signatureComplex4 g o).tau (signatureTupleCutoff χ hχ Φ) =
      signatureTupleCutoff χ hχ ((signatureComplex4 g o).tau Φ) := by
  change (-metricHodgeStarFourForm g o (Weyl.formCutoff χ hχ Φ.2.2.2.2),
    metricHodgeStarThreeForm g o (Weyl.formCutoff χ hχ Φ.2.2.2.1),
    metricHodgeStarTwoForm g o (Weyl.formCutoff χ hχ Φ.2.2.1),
    -metricHodgeStarOneForm g o (Weyl.formCutoff χ hχ Φ.2.1),
    -metricHodgeStarZeroForm4 g o (Weyl.formCutoff χ hχ Φ.1)) =
    (Weyl.formCutoff χ hχ (-metricHodgeStarFourForm g o Φ.2.2.2.2),
    Weyl.formCutoff χ hχ (metricHodgeStarThreeForm g o Φ.2.2.2.1),
    Weyl.formCutoff χ hχ (metricHodgeStarTwoForm g o Φ.2.2.1),
    Weyl.formCutoff χ hχ (-metricHodgeStarOneForm g o Φ.2.1),
    Weyl.formCutoff χ hχ (-metricHodgeStarZeroForm4 g o Φ.1))
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · apply ContMDiffSection.ext
    intro x
    ext v
    simp only [DifferentialForm.neg_apply,
      metricHodgeStarFourForm_apply_apply, Weyl.formCutoff_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    have hd := topFormDensity_eq_of_eq_smul g o (Weyl.formCutoff χ hχ Φ.2.2.2.2) x
      (χ x * topFormDensity g o Φ.2.2.2.2 x) (by
        rw [Weyl.formCutoff_apply, eq_topFormDensity_smul g o Φ.2.2.2.2 x, smul_smul])
    rw [hd]
    ring
  · apply ContMDiffSection.ext
    intro x
    simp only [metricHodgeStarThreeForm_apply, Weyl.formCutoff_apply, map_smul]
  · apply ContMDiffSection.ext
    intro x
    simp only [metricHodgeStarTwoForm_apply, Weyl.formCutoff_apply, map_smul]
  · apply ContMDiffSection.ext
    intro x
    simp only [DifferentialForm.neg_apply, metricHodgeStarOneForm_apply,
      Weyl.formCutoff_apply, map_smul]
    exact smul_comm _ _ _
  · apply ContMDiffSection.ext
    intro x
    simp only [DifferentialForm.neg_apply, metricHodgeStarZeroForm4_apply,
      Weyl.formCutoff_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, smul_smul]
    congr 1
    ring

/-- Cutoffs preserve the positive signature eigenspace. -/
theorem signatureTupleCutoff_mem_plus (g : SmoothRiemannianMetric (𝓡 4) M)
    (o : ManifoldOrientation (𝓡 4) M 4)
    (χ : M → ℝ) (hχ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ) (Φ : FormsM)
    (hΦ : Φ ∈ (signatureComplex4 g o).plus) :
    signatureTupleCutoff χ hχ Φ ∈ (signatureComplex4 g o).plus := by
  rw [StarComplex4.Data.mem_plus] at hΦ ⊢
  rw [tau_signatureTupleCutoff, hΦ]

/-- Cutoffs preserve the negative signature eigenspace. -/
theorem signatureTupleCutoff_mem_minus (g : SmoothRiemannianMetric (𝓡 4) M)
    (o : ManifoldOrientation (𝓡 4) M 4)
    (χ : M → ℝ) (hχ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ) (Φ : FormsM)
    (hΦ : Φ ∈ (signatureComplex4 g o).minus) :
    signatureTupleCutoff χ hχ Φ ∈ (signatureComplex4 g o).minus := by
  rw [StarComplex4.Data.mem_minus] at hΦ ⊢
  rw [tau_signatureTupleCutoff, hΦ]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;>
    apply ContMDiffSection.ext <;> intro x <;>
    simp only [signatureTupleCutoff, Prod.fst_neg, Prod.snd_neg, DifferentialForm.neg_apply,
      Weyl.formCutoff_apply]
  all_goals exact smul_comm _ _ _

/-- The cutoff tuple vanishes outside the scalar support. -/
theorem signatureTupleCutoff_vanishes (χ : M → ℝ)
    (hχ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ) (Φ : FormsM) :
    TupleVanishesOn (signatureTupleCutoff χ hχ Φ) (tsupport χ)ᶜ := by
  intro x hx
  have hz : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [signatureTupleCutoff, Weyl.formCutoff_apply, hz, zero_smul]

/-- Whitney coordinates preserve multiplication by the scalar cutoff. -/
theorem formVec4_signatureTupleCutoff (W : Whitney.Data (EuclideanSpace ℝ (Fin 4)) M)
    (χ : M → ℝ) (hχ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ) (Φ : FormsM) (x : M) :
    Collar.formVec4 W (signatureTupleCutoff χ hχ Φ) x = χ x • Collar.formVec4 W Φ x := by
  change ((W.ι 0 x) (χ x • Φ.1 x), (W.ι 1 x) (χ x • Φ.2.1 x),
    (W.ι 2 x) (χ x • Φ.2.2.1 x), (W.ι 3 x) (χ x • Φ.2.2.2.1 x),
    (W.ι 4 x) (χ x • Φ.2.2.2.2 x)) =
    (χ x • (W.ι 0 x) (Φ.1 x), χ x • (W.ι 1 x) (Φ.2.1 x),
      χ x • (W.ι 2 x) (Φ.2.2.1 x), χ x • (W.ι 3 x) (Φ.2.2.2.1 x),
      χ x • (W.ι 4 x) (Φ.2.2.2.2 x))
  exact Prod.ext ((W.ι 0 x).map_smul _ _) (Prod.ext ((W.ι 1 x).map_smul _ _)
    (Prod.ext ((W.ι 2 x).map_smul _ _) (Prod.ext ((W.ι 3 x).map_smul _ _) ((W.ι 4 x).map_smul _ _))))
end IndexTheory
