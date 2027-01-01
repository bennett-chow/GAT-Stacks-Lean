import IndexTheory.Geometry.ClosedHodgeHeatOperatorKernel
import IndexTheory.Geometry.SignatureTupleCutoff

/-! # Actual full-form cutoff Laplacian and residual heat kernels -/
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

omit [T2Space M] [CompactSpace M] in
private def tupleCutoffLinear (ψ : M → ℝ) (hψ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ψ) :
    FormsM →ₗ[ℝ] FormsM where
  toFun Φ := signatureTupleCutoff ψ hψ Φ
  map_add' Φ Ψ := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;>
      apply ContMDiffSection.ext <;> intro x <;>
      simp only [signatureTupleCutoff, Prod.fst_add, Prod.snd_add, Weyl.formCutoff_apply,
        DifferentialForm.add_apply, smul_add]
  map_smul' r Φ := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;>
      apply ContMDiffSection.ext <;> intro x <;>
      simp only [signatureTupleCutoff, Prod.smul_fst, Prod.smul_snd, Weyl.formCutoff_apply,
        DifferentialForm.smul_apply, RingHom.id_apply]
    all_goals exact smul_comm _ _ _

/-- The actual squared-Dirac operator applied to the output-cutoff heat column. -/
def closedHodgeHeatCutoffLaplacianKernel (ψ : M → ℝ)
    (hψ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ψ) (t : ℝ) (x y : M) :
    Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n :=
  closedHodgeHeatOperatorKernel W g o
    (((signatureComplex4 g o).dirac.comp (signatureComplex4 g o).dirac).comp
      (tupleCutoffLinear ψ hψ)) t x y

/-- The actual cutoff residual, with sign `∂t(ψH)+D²(ψH)=[D²,ψ]H`. -/
def closedHodgeHeatCutoffResidualKernel (ψ : M → ℝ)
    (hψ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ψ) (t : ℝ) (x y : M) :
    Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n :=
  closedHodgeHeatOperatorKernel W g o
    ((((signatureComplex4 g o).dirac.comp (signatureComplex4 g o).dirac).comp
      (tupleCutoffLinear ψ hψ)) -
      (tupleCutoffLinear ψ hψ).comp ((signatureComplex4 g o).dirac.comp
        (signatureComplex4 g o).dirac)) t x y

/-- The actual squared-Dirac derivative of the cutoff residual column. -/
def closedHodgeHeatCutoffResidualLaplacianKernel (ψ : M → ℝ)
    (hψ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ψ) (t : ℝ) (x y : M) :
    Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n :=
  closedHodgeHeatOperatorKernel W g o
    (((signatureComplex4 g o).dirac.comp (signatureComplex4 g o).dirac).comp
      ((((signatureComplex4 g o).dirac.comp (signatureComplex4 g o).dirac).comp
        (tupleCutoffLinear ψ hψ)) -
        (tupleCutoffLinear ψ hψ).comp ((signatureComplex4 g o).dirac.comp
          (signatureComplex4 g o).dirac))) t x y

/-- Evaluation of the cutoff Laplacian kernel on an actual source form. -/
theorem closedHodgeHeatCutoffLaplacianKernel_apply_form (ψ : M → ℝ)
    (hψ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ψ) {t : ℝ} (ht : 0 < t) (x y : M) (Φ : FormsM) :
    closedHodgeHeatCutoffLaplacianKernel W g o ψ hψ t x y (Collar.formVec4 W Φ y) =
      Collar.formVec4 W ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac
        (signatureTupleCutoff ψ hψ (closedHodgeHeatColumn g o t ht y Φ)))) x := by
  exact closedHodgeHeatOperatorKernel_apply_form W g o _ ht x y Φ

/-- Evaluation of the residual kernel retains the same original column and metric. -/
theorem closedHodgeHeatCutoffResidualKernel_apply_form (ψ : M → ℝ)
    (hψ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ψ) {t : ℝ} (ht : 0 < t) (x y : M) (Φ : FormsM) :
    closedHodgeHeatCutoffResidualKernel W g o ψ hψ t x y (Collar.formVec4 W Φ y) =
      Collar.formVec4 W
        ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac
          (signatureTupleCutoff ψ hψ (closedHodgeHeatColumn g o t ht y Φ))) -
        signatureTupleCutoff ψ hψ ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac
          (closedHodgeHeatColumn g o t ht y Φ)))) x := by
  exact closedHodgeHeatOperatorKernel_apply_form W g o _ ht x y Φ

/-- The second graph component is the actual squared-Dirac residual derivative. -/
theorem closedHodgeHeatCutoffResidualLaplacianKernel_apply_form (ψ : M → ℝ)
    (hψ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ψ) {t : ℝ} (ht : 0 < t) (x y : M) (Φ : FormsM) :
    closedHodgeHeatCutoffResidualLaplacianKernel W g o ψ hψ t x y (Collar.formVec4 W Φ y) =
      Collar.formVec4 W ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac
        ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac
          (signatureTupleCutoff ψ hψ (closedHodgeHeatColumn g o t ht y Φ))) -
        signatureTupleCutoff ψ hψ ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac
          (closedHodgeHeatColumn g o t ht y Φ)))))) x := by
  exact closedHodgeHeatOperatorKernel_apply_form W g o _ ht x y Φ

end IndexTheory.A4Geom
