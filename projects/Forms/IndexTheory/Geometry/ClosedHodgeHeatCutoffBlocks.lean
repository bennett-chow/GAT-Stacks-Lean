import IndexTheory.Geometry.ClosedHodgeHeatCutoffKernels
import IndexTheory.Geometry.HodgeStarScalarCutoff
import IndexTheory.Geometry.SignatureDiracSquare
import IndexTheory.Analysis.ZeroFormHeatCutoffKernels
import IndexTheory.Analysis.OneFormHeatCutoffKernels
import IndexTheory.Analysis.TwoFormHeatCutoffKernels

/-! # Degreewise formulas for the actual full-form cutoff heat operators -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory.A4Geom
open Analysis Collar
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]
variable (W : Whitney.Data Euclidean4 M) (g : SmoothRiemannianMetric (𝓡 4) M)
  (o : ManifoldOrientation (𝓡 4) M 4)

omit [T2Space M] [CompactSpace M] in
private theorem formVec_zero_value (α : DifferentialForm (𝓡 4) M 0) (y : M) :
    W.formVec 0 α y ![] = α y ![] := by
  change α y (fun i => W.P y (![] i)) = α y ![]
  exact congrArg (α y) (Subsingleton.elim _ _)

omit [T2Space M] [CompactSpace M] in
private theorem constForm_zero_value (b : EuclideanSpace ℝ (Fin W.n) [⋀^Fin 0]→L[ℝ] ℝ) (y : M) :
    W.constForm 0 b y ![] = b ![] := by
  change b (fun i => W.J y (![] i)) = b ![]
  exact congrArg b (Subsingleton.elim _ _)

omit [T2Space M] [CompactSpace M] in
private theorem formVec_star_one (α : DifferentialForm (𝓡 4) M 1) (x : M) :
    W.formVec 3 (metricHodgeStarOneForm g o α) x =
      W.opCoord (metricHodgeStarOneForm g o).toLinearMap x (W.formVec 1 α x) := by
  exact (W.opCoord_formVec (metricHodgeStarOneForm g o).toLinearMap
    (metricHodgeStarOneForm_pointwise g o) α x).symm

omit [T2Space M] [CompactSpace M] in
private theorem formVec_star_zero (α : DifferentialForm (𝓡 4) M 0) (x : M) :
    W.formVec 4 (metricHodgeStarZeroForm4 g o α) x =
      W.opCoord (metricHodgeStarZeroFormEquiv4 g o).toLinearMap x (W.formVec 0 α x) := by
  exact (W.opCoord_formVec (metricHodgeStarZeroFormEquiv4 g o).toLinearMap
    (metricHodgeStarZeroForm4_pointwise g o) α x).symm

/-- The actual full cutoff laplacian kernel is the five-degree block with
Hodge-star conjugation in the complementary degrees. -/
theorem closedHodgeHeatCutoffLaplacianKernel_eq_block (χ : C^∞⟮(𝓡 4), M; ℝ⟯)
    {t : ℝ} (ht : 0 < t) (x y : M) :
    closedHodgeHeatCutoffLaplacianKernel W g o χ χ.contMDiff t x y = Whitney.FormFibre4.blockDiag
      (zeroFormHeatCutoffLaplacianKernel g W χ t x y)
      (oneFormHeatCutoffLaplacianKernel g o W χ t x y)
      (twoFormHeatCutoffLaplacianKernel g o W χ t x y)
      ((W.opCoord (metricHodgeStarOneForm g o).toLinearMap x).comp
        ((oneFormHeatCutoffLaplacianKernel g o W χ t x y).comp
          (W.opCoord (metricHodgeStarOneForm g o).symm.toLinearMap y)))
      ((W.opCoord (metricHodgeStarZeroFormEquiv4 g o).toLinearMap x).comp
        ((zeroFormHeatCutoffLaplacianKernel g W χ t x y).comp
          (W.opCoord (metricHodgeStarZeroFormEquiv4 g o).symm.toLinearMap y))) := by
  apply ContinuousLinearMap.ext
  intro b
  rw [closedHodgeHeatCutoffLaplacianKernel, closedHodgeHeatOperatorKernel_apply W g o _ ht]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · simp only [LinearMap.comp_apply, dirac_dirac_apply,
      closedHodgeHeatColumn_apply]
    change W.formVec 0 (metricHodgeLaplacianZeroForm g o (χ • ((W.constForm 0 b.1 y ![]) • DifferentialForm.ofFunction (fun z => DifferentialGeometry.Analysis.HeatEquation.heatKernel g t z y) (DifferentialGeometry.Analysis.HeatEquation.heatKernel_left_contMDiff g ht y)))) x = _
    rw [constForm_zero_value]
    exact (zeroFormHeatCutoffLaplacianKernel_apply g W o χ ht x y b.1).symm
  · simp only [LinearMap.comp_apply, dirac_dirac_apply,
      closedHodgeHeatColumn_apply]
    change W.formVec 1 (metricHodgeLaplacianOneForm g o (χ • (oneFormHeatKernelColumn g o t ht y (W.ρ 1 y b.2.1)))) x = _
    exact (oneFormHeatCutoffLaplacianKernel_apply g o W χ ht x y b.2.1).symm
  · simp only [LinearMap.comp_apply, dirac_dirac_apply,
      closedHodgeHeatColumn_apply]
    change W.formVec 2 (metricHodgeLaplacianTwoForm g o (χ • (twoFormHeatKernelColumn g o t ht y (W.ρ 2 y b.2.2.1)))) x = _
    exact (twoFormHeatCutoffLaplacianKernel_apply g o W χ ht x y b.2.2.1).symm
  · simp only [LinearMap.comp_apply, dirac_dirac_apply,
      closedHodgeHeatColumn_apply]
    change W.formVec 3 (metricHodgeLaplacianThreeForm g o (χ • (metricHodgeStarOneForm g o (oneFormHeatKernelColumn g o t ht y ((metricHodgeStarOneForm g o).symm (W.constForm 3 b.2.2.2.1) y))))) x = _
    rw [← metricHodgeStarOneForm_smul_function, metricHodgeLaplacianThreeForm_hodgeStarOneForm]
    rw [formVec_star_one]
    change _ = (W.opCoord (metricHodgeStarOneForm g o).toLinearMap x)
      (oneFormHeatCutoffLaplacianKernel g o W χ t x y
        (W.opCoord (metricHodgeStarOneForm g o).symm.toLinearMap y b.2.2.2.1))
    apply congrArg (W.opCoord (metricHodgeStarOneForm g o).toLinearMap x)
    rw [oneFormHeatCutoffLaplacianKernel_apply g o W χ ht, Whitney.Data.opCoord_apply]
    change W.formVec 1 _ x = W.formVec 1 _ x
    have hv : W.ρ 1 y (W.formVec 1
        ((metricHodgeStarOneForm g o).symm (W.constForm 3 b.2.2.2.1)) y) =
        (metricHodgeStarOneForm g o).symm (W.constForm 3 b.2.2.2.1) y :=
      W.ρ_ι 1 y ((metricHodgeStarOneForm g o).symm (W.constForm 3 b.2.2.2.1) y)
    exact congrArg (fun a : TangentSpace (𝓡 4) y [⋀^Fin 1]→L[ℝ] ℝ =>
      W.formVec 1 (metricHodgeLaplacianOneForm g o (χ • (oneFormHeatKernelColumn g o t ht y a))) x) hv.symm
  · simp only [LinearMap.comp_apply, dirac_dirac_apply,
      closedHodgeHeatColumn_apply]
    change W.formVec 4 (metricHodgeLaplacianFourForm g o (χ • (metricHodgeStarZeroForm4 g o (((metricHodgeStarFourForm g o (W.constForm 4 b.2.2.2.2)) y ![]) • DifferentialForm.ofFunction (fun z => DifferentialGeometry.Analysis.HeatEquation.heatKernel g t z y) (DifferentialGeometry.Analysis.HeatEquation.heatKernel_left_contMDiff g ht y))))) x = _
    rw [← metricHodgeStarZeroForm4_smul_function, metricHodgeLaplacianFourForm_hodgeStarZeroForm4]
    rw [formVec_star_zero]
    change _ = (W.opCoord (metricHodgeStarZeroFormEquiv4 g o).toLinearMap x)
      (zeroFormHeatCutoffLaplacianKernel g W χ t x y
        (W.opCoord (metricHodgeStarZeroFormEquiv4 g o).symm.toLinearMap y b.2.2.2.2))
    apply congrArg (W.opCoord (metricHodgeStarZeroFormEquiv4 g o).toLinearMap x)
    rw [zeroFormHeatCutoffLaplacianKernel_apply g W o χ ht, Whitney.Data.opCoord_apply, formVec_zero_value]
    rfl

/-- The actual full cutoff residual kernel is the five-degree block with
Hodge-star conjugation in the complementary degrees. -/
theorem closedHodgeHeatCutoffResidualKernel_eq_block (χ : C^∞⟮(𝓡 4), M; ℝ⟯)
    {t : ℝ} (ht : 0 < t) (x y : M) :
    closedHodgeHeatCutoffResidualKernel W g o χ χ.contMDiff t x y = Whitney.FormFibre4.blockDiag
      (zeroFormHeatCutoffResidualKernel g W χ t x y)
      (oneFormHeatCutoffResidualKernel g o W χ t x y)
      (twoFormHeatCutoffResidualKernel g o W χ t x y)
      ((W.opCoord (metricHodgeStarOneForm g o).toLinearMap x).comp
        ((oneFormHeatCutoffResidualKernel g o W χ t x y).comp
          (W.opCoord (metricHodgeStarOneForm g o).symm.toLinearMap y)))
      ((W.opCoord (metricHodgeStarZeroFormEquiv4 g o).toLinearMap x).comp
        ((zeroFormHeatCutoffResidualKernel g W χ t x y).comp
          (W.opCoord (metricHodgeStarZeroFormEquiv4 g o).symm.toLinearMap y))) := by
  apply ContinuousLinearMap.ext
  intro b
  rw [closedHodgeHeatCutoffResidualKernel, closedHodgeHeatOperatorKernel_apply W g o _ ht]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · simp only [LinearMap.comp_apply, LinearMap.sub_apply, dirac_dirac_apply,
      closedHodgeHeatColumn_apply]
    change W.formVec 0 ((metricHodgeLaplacianZeroForm g o (χ • ((W.constForm 0 b.1 y ![]) • DifferentialForm.ofFunction (fun z => DifferentialGeometry.Analysis.HeatEquation.heatKernel g t z y) (DifferentialGeometry.Analysis.HeatEquation.heatKernel_left_contMDiff g ht y)))) - χ • metricHodgeLaplacianZeroForm g o ((W.constForm 0 b.1 y ![]) • DifferentialForm.ofFunction (fun z => DifferentialGeometry.Analysis.HeatEquation.heatKernel g t z y) (DifferentialGeometry.Analysis.HeatEquation.heatKernel_left_contMDiff g ht y))) x = _
    rw [constForm_zero_value]
    exact (zeroFormHeatCutoffResidualKernel_apply g W o χ ht x y b.1).symm
  · simp only [LinearMap.comp_apply, LinearMap.sub_apply, dirac_dirac_apply,
      closedHodgeHeatColumn_apply]
    change W.formVec 1 ((metricHodgeLaplacianOneForm g o (χ • (oneFormHeatKernelColumn g o t ht y (W.ρ 1 y b.2.1)))) - χ • metricHodgeLaplacianOneForm g o (oneFormHeatKernelColumn g o t ht y (W.ρ 1 y b.2.1))) x = _
    exact (oneFormHeatCutoffResidualKernel_apply g o W χ ht x y b.2.1).symm
  · simp only [LinearMap.comp_apply, LinearMap.sub_apply, dirac_dirac_apply,
      closedHodgeHeatColumn_apply]
    change W.formVec 2 ((metricHodgeLaplacianTwoForm g o (χ • (twoFormHeatKernelColumn g o t ht y (W.ρ 2 y b.2.2.1)))) - χ • metricHodgeLaplacianTwoForm g o (twoFormHeatKernelColumn g o t ht y (W.ρ 2 y b.2.2.1))) x = _
    exact (twoFormHeatCutoffResidualKernel_apply g o W χ ht x y b.2.2.1).symm
  · simp only [LinearMap.comp_apply, LinearMap.sub_apply, dirac_dirac_apply,
      closedHodgeHeatColumn_apply]
    change W.formVec 3 ((metricHodgeLaplacianThreeForm g o (χ • (metricHodgeStarOneForm g o (oneFormHeatKernelColumn g o t ht y ((metricHodgeStarOneForm g o).symm (W.constForm 3 b.2.2.2.1) y))))) - χ • metricHodgeLaplacianThreeForm g o (metricHodgeStarOneForm g o (oneFormHeatKernelColumn g o t ht y ((metricHodgeStarOneForm g o).symm (W.constForm 3 b.2.2.2.1) y)))) x = _
    rw [← metricHodgeStarOneForm_smul_function, metricHodgeLaplacianThreeForm_hodgeStarOneForm]
    rw [metricHodgeLaplacianThreeForm_hodgeStarOneForm, ← metricHodgeStarOneForm_smul_function, ← map_sub (metricHodgeStarOneForm g o)]
    rw [formVec_star_one]
    change _ = (W.opCoord (metricHodgeStarOneForm g o).toLinearMap x)
      (oneFormHeatCutoffResidualKernel g o W χ t x y
        (W.opCoord (metricHodgeStarOneForm g o).symm.toLinearMap y b.2.2.2.1))
    apply congrArg (W.opCoord (metricHodgeStarOneForm g o).toLinearMap x)
    rw [oneFormHeatCutoffResidualKernel_apply g o W χ ht, Whitney.Data.opCoord_apply]
    change W.formVec 1 _ x = W.formVec 1 _ x
    have hv : W.ρ 1 y (W.formVec 1
        ((metricHodgeStarOneForm g o).symm (W.constForm 3 b.2.2.2.1)) y) =
        (metricHodgeStarOneForm g o).symm (W.constForm 3 b.2.2.2.1) y :=
      W.ρ_ι 1 y ((metricHodgeStarOneForm g o).symm (W.constForm 3 b.2.2.2.1) y)
    exact congrArg (fun a : TangentSpace (𝓡 4) y [⋀^Fin 1]→L[ℝ] ℝ =>
      W.formVec 1 ((metricHodgeLaplacianOneForm g o (χ • (oneFormHeatKernelColumn g o t ht y a)) - χ • metricHodgeLaplacianOneForm g o (oneFormHeatKernelColumn g o t ht y a))) x) hv.symm
  · simp only [LinearMap.comp_apply, LinearMap.sub_apply, dirac_dirac_apply,
      closedHodgeHeatColumn_apply]
    change W.formVec 4 ((metricHodgeLaplacianFourForm g o (χ • (metricHodgeStarZeroForm4 g o (((metricHodgeStarFourForm g o (W.constForm 4 b.2.2.2.2)) y ![]) • DifferentialForm.ofFunction (fun z => DifferentialGeometry.Analysis.HeatEquation.heatKernel g t z y) (DifferentialGeometry.Analysis.HeatEquation.heatKernel_left_contMDiff g ht y))))) - χ • metricHodgeLaplacianFourForm g o (metricHodgeStarZeroForm4 g o (((metricHodgeStarFourForm g o (W.constForm 4 b.2.2.2.2)) y ![]) • DifferentialForm.ofFunction (fun z => DifferentialGeometry.Analysis.HeatEquation.heatKernel g t z y) (DifferentialGeometry.Analysis.HeatEquation.heatKernel_left_contMDiff g ht y)))) x = _
    rw [← metricHodgeStarZeroForm4_smul_function, metricHodgeLaplacianFourForm_hodgeStarZeroForm4]
    rw [metricHodgeLaplacianFourForm_hodgeStarZeroForm4, ← metricHodgeStarZeroForm4_smul_function, ← map_sub (metricHodgeStarZeroForm4 g o)]
    rw [formVec_star_zero]
    change _ = (W.opCoord (metricHodgeStarZeroFormEquiv4 g o).toLinearMap x)
      (zeroFormHeatCutoffResidualKernel g W χ t x y
        (W.opCoord (metricHodgeStarZeroFormEquiv4 g o).symm.toLinearMap y b.2.2.2.2))
    apply congrArg (W.opCoord (metricHodgeStarZeroFormEquiv4 g o).toLinearMap x)
    rw [zeroFormHeatCutoffResidualKernel_apply g W o χ ht, Whitney.Data.opCoord_apply, formVec_zero_value]
    rfl

/-- The actual full cutoff residuallaplacian kernel is the five-degree block with
Hodge-star conjugation in the complementary degrees. -/
theorem closedHodgeHeatCutoffResidualLaplacianKernel_eq_block (χ : C^∞⟮(𝓡 4), M; ℝ⟯)
    {t : ℝ} (ht : 0 < t) (x y : M) :
    closedHodgeHeatCutoffResidualLaplacianKernel W g o χ χ.contMDiff t x y = Whitney.FormFibre4.blockDiag
      (zeroFormHeatCutoffResidualLaplacianKernel g W χ t x y)
      (oneFormHeatCutoffResidualLaplacianKernel g o W χ t x y)
      (twoFormHeatCutoffResidualLaplacianKernel g o W χ t x y)
      ((W.opCoord (metricHodgeStarOneForm g o).toLinearMap x).comp
        ((oneFormHeatCutoffResidualLaplacianKernel g o W χ t x y).comp
          (W.opCoord (metricHodgeStarOneForm g o).symm.toLinearMap y)))
      ((W.opCoord (metricHodgeStarZeroFormEquiv4 g o).toLinearMap x).comp
        ((zeroFormHeatCutoffResidualLaplacianKernel g W χ t x y).comp
          (W.opCoord (metricHodgeStarZeroFormEquiv4 g o).symm.toLinearMap y))) := by
  apply ContinuousLinearMap.ext
  intro b
  rw [closedHodgeHeatCutoffResidualLaplacianKernel, closedHodgeHeatOperatorKernel_apply W g o _ ht]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · simp only [LinearMap.comp_apply, LinearMap.sub_apply, dirac_dirac_apply,
      closedHodgeHeatColumn_apply]
    change W.formVec 0 (metricHodgeLaplacianZeroForm g o ((metricHodgeLaplacianZeroForm g o (χ • ((W.constForm 0 b.1 y ![]) • DifferentialForm.ofFunction (fun z => DifferentialGeometry.Analysis.HeatEquation.heatKernel g t z y) (DifferentialGeometry.Analysis.HeatEquation.heatKernel_left_contMDiff g ht y)))) - χ • metricHodgeLaplacianZeroForm g o ((W.constForm 0 b.1 y ![]) • DifferentialForm.ofFunction (fun z => DifferentialGeometry.Analysis.HeatEquation.heatKernel g t z y) (DifferentialGeometry.Analysis.HeatEquation.heatKernel_left_contMDiff g ht y)))) x = _
    rw [constForm_zero_value]
    exact (zeroFormHeatCutoffResidualLaplacianKernel_apply g W o χ ht x y b.1).symm
  · simp only [LinearMap.comp_apply, LinearMap.sub_apply, dirac_dirac_apply,
      closedHodgeHeatColumn_apply]
    change W.formVec 1 (metricHodgeLaplacianOneForm g o ((metricHodgeLaplacianOneForm g o (χ • (oneFormHeatKernelColumn g o t ht y (W.ρ 1 y b.2.1)))) - χ • metricHodgeLaplacianOneForm g o (oneFormHeatKernelColumn g o t ht y (W.ρ 1 y b.2.1)))) x = _
    exact (oneFormHeatCutoffResidualLaplacianKernel_apply g o W χ ht x y b.2.1).symm
  · simp only [LinearMap.comp_apply, LinearMap.sub_apply, dirac_dirac_apply,
      closedHodgeHeatColumn_apply]
    change W.formVec 2 (metricHodgeLaplacianTwoForm g o ((metricHodgeLaplacianTwoForm g o (χ • (twoFormHeatKernelColumn g o t ht y (W.ρ 2 y b.2.2.1)))) - χ • metricHodgeLaplacianTwoForm g o (twoFormHeatKernelColumn g o t ht y (W.ρ 2 y b.2.2.1)))) x = _
    exact (twoFormHeatCutoffResidualLaplacianKernel_apply g o W χ ht x y b.2.2.1).symm
  · simp only [LinearMap.comp_apply, LinearMap.sub_apply, dirac_dirac_apply,
      closedHodgeHeatColumn_apply]
    change W.formVec 3 (metricHodgeLaplacianThreeForm g o ((metricHodgeLaplacianThreeForm g o (χ • (metricHodgeStarOneForm g o (oneFormHeatKernelColumn g o t ht y ((metricHodgeStarOneForm g o).symm (W.constForm 3 b.2.2.2.1) y))))) - χ • metricHodgeLaplacianThreeForm g o (metricHodgeStarOneForm g o (oneFormHeatKernelColumn g o t ht y ((metricHodgeStarOneForm g o).symm (W.constForm 3 b.2.2.2.1) y))))) x = _
    rw [← metricHodgeStarOneForm_smul_function, metricHodgeLaplacianThreeForm_hodgeStarOneForm]
    rw [metricHodgeLaplacianThreeForm_hodgeStarOneForm, ← metricHodgeStarOneForm_smul_function, ← map_sub (metricHodgeStarOneForm g o)]
    rw [metricHodgeLaplacianThreeForm_hodgeStarOneForm]
    rw [formVec_star_one]
    change _ = (W.opCoord (metricHodgeStarOneForm g o).toLinearMap x)
      (oneFormHeatCutoffResidualLaplacianKernel g o W χ t x y
        (W.opCoord (metricHodgeStarOneForm g o).symm.toLinearMap y b.2.2.2.1))
    apply congrArg (W.opCoord (metricHodgeStarOneForm g o).toLinearMap x)
    rw [oneFormHeatCutoffResidualLaplacianKernel_apply g o W χ ht, Whitney.Data.opCoord_apply]
    change W.formVec 1 _ x = W.formVec 1 _ x
    have hv : W.ρ 1 y (W.formVec 1
        ((metricHodgeStarOneForm g o).symm (W.constForm 3 b.2.2.2.1)) y) =
        (metricHodgeStarOneForm g o).symm (W.constForm 3 b.2.2.2.1) y :=
      W.ρ_ι 1 y ((metricHodgeStarOneForm g o).symm (W.constForm 3 b.2.2.2.1) y)
    exact congrArg (fun a : TangentSpace (𝓡 4) y [⋀^Fin 1]→L[ℝ] ℝ =>
      W.formVec 1 (metricHodgeLaplacianOneForm g o (metricHodgeLaplacianOneForm g o (χ • (oneFormHeatKernelColumn g o t ht y a)) - χ • metricHodgeLaplacianOneForm g o (oneFormHeatKernelColumn g o t ht y a))) x) hv.symm
  · simp only [LinearMap.comp_apply, LinearMap.sub_apply, dirac_dirac_apply,
      closedHodgeHeatColumn_apply]
    change W.formVec 4 (metricHodgeLaplacianFourForm g o ((metricHodgeLaplacianFourForm g o (χ • (metricHodgeStarZeroForm4 g o (((metricHodgeStarFourForm g o (W.constForm 4 b.2.2.2.2)) y ![]) • DifferentialForm.ofFunction (fun z => DifferentialGeometry.Analysis.HeatEquation.heatKernel g t z y) (DifferentialGeometry.Analysis.HeatEquation.heatKernel_left_contMDiff g ht y))))) - χ • metricHodgeLaplacianFourForm g o (metricHodgeStarZeroForm4 g o (((metricHodgeStarFourForm g o (W.constForm 4 b.2.2.2.2)) y ![]) • DifferentialForm.ofFunction (fun z => DifferentialGeometry.Analysis.HeatEquation.heatKernel g t z y) (DifferentialGeometry.Analysis.HeatEquation.heatKernel_left_contMDiff g ht y))))) x = _
    rw [← metricHodgeStarZeroForm4_smul_function, metricHodgeLaplacianFourForm_hodgeStarZeroForm4]
    rw [metricHodgeLaplacianFourForm_hodgeStarZeroForm4, ← metricHodgeStarZeroForm4_smul_function, ← map_sub (metricHodgeStarZeroForm4 g o)]
    rw [metricHodgeLaplacianFourForm_hodgeStarZeroForm4]
    rw [formVec_star_zero]
    change _ = (W.opCoord (metricHodgeStarZeroFormEquiv4 g o).toLinearMap x)
      (zeroFormHeatCutoffResidualLaplacianKernel g W χ t x y
        (W.opCoord (metricHodgeStarZeroFormEquiv4 g o).symm.toLinearMap y b.2.2.2.2))
    apply congrArg (W.opCoord (metricHodgeStarZeroFormEquiv4 g o).toLinearMap x)
    rw [zeroFormHeatCutoffResidualLaplacianKernel_apply g W o χ ht, Whitney.Data.opCoord_apply, formVec_zero_value]
    rfl

end IndexTheory.A4Geom
