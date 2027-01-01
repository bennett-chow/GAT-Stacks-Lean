import IndexTheory.Analysis.ScalarHeatCutoffContinuity
import IndexTheory.Analysis.ContinuousLinearMapDerivative
import IndexTheory.Geometry.ZeroFormLaplacianBridge
import IndexTheory.Geometry.WhitneyFormSection
import IndexTheory.Geometry.WhitneyZeroFormTransfer
import DifferentialGeometry.Analysis.Heat.Kernel.Regularity

/-! # Actual scalar heat cutoff kernels on Whitney zero-forms -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace M] [T2Space M]
variable (g : SmoothRiemannianMetric 𝓘(ℝ,E) M) (W : Whitney.Data E M)
local notation "V0" => EuclideanSpace ℝ (Fin W.n) [⋀^Fin 0]→L[ℝ] ℝ

/-- The scalar Hodge Laplacian of the output-cutoff heat kernel, in Whitney fibres. -/
def zeroFormHeatCutoffLaplacianKernel (χ : C^∞⟮𝓘(ℝ,E), M; ℝ⟯) (t : ℝ) (x y : M) :
    V0 →L[ℝ] V0 :=
  (-laplacian (LeviCivita g) g (fun z => χ z * heatKernel g t z y) x) •
    ContinuousLinearMap.id ℝ V0

/-- The actual scalar cutoff commutator `[Δ,χ]` applied to the heat kernel. -/
def zeroFormHeatCutoffResidualKernel (χ : C^∞⟮𝓘(ℝ,E), M; ℝ⟯) (t : ℝ) (x y : M) :
    V0 →L[ℝ] V0 :=
  (χ x * laplacian (LeviCivita g) g (fun z => heatKernel g t z y) x -
    laplacian (LeviCivita g) g (fun z => χ z * heatKernel g t z y) x) •
    ContinuousLinearMap.id ℝ V0

/-- The Hodge Laplacian of the actual scalar cutoff residual. -/
def zeroFormHeatCutoffResidualLaplacianKernel (χ : C^∞⟮𝓘(ℝ,E), M; ℝ⟯)
    (t : ℝ) (x y : M) : V0 →L[ℝ] V0 :=
  (-laplacian (LeviCivita g) g (fun z =>
    χ z * laplacian (LeviCivita g) g (fun w => heatKernel g t w y) z -
      laplacian (LeviCivita g) g (fun w => χ w * heatKernel g t w y) z) x) •
    ContinuousLinearMap.id ℝ V0

/-- The actual scalar cutoff Laplacian kernel is jointly continuous at positive time. -/
theorem continuousOn_zeroFormHeatCutoffLaplacianKernel (χ : C^∞⟮𝓘(ℝ,E), M; ℝ⟯) :
    ContinuousOn (fun q : ℝ × M × M => zeroFormHeatCutoffLaplacianKernel g W χ q.1 q.2.1 q.2.2)
      (Ioi 0 ×ˢ univ) :=
  (contMDiffOn_scalarHeatKernel_cutoff_hodgeLaplacian g χ).continuousOn.smul continuousOn_const

/-- The actual scalar cutoff residual kernel is jointly continuous at positive time. -/
theorem continuousOn_zeroFormHeatCutoffResidualKernel (χ : C^∞⟮𝓘(ℝ,E), M; ℝ⟯) :
    ContinuousOn (fun q : ℝ × M × M => zeroFormHeatCutoffResidualKernel g W χ q.1 q.2.1 q.2.2)
      (Ioi 0 ×ˢ univ) :=
  (contMDiffOn_scalarHeatKernel_cutoff_residual g χ).continuousOn.smul continuousOn_const

/-- The actual scalar residual Laplacian kernel is jointly continuous at positive time. -/
theorem continuousOn_zeroFormHeatCutoffResidualLaplacianKernel (χ : C^∞⟮𝓘(ℝ,E), M; ℝ⟯) :
    ContinuousOn (fun q : ℝ × M × M => zeroFormHeatCutoffResidualLaplacianKernel g W χ q.1 q.2.1 q.2.2)
      (Ioi 0 ×ˢ univ) :=
  (contMDiffOn_scalarHeatKernel_cutoff_residual_hodgeLaplacian g χ).continuousOn.smul continuousOn_const

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [CompactSpace M] [T2Space M] in
private theorem zeroFormVec_apply (W : Whitney.Data E M) (α : DifferentialForm 𝓘(ℝ,E) M 0)
    (x : M) (v : Fin 0 → EuclideanSpace ℝ (Fin W.n)) :
    W.formVec 0 α x v = DifferentialForm.toFunction α x := by
  change α x (fun i => W.P x (v i)) = α x 0
  exact congrArg (α x) (Subsingleton.elim _ _)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
private theorem zeroLap_ofFunction (o : ManifoldOrientation 𝓘(ℝ,E) M 4)
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f) :
    metricHodgeLaplacianZeroForm g o (DifferentialForm.ofFunction f hf) =
      DifferentialForm.ofFunction (fun x => -laplacian (LeviCivita g) g f x)
        (contMDiff_laplacian_leviCivita g hf).neg := by
  apply (DifferentialForm.zeroFormLinearEquiv (IM := 𝓘(ℝ,E))).injective
  apply ContMDiffMap.ext
  intro x
  exact toFunction_metricHodgeLaplacianZeroForm_ofFunction g o f hf x

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M] in
private theorem cutoff_ofFunction (χ : C^∞⟮𝓘(ℝ,E), M; ℝ⟯)
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f) :
    χ • DifferentialForm.ofFunction f hf =
      DifferentialForm.ofFunction (fun x => χ x * f x) (χ.contMDiff.mul hf) := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M] in
private theorem cutoff_smul (χ : C^∞⟮𝓘(ℝ,E), M; ℝ⟯) (a : ℝ)
    (α : DifferentialForm 𝓘(ℝ,E) M 0) : χ • (a • α) = a • (χ • α) := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousAlternatingMap.ext
  intro v
  change χ x * (a * α x v) = a * (χ x * α x v)
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
private theorem zeroResidual_ofFunction (o : ManifoldOrientation 𝓘(ℝ,E) M 4)
    (χ : C^∞⟮𝓘(ℝ,E), M; ℝ⟯) {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f) :
    metricHodgeLaplacianZeroForm g o (χ • DifferentialForm.ofFunction f hf) -
      χ • metricHodgeLaplacianZeroForm g o (DifferentialForm.ofFunction f hf) =
    DifferentialForm.ofFunction (fun x => χ x * laplacian (LeviCivita g) g f x -
      laplacian (LeviCivita g) g (fun z => χ z * f z) x)
      ((χ.contMDiff.mul (contMDiff_laplacian_leviCivita g hf)).sub
        (contMDiff_laplacian_leviCivita g (χ.contMDiff.mul hf))) := by
  rw [cutoff_ofFunction, zeroLap_ofFunction, zeroLap_ofFunction]
  apply ContMDiffSection.ext
  intro x
  apply ContinuousAlternatingMap.ext
  intro v
  change -laplacian (LeviCivita g) g (fun z => χ z * f z) x +
    (-1 : ℝ) * (χ x * -laplacian (LeviCivita g) g f x) = _
  change _ = χ x * laplacian (LeviCivita g) g f x -
    laplacian (LeviCivita g) g (fun z => χ z * f z) x
  ring

/-- The scalar cutoff Laplacian kernel equals the actual zero-form differential operator. -/
theorem zeroFormHeatCutoffLaplacianKernel_apply
    (o : ManifoldOrientation 𝓘(ℝ,E) M 4) (χ : C^∞⟮𝓘(ℝ,E), M; ℝ⟯)
    {t : ℝ} (ht : 0 < t) (x y : M) (b : V0) :
    zeroFormHeatCutoffLaplacianKernel g W χ t x y b =
      W.formVec 0 (metricHodgeLaplacianZeroForm g o
        (χ • ((b ![]) • DifferentialForm.ofFunction (fun z => heatKernel g t z y)
          (heatKernel_left_contMDiff g ht y)))) x := by
  rw [cutoff_smul χ (b ![]), map_smul (metricHodgeLaplacianZeroForm g o) (b ![]), cutoff_ofFunction, zeroLap_ofFunction]
  apply ContinuousAlternatingMap.ext
  intro v
  rw [zeroFormVec_apply]
  change (-laplacian (LeviCivita g) g (fun z => χ z * heatKernel g t z y) x) * b v =
    b ![] * (-laplacian (LeviCivita g) g (fun z => χ z * heatKernel g t z y) x)
  rw [show v = ![] from Subsingleton.elim _ _, mul_comm]

/-- The scalar residual kernel equals the actual zero-form cutoff commutator. -/
theorem zeroFormHeatCutoffResidualKernel_apply
    (o : ManifoldOrientation 𝓘(ℝ,E) M 4) (χ : C^∞⟮𝓘(ℝ,E), M; ℝ⟯)
    {t : ℝ} (ht : 0 < t) (x y : M) (b : V0) :
    zeroFormHeatCutoffResidualKernel g W χ t x y b =
      let α := (b ![]) • DifferentialForm.ofFunction (fun z => heatKernel g t z y)
        (heatKernel_left_contMDiff g ht y)
      W.formVec 0 (metricHodgeLaplacianZeroForm g o (χ • α) -
        χ • metricHodgeLaplacianZeroForm g o α) x := by
  dsimp only
  rw [cutoff_smul χ (b ![]), map_smul (metricHodgeLaplacianZeroForm g o) (b ![]), map_smul (metricHodgeLaplacianZeroForm g o) (b ![]), cutoff_smul χ (b ![]), ← smul_sub,
    zeroResidual_ofFunction]
  apply ContinuousAlternatingMap.ext
  intro v
  rw [zeroFormVec_apply]
  change (χ x * laplacian (LeviCivita g) g (fun z => heatKernel g t z y) x -
    laplacian (LeviCivita g) g (fun z => χ z * heatKernel g t z y) x) * b v =
    b ![] * (χ x * laplacian (LeviCivita g) g (fun z => heatKernel g t z y) x -
      laplacian (LeviCivita g) g (fun z => χ z * heatKernel g t z y) x)
  rw [show v = ![] from Subsingleton.elim _ _, mul_comm]

/-- The scalar residual Laplacian kernel equals the iterated actual Hodge expression. -/
theorem zeroFormHeatCutoffResidualLaplacianKernel_apply
    (o : ManifoldOrientation 𝓘(ℝ,E) M 4) (χ : C^∞⟮𝓘(ℝ,E), M; ℝ⟯)
    {t : ℝ} (ht : 0 < t) (x y : M) (b : V0) :
    zeroFormHeatCutoffResidualLaplacianKernel g W χ t x y b =
      let α := (b ![]) • DifferentialForm.ofFunction (fun z => heatKernel g t z y)
        (heatKernel_left_contMDiff g ht y)
      W.formVec 0 (metricHodgeLaplacianZeroForm g o
        (metricHodgeLaplacianZeroForm g o (χ • α) -
          χ • metricHodgeLaplacianZeroForm g o α)) x := by
  dsimp only
  rw [cutoff_smul χ (b ![]), map_smul (metricHodgeLaplacianZeroForm g o) (b ![]), map_smul (metricHodgeLaplacianZeroForm g o) (b ![]), cutoff_smul χ (b ![]), ← smul_sub,
    zeroResidual_ofFunction, map_smul (metricHodgeLaplacianZeroForm g o) (b ![]), zeroLap_ofFunction]
  apply ContinuousAlternatingMap.ext
  intro v
  rw [zeroFormVec_apply]
  change (-laplacian (LeviCivita g) g (fun z =>
      χ z * laplacian (LeviCivita g) g (fun w => heatKernel g t w y) z -
        laplacian (LeviCivita g) g (fun w => χ w * heatKernel g t w y) z) x) * b v =
    b ![] * (-laplacian (LeviCivita g) g (fun z =>
      χ z * laplacian (LeviCivita g) g (fun w => heatKernel g t w y) z -
        laplacian (LeviCivita g) g (fun w => χ w * heatKernel g t w y) z) x)
  rw [show v = ![] from Subsingleton.elim _ _, mul_comm]

private local instance zeroCutoffInputFiniteDimensional : FiniteDimensional ℝ V0 :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 0)
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin W.n)))).finiteDimensional_of_finite

/-- The actual scalar cutoff kernel satisfies its strong heat equation in operator norm. -/
theorem hasDerivAt_zeroFormHeatCutoffKernel (χ : C^∞⟮𝓘(ℝ,E), M; ℝ⟯)
    {t : ℝ} (ht : 0 < t) (x y : M) :
    HasDerivAt (fun s => χ x • W.transfer 0
      (fun x y => heatKernel g s x y • ContinuousLinearMap.id ℝ (E [⋀^Fin 0]→L[ℝ] ℝ)) x y)
      (zeroFormHeatCutoffResidualKernel g W χ t x y -
        zeroFormHeatCutoffLaplacianKernel g W χ t x y) t := by
  apply ContinuousLinearMap.hasDerivAt_of_apply
  intro b
  simp only [Whitney.Data.transfer_zero_smul_id, smul_apply,
    ContinuousLinearMap.id_apply, smul_smul]
  have hd := ((heatKernel_hasDerivAt g ht x y).const_mul (χ x)).smul_const b
  apply hd.congr_deriv
  apply ContinuousAlternatingMap.ext
  intro v
  change (χ x * laplacian (LeviCivita g) g (fun z => heatKernel g t z y) x) * b v =
    (χ x * laplacian (LeviCivita g) g (fun z => heatKernel g t z y) x -
      laplacian (LeviCivita g) g (fun z => χ z * heatKernel g t z y) x) * b v -
    (-laplacian (LeviCivita g) g (fun z => χ z * heatKernel g t z y) x) * b v
  ring

end IndexTheory.Analysis
