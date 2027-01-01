import IndexTheory.Analysis.GlobalGaussianParametrixOneZero
import IndexTheory.Analysis.TwoFormJointHeatCoefficients
import IndexTheory.Analysis.GlobalParametrixWeakHeat
import IndexTheory.Analysis.OneFormHeatColumnRemainder
import IndexTheory.Analysis.TwoFormHeatColumnRemainder
import IndexTheory.Connection.HodgeLaplacianOneFormConnectionBridge
import IndexTheory.Connection.HodgeLaplacianConnectionBridge
import IndexTheory.Connection.HodgeLaplacianZeroFormConnectionBridge
import IndexTheory.Geometry.ZeroFormLaplacianBridge
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Identities
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

/-!
# Packaged interior parametrices in degrees 0, 1, 2

For a closed oriented Riemannian four-manifold and any open neighbourhood `O` of the diagonal, the
glued Gaussian parametrix `G` (error `R`) in degree `m ∈ {0, 1, 2}` with: support in `O`, joint
continuity of the Whitney transfers (P1), `L¹` column bounds in both variables (P2), the residual
bound `‖R̃‖ ≤ A s²` (P3), the weak initial condition (P4'), and the weak heat equation
`d/ds ∫ ⟨h, G s · y b⟩ = ∫ ⟨h, R s · y b⟩ − ∫ ⟨Δ_m h, G s · y b⟩` for the Hodge Laplacians
`metricHodgeLaplacianZeroForm/OneForm/TwoForm` (OSO's interior-parametrix interface). Also the
degree-two instance `exists_global_gaussianParametrix_twoForm` and `L²`-symmetry of `Δ₀`.
-/

noncomputable section

namespace IndexTheory


section InteriorParametrixPackage
open Bundle Manifold Set Filter Topology MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Integral.Measure
open Analysis
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]

private local instance ipMeasM : MeasurableSpace M := borel M
private local instance ipBorelM : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle 𝓘(ℝ, E) M)] in
/-- The zero-form Hodge Laplacian is `L²`-symmetric on smooth zero-forms. -/
theorem metricFormL2Inner_hodgeLaplacianZeroForm_symm (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (α β : DifferentialForm 𝓘(ℝ, E) M 0) :
    metricFormL2Inner g (metricHodgeLaplacianZeroForm g o α) β =
      metricFormL2Inner g α (metricHodgeLaplacianZeroForm g o β) := by
  let a := DifferentialForm.toFunction α
  let c := DifferentialForm.toFunction β
  have ha : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ a := DifferentialForm.contMDiff_toFunction α
  have hc : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ c := DifferentialForm.contMDiff_toFunction β
  have hval : ∀ (γ : DifferentialForm 𝓘(ℝ, E) M 0) (x : M),
      γ x ![] = DifferentialForm.toFunction γ x := fun γ x =>
    congrArg _ (Subsingleton.elim _ _)
  have hlapα : ∀ x, metricHodgeLaplacianZeroForm g o α x ![] =
      -DifferentialGeometry.Geometry.Operator.laplacian (LeviCivita g) g a x := by
    intro x
    rw [hval]
    have h := toFunction_metricHodgeLaplacianZeroForm_ofFunction g o a ha x
    rwa [DifferentialForm.ofFunction_toFunction] at h
  have hlapβ : ∀ x, metricHodgeLaplacianZeroForm g o β x ![] =
      -DifferentialGeometry.Geometry.Operator.laplacian (LeviCivita g) g c x := by
    intro x
    rw [hval]
    have h := toFunction_metricHodgeLaplacianZeroForm_ofFunction g o c hc x
    rwa [DifferentialForm.ofFunction_toFunction] at h
  unfold metricFormL2Inner
  simp only [metricExteriorInnerAt_zeroForm g o (by norm_num : 0 < 4), hlapα, hlapβ, hval]
  have hG := DifferentialGeometry.Integral.DivergenceTheorem.green_second_integral_smul_laplacian_sub_eq_zero
    g ha hc
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ, E)) (M := M) g
  have hi1 : Integrable (fun x => a x * DifferentialGeometry.Geometry.Operator.ΔG g ⟨c, hc⟩ x)
      (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) :=
    (ha.continuous.mul (DifferentialGeometry.Geometry.Operator.Δ_g_contMDiff g ⟨c, hc⟩).continuous
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun x => c x * DifferentialGeometry.Geometry.Operator.ΔG g ⟨a, ha⟩ x)
      (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) :=
    (hc.continuous.mul (DifferentialGeometry.Geometry.Operator.Δ_g_contMDiff g ⟨a, ha⟩).continuous
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_sub hi1 hi2, sub_eq_zero] at hG
  simp only [DifferentialGeometry.Geometry.Operator.laplacian_levi_eq g ha,
    DifferentialGeometry.Geometry.Operator.laplacian_levi_eq g hc]
  have e1 : (fun x => -DifferentialGeometry.Geometry.Operator.ΔG g ⟨a, ha⟩ x * c x) =
      fun x => -(c x * DifferentialGeometry.Geometry.Operator.ΔG g ⟨a, ha⟩ x) := by
    funext x; ring
  have e2 : (fun x => a x * -DifferentialGeometry.Geometry.Operator.ΔG g ⟨c, hc⟩ x) =
      fun x => -(a x * DifferentialGeometry.Geometry.Operator.ΔG g ⟨c, hc⟩ x) := by
    funext x; ring
  rw [e1, e2, integral_neg, integral_neg, hG]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]
private abbrev ipTangentContinuity :=
  IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x)
variable [ipTangentContinuity (E := E) (M := M)]
attribute [local instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

/-- **Packaged interior parametrix for `Δ₀`** (closed oriented Riemannian four-manifold, every
open neighbourhood `O` of the diagonal): support in `O`, continuity of the transfers (P1), column
bounds in both variables (P2), residual `‖R̃‖ ≤ A s²` (P3), weak initial condition (P4') and the
weak heat equation for the Hodge Laplacian `Δ₀ = metricHodgeLaplacianZeroForm`. -/
theorem exists_interiorParametrix_zeroForm
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hEnorm : IsMetricNorm g)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (W : Whitney.Data E M)
    (O : Set (M × M)) (hO : IsOpen O) (hOdiag : ∀ c : M, (c, c) ∈ O) :
    ∃ (A : ℝ) (G R : ℝ → M → M → (E [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 0]→L[ℝ] ℝ)),
      0 ≤ A ∧
      (∀ (s : ℝ) (x y : M), (y, x) ∉ O → G s x y = 0 ∧ R s x y = 0) ∧
      ContinuousOn (fun q : ℝ × M × M => W.transfer 0 (G q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ) ∧
      ContinuousOn (fun q : ℝ × M × M => W.transfer 0 (R q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ) ∧
      (∀ s ∈ Ioc (0 : ℝ) 1, ∀ x : M,
        ∫ y, ‖W.transfer 0 (G s) x y‖ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A) ∧
      (∀ s ∈ Ioc (0 : ℝ) 1, ∀ y : M,
        ∫ x, ‖W.transfer 0 (G s) x y‖ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A) ∧
      (∀ s ∈ Ioc (0 : ℝ) 1, ∀ x y : M, ‖W.transfer 0 (R s) x y‖ ≤ A * s ^ 2) ∧
      (∀ (y : M) (b : E [⋀^Fin 0]→L[ℝ] ℝ) (h : DifferentialForm 𝓘(ℝ, E) M 0),
        Tendsto (fun s : ℝ => ∫ x, metricExteriorInnerAt g x (h x) (G s x y b)
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
          (𝓝[>] 0) (𝓝 (metricExteriorInnerAt g y (h y) b))) ∧
      (∀ (y : M) (b : E [⋀^Fin 0]→L[ℝ] ℝ) (h : DifferentialForm 𝓘(ℝ, E) M 0) (s : ℝ), 0 < s →
        HasDerivAt (fun r => ∫ x, metricExteriorInnerAt g x (h x) (G r x y b)
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
          ((∫ x, metricExteriorInnerAt g x (h x) (R s x y b)
              ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) -
            ∫ x, metricExteriorInnerAt g x ((metricHodgeLaplacianZeroForm g o h) x) (G s x y b)
              ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) s) := by
  obtain ⟨G, R, hheat, ⟨A2, hA2, h2⟩, ⟨A3, hA3, h3⟩, h4, h1G, h1R, hS, ⟨A4, hA4, h2x⟩, hJ⟩ :=
    exists_global_gaussianParametrix_zeroForm g hEnorm W O hO hOdiag 6 le_rfl
      (by rw [o.dimension_eq]; norm_num)
  let K0 : ContMDiffSection 𝓘(ℝ, E) ((E [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 0]→L[ℝ] ℝ)) ∞
      (fun x : M => (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ]
        TangentSpace 𝓘(ℝ, E) x [⋀^Fin 0]→L[ℝ] ℝ) := 0
  have hK0 : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 0]→L[ℝ] ℝ), K0 x v = 0 :=
    fun x v => rfl
  refine ⟨max A2 (max A3 A4), G, R, le_max_of_le_left hA2, hS, h1G, h1R,
    fun s hs x => (h2 s hs x).trans (le_max_left _ _),
    fun s hs y => (h2x s hs y).trans (le_max_of_le_right (le_max_right _ _)),
    fun s hs x y => (h3 s hs x y).trans (mul_le_mul_of_nonneg_right
      (le_max_of_le_right (le_max_left _ _)) (sq_nonneg s)), h4, ?_⟩
  intro y b h s hs
  refine hasDerivAt_integral_inner_of_strong_heat g K0 (metricHodgeLaplacianZeroForm g o)
    (fun α x => ?_) (metricFormL2Inner_hodgeLaplacianZeroForm_symm g o) G R
    (fun s hs y b => ⟨(hheat s hs y b).1, fun x => ?_⟩) hJ y b h hs
  · rw [metricHodgeLaplacianZeroForm_apply_eq_neg_rawBundleConnLap]
    exact congrArg (fun v => -v) (sub_eq_self.mpr rfl).symm
  · convert (hheat s hs y b).2 x using 3
    exact sub_eq_self.mpr rfl

/-- **Packaged interior parametrix for `Δ₁`**: as `exists_interiorParametrix_zeroForm`, for
one-forms and `Δ₁ = metricHodgeLaplacianOneForm`. -/
theorem exists_interiorParametrix_oneForm
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hEnorm : IsMetricNorm g)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (W : Whitney.Data E M)
    (O : Set (M × M)) (hO : IsOpen O) (hOdiag : ∀ c : M, (c, c) ∈ O) :
    ∃ (A : ℝ) (G R : ℝ → M → M → (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ)),
      0 ≤ A ∧
      (∀ (s : ℝ) (x y : M), (y, x) ∉ O → G s x y = 0 ∧ R s x y = 0) ∧
      ContinuousOn (fun q : ℝ × M × M => W.transfer 1 (G q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ) ∧
      ContinuousOn (fun q : ℝ × M × M => W.transfer 1 (R q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ) ∧
      (∀ s ∈ Ioc (0 : ℝ) 1, ∀ x : M,
        ∫ y, ‖W.transfer 1 (G s) x y‖ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A) ∧
      (∀ s ∈ Ioc (0 : ℝ) 1, ∀ y : M,
        ∫ x, ‖W.transfer 1 (G s) x y‖ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A) ∧
      (∀ s ∈ Ioc (0 : ℝ) 1, ∀ x y : M, ‖W.transfer 1 (R s) x y‖ ≤ A * s ^ 2) ∧
      (∀ (y : M) (b : E [⋀^Fin 1]→L[ℝ] ℝ) (h : DifferentialForm 𝓘(ℝ, E) M 1),
        Tendsto (fun s : ℝ => ∫ x, metricExteriorInnerAt g x (h x) (G s x y b)
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
          (𝓝[>] 0) (𝓝 (metricExteriorInnerAt g y (h y) b))) ∧
      (∀ (y : M) (b : E [⋀^Fin 1]→L[ℝ] ℝ) (h : DifferentialForm 𝓘(ℝ, E) M 1) (s : ℝ), 0 < s →
        HasDerivAt (fun r => ∫ x, metricExteriorInnerAt g x (h x) (G r x y b)
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
          ((∫ x, metricExteriorInnerAt g x (h x) (R s x y b)
              ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) -
            ∫ x, metricExteriorInnerAt g x ((metricHodgeLaplacianOneForm g o h) x) (G s x y b)
              ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) s) := by
  obtain ⟨G, R, hheat, ⟨A2, hA2, h2⟩, ⟨A3, hA3, h3⟩, h4, h1G, h1R, hS, ⟨A4, hA4, h2x⟩, hJ, -⟩ :=
    exists_global_gaussianParametrix_oneForm g hEnorm W O hO hOdiag 6 le_rfl
      (by rw [o.dimension_eq]; norm_num)
  refine ⟨max A2 (max A3 A4), G, R, le_max_of_le_left hA2, hS, h1G, h1R,
    fun s hs x => (h2 s hs x).trans (le_max_left _ _),
    fun s hs y => (h2x s hs y).trans (le_max_of_le_right (le_max_right _ _)),
    fun s hs x y => (h3 s hs x y).trans (mul_le_mul_of_nonneg_right
      (le_max_of_le_right (le_max_left _ _)) (sq_nonneg s)), h4, ?_⟩
  intro y b h s hs
  have hadj : ∀ α β : DifferentialForm 𝓘(ℝ, E) M 1,
      metricFormL2Inner g (metricHodgeLaplacianOneForm g o α) β =
        metricFormL2Inner g α (metricHodgeLaplacianOneForm g o β) := by
    intro α β
    have h := hodgeLaplacianOneFormL2_isFormalAdjoint g
      ⟨smoothFormToAlternatingL2 g 1 α, smoothFormToAlternatingL2_mem_hodgeLaplacianOneFormL2_domain g o α⟩
      ⟨smoothFormToAlternatingL2 g 1 β, smoothFormToAlternatingL2_mem_hodgeLaplacianOneFormL2_domain g o β⟩
    rw [hodgeLaplacianOneFormL2_smoothFormToAlternatingL2,
      hodgeLaplacianOneFormL2_smoothFormToAlternatingL2] at h
    change inner ℝ (smoothFormToAlternatingL2 g 1 (metricHodgeLaplacianOneForm g o α))
      (smoothFormToAlternatingL2 g 1 β) = inner ℝ (smoothFormToAlternatingL2 g 1 α)
      (smoothFormToAlternatingL2 g 1 (metricHodgeLaplacianOneForm g o β)) at h
    rw [smoothFormToAlternatingL2_inner, smoothFormToAlternatingL2_inner] at h
    have hf : ((1 : ℕ).factorial : ℝ) ≠ 0 := by norm_num
    exact mul_left_cancel₀ hf h
  exact hasDerivAt_integral_inner_of_strong_heat g (oneFormRicciPotential g)
    (metricHodgeLaplacianOneForm g o)
    (fun α x => metricHodgeLaplacianOneForm_apply_eq_neg_rawBundleConnLap_sub g o α x)
    hadj G R hheat hJ y b h hs

/-- **The global Gaussian parametrix for `Δ₂`** (degree-two instance of
`exists_global_gaussianParametrixDeg` with the tracked two-form coefficients). -/
theorem exists_global_gaussianParametrix_twoForm_rate
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hEnorm : IsMetricNorm g) (W : Whitney.Data E M)
    (O : Set (M × M)) (hO : IsOpen O) (hOdiag : ∀ c : M, (c, c) ∈ O)
    (N rate : ℕ) (hN : rate + 6 ≤ N) (hd : (Module.finrank ℝ E : ℝ) ≤ 4) :
    ∃ G R : ℝ → M → M → (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ),
      (∀ s : ℝ, 0 < s → ∀ (y : M) (b : E [⋀^Fin 2]→L[ℝ] ℝ),
        ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
          (fun x => (⟨x, G s x y b⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
            (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin 2]→L[ℝ] ℝ))) ∧
        ∀ x : M, HasDerivAt (F := TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) (fun s' => G s' x y b)
          (@HAdd.hAdd (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ)
            (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) _
            (R s x y b)
            (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (fun x' => G s x' y b) x - metricTwoFormCurvaturePotential g x (G s x y b))) s) ∧
      (∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x : M,
        ∫ y, ‖W.transfer 2 (G s) x y‖ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A) ∧
      (∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x y : M,
        ‖W.transfer 2 (R s) x y‖ ≤ A * s ^ (rate + 2)) ∧
      (∀ (y : M) (b : E [⋀^Fin 2]→L[ℝ] ℝ) (h : DifferentialForm 𝓘(ℝ, E) M 2),
        Tendsto (fun s : ℝ => ∫ x, metricExteriorInnerAt g x (h x) (G s x y b)
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
          (𝓝[>] 0) (𝓝 (metricExteriorInnerAt g y (h y) b))) ∧
      ContinuousOn (fun q : ℝ × M × M => W.transfer 2 (G q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ) ∧
      ContinuousOn (fun q : ℝ × M × M => W.transfer 2 (R q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ) ∧
      (∀ (s : ℝ) (x y : M), (y, x) ∉ O → G s x y = 0 ∧ R s x y = 0) ∧
      (∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ y : M,
        ∫ x, ‖W.transfer 2 (G s) x y‖ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A) ∧
      (∀ (y : M) (b : E [⋀^Fin 2]→L[ℝ] ℝ),
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
          (fun z : ℝ × M => (⟨z.2, G z.1 z.2 y b⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
            (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin 2]→L[ℝ] ℝ))) (Ioi 0 ×ˢ univ) ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
          (fun z : ℝ × M => (⟨z.2, R z.1 z.2 y b⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
            (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin 2]→L[ℝ] ℝ))) (Ioi 0 ×ˢ univ)) ∧
      (∀ c₁ : ℝ, ∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (y x : M)
        (β : EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ),
        let Λ₀ := fun (σ : ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) =>
          c₁ • σ x - (rawBundleConnLap g ((LeviCivita g).alternating 2) σ x - metricTwoFormCurvaturePotential g x (σ x))
        Real.sqrt (metricExteriorInnerAt g x ((Λ₀^[2]) (fun x' => R s x' y (W.ρ 2 y β)) x)
          ((Λ₀^[2]) (fun x' => R s x' y (W.ρ 2 y β)) x)) ≤ A * s ^ rate * ‖β‖) :=
  exists_global_gaussianParametrixDeg_rate g hEnorm W (metricTwoFormCurvaturePotential g)
    (fun c => exists_twoForm_joint_heat_coefficients g hEnorm c) O hO hOdiag N rate hN hd


/-- The order-zero specialization. -/
theorem exists_global_gaussianParametrix_twoForm
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hEnorm : IsMetricNorm g) (W : Whitney.Data E M)
    (O : Set (M × M)) (hO : IsOpen O) (hOdiag : ∀ c : M, (c, c) ∈ O)
    (N : ℕ) (hN : 6 ≤ N) (hd : (Module.finrank ℝ E : ℝ) ≤ 4) :
    ∃ G R : ℝ → M → M → (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ),
      (∀ s : ℝ, 0 < s → ∀ (y : M) (b : E [⋀^Fin 2]→L[ℝ] ℝ),
        ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
          (fun x => (⟨x, G s x y b⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
            (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin 2]→L[ℝ] ℝ))) ∧
        ∀ x : M, HasDerivAt (F := TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) (fun s' => G s' x y b)
          (@HAdd.hAdd (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ)
            (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) _
            (R s x y b)
            (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (fun x' => G s x' y b) x - metricTwoFormCurvaturePotential g x (G s x y b))) s) ∧
      (∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x : M,
        ∫ y, ‖W.transfer 2 (G s) x y‖ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A) ∧
      (∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x y : M,
        ‖W.transfer 2 (R s) x y‖ ≤ A * s ^ 2) ∧
      (∀ (y : M) (b : E [⋀^Fin 2]→L[ℝ] ℝ) (h : DifferentialForm 𝓘(ℝ, E) M 2),
        Tendsto (fun s : ℝ => ∫ x, metricExteriorInnerAt g x (h x) (G s x y b)
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
          (𝓝[>] 0) (𝓝 (metricExteriorInnerAt g y (h y) b))) ∧
      ContinuousOn (fun q : ℝ × M × M => W.transfer 2 (G q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ) ∧
      ContinuousOn (fun q : ℝ × M × M => W.transfer 2 (R q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ) ∧
      (∀ (s : ℝ) (x y : M), (y, x) ∉ O → G s x y = 0 ∧ R s x y = 0) ∧
      (∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ y : M,
        ∫ x, ‖W.transfer 2 (G s) x y‖ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A) ∧
      (∀ (y : M) (b : E [⋀^Fin 2]→L[ℝ] ℝ),
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
          (fun z : ℝ × M => (⟨z.2, G z.1 z.2 y b⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
            (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin 2]→L[ℝ] ℝ))) (Ioi 0 ×ˢ univ) ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
          (fun z : ℝ × M => (⟨z.2, R z.1 z.2 y b⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
            (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin 2]→L[ℝ] ℝ))) (Ioi 0 ×ˢ univ)) ∧
      (∀ c₁ : ℝ, ∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (y x : M)
        (β : EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ),
        let Λ₀ := fun (σ : ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) =>
          c₁ • σ x - (rawBundleConnLap g ((LeviCivita g).alternating 2) σ x - metricTwoFormCurvaturePotential g x (σ x))
        Real.sqrt (metricExteriorInnerAt g x ((Λ₀^[2]) (fun x' => R s x' y (W.ρ 2 y β)) x)
          ((Λ₀^[2]) (fun x' => R s x' y (W.ρ 2 y β)) x)) ≤ A * ‖β‖) := by
  simpa only [Nat.zero_add, pow_zero, mul_one] using
    exists_global_gaussianParametrix_twoForm_rate g hEnorm W O hO hOdiag N 0 hN hd

/-- **Packaged interior parametrix for `Δ₂`**: as `exists_interiorParametrix_zeroForm`, for
two-forms and `Δ₂ = metricHodgeLaplacianTwoForm`. -/
theorem exists_interiorParametrix_twoForm
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hEnorm : IsMetricNorm g)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (W : Whitney.Data E M)
    (O : Set (M × M)) (hO : IsOpen O) (hOdiag : ∀ c : M, (c, c) ∈ O) :
    ∃ (A : ℝ) (G R : ℝ → M → M → (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ)),
      0 ≤ A ∧
      (∀ (s : ℝ) (x y : M), (y, x) ∉ O → G s x y = 0 ∧ R s x y = 0) ∧
      ContinuousOn (fun q : ℝ × M × M => W.transfer 2 (G q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ) ∧
      ContinuousOn (fun q : ℝ × M × M => W.transfer 2 (R q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ) ∧
      (∀ s ∈ Ioc (0 : ℝ) 1, ∀ x : M,
        ∫ y, ‖W.transfer 2 (G s) x y‖ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A) ∧
      (∀ s ∈ Ioc (0 : ℝ) 1, ∀ y : M,
        ∫ x, ‖W.transfer 2 (G s) x y‖ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A) ∧
      (∀ s ∈ Ioc (0 : ℝ) 1, ∀ x y : M, ‖W.transfer 2 (R s) x y‖ ≤ A * s ^ 2) ∧
      (∀ (y : M) (b : E [⋀^Fin 2]→L[ℝ] ℝ) (h : DifferentialForm 𝓘(ℝ, E) M 2),
        Tendsto (fun s : ℝ => ∫ x, metricExteriorInnerAt g x (h x) (G s x y b)
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
          (𝓝[>] 0) (𝓝 (metricExteriorInnerAt g y (h y) b))) ∧
      (∀ (y : M) (b : E [⋀^Fin 2]→L[ℝ] ℝ) (h : DifferentialForm 𝓘(ℝ, E) M 2) (s : ℝ), 0 < s →
        HasDerivAt (fun r => ∫ x, metricExteriorInnerAt g x (h x) (G r x y b)
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
          ((∫ x, metricExteriorInnerAt g x (h x) (R s x y b)
              ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) -
            ∫ x, metricExteriorInnerAt g x ((metricHodgeLaplacianTwoForm g o h) x) (G s x y b)
              ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) s) := by
  obtain ⟨G, R, hheat, ⟨A2, hA2, h2⟩, ⟨A3, hA3, h3⟩, h4, h1G, h1R, hS, ⟨A4, hA4, h2x⟩, hJ, -⟩ :=
    exists_global_gaussianParametrix_twoForm g hEnorm W O hO hOdiag 6 le_rfl
      (by rw [o.dimension_eq]; norm_num)
  refine ⟨max A2 (max A3 A4), G, R, le_max_of_le_left hA2, hS, h1G, h1R,
    fun s hs x => (h2 s hs x).trans (le_max_left _ _),
    fun s hs y => (h2x s hs y).trans (le_max_of_le_right (le_max_right _ _)),
    fun s hs x y => (h3 s hs x y).trans (mul_le_mul_of_nonneg_right
      (le_max_of_le_right (le_max_left _ _)) (sq_nonneg s)), h4, ?_⟩
  intro y b h s hs
  have hadj : ∀ α β : DifferentialForm 𝓘(ℝ, E) M 2,
      metricFormL2Inner g (metricHodgeLaplacianTwoForm g o α) β =
        metricFormL2Inner g α (metricHodgeLaplacianTwoForm g o β) := by
    intro α β
    have h := hodgeLaplacianTwoFormL2_isFormalAdjoint g
      ⟨smoothFormToAlternatingL2 g 2 α, smoothFormToAlternatingL2_mem_hodgeLaplacianTwoFormL2_domain g o α⟩
      ⟨smoothFormToAlternatingL2 g 2 β, smoothFormToAlternatingL2_mem_hodgeLaplacianTwoFormL2_domain g o β⟩
    rw [hodgeLaplacianTwoFormL2_smoothFormToAlternatingL2,
      hodgeLaplacianTwoFormL2_smoothFormToAlternatingL2] at h
    change inner ℝ (smoothFormToAlternatingL2 g 2 (metricHodgeLaplacianTwoForm g o α))
      (smoothFormToAlternatingL2 g 2 β) = inner ℝ (smoothFormToAlternatingL2 g 2 α)
      (smoothFormToAlternatingL2 g 2 (metricHodgeLaplacianTwoForm g o β)) at h
    rw [smoothFormToAlternatingL2_inner, smoothFormToAlternatingL2_inner] at h
    have hf : ((2 : ℕ).factorial : ℝ) ≠ 0 := by norm_num
    exact mul_left_cancel₀ hf h
  exact hasDerivAt_integral_inner_of_strong_heat g (metricTwoFormCurvaturePotential g)
    (metricHodgeLaplacianTwoForm g o)
    (fun α x => metricHodgeLaplacianTwoForm_apply_eq_neg_rawBundleConnLap_sub g o α x)
    hadj G R hheat hJ y b h hs

end InteriorParametrixPackage

end IndexTheory
