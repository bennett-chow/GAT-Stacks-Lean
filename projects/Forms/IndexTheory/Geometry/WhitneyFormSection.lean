import IndexTheory.Geometry.WhitneyFormMetricBound
import IndexTheory.Geometry.MetricFormCauchySchwarz
import IndexTheory.Tensor.ModelForms
import DifferentialGeometry.Tensor.Exterior.Pullback
import DifferentialGeometry.Tensor.Alternating.Coordinates.Basis

/-!
# Forms as sections in Whitney coordinates

A smooth form `φ` on a compact manifold gives a continuous vector `y ↦ ι_y φ(y)` and a
continuous covector `y ↦ ⟨φ(y), ρ_y ·⟩_g` in the fixed exterior algebra of the Whitney
embedding. Rank-one kernels built from them, the even fibre `Λ⁰ × Λ²`, and mode series
`Σ k_i(u,v) · kernel_i` with M-test bounds, continuity and termwise `u`-derivatives.
-/
noncomputable section
open Set Filter Function Manifold Bundle
open DifferentialGeometry
open scoped Topology ContDiff Manifold

namespace IndexTheory

/-! ### Smooth forms in Whitney coordinates (APS step A2.4)

For a Whitney embedding `e : M → V` with retraction `r` and a smooth `k`-form `φ`:
* `formVec φ y = ι_y φ(y) = φ(y) ∘ P_y ∈ Λᵏ V*` is continuous in `y`;
* `formCovec φ y' = (β ↦ ⟨φ(y'), ρ_{y'} β⟩_g) ∈ (Λᵏ V*)*` is continuous in `y'` (for fixed `β`,
  `ρ_{y'} β` is the pullback of the constant form `β` by `e`);
* the rank-one kernel `formKernel φ y y' = formVec φ y ⊗ formCovec φ y'` is jointly continuous and
  `‖formKernel φ y y'‖ ≤ C |φ(y)|_g |φ(y')|_g` with `C` independent of `φ, y, y'`.
These are the mode terms of the APS cylinder kernels written as matrix kernels. -/

namespace Whitney
namespace Data

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (W : Data E M)

private local instance c11FinDim (k : ℕ) :
    FiniteDimensional ℝ (EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin W.n)))).finiteDimensional_of_finite

/-- A `k`-form in Whitney coordinates: `y ↦ ι_y φ(y) = φ(y) ∘ P_y`. -/
def formVec (k : ℕ) (φ : DifferentialForm 𝓘(ℝ, E) M k) (y : M) :
    EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ :=
  W.ι k y (φ y)

omit [FiniteDimensional ℝ E] in
private theorem c11_localRep_continuousAt {k : ℕ} (φ : DifferentialForm 𝓘(ℝ, E) M k) (x₁ y₀ : M)
    (hy : y₀ ∈ (chartAt E x₁).source) :
    ContinuousAt (fun y => (trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace 𝓘(ℝ, E)) ℝ
        (Bundle.Trivial M ℝ)) x₁ ⟨y, φ y⟩).2) y₀ :=
  ((Bundle.Trivialization.contMDiffAt_section_iff (trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace 𝓘(ℝ, E)) ℝ
        (Bundle.Trivial M ℝ)) x₁) ⟨hy, Set.mem_univ y₀⟩).mp
    (φ.contMDiff_toFun y₀)).continuousAt

omit [FiniteDimensional ℝ E] in
private theorem c11_formVec_eq {k : ℕ} (φ : DifferentialForm 𝓘(ℝ, E) M k) {y₀ y : M}
    (hy : y ∈ (chartAt E (W.r (W.e y₀))).source) :
    W.formVec k φ y = ContinuousAlternatingMap.compContinuousLinearMapCLM (W.Pc y₀ y)
      ((trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace 𝓘(ℝ, E)) ℝ
          (Bundle.Trivial M ℝ)) (W.r (W.e y₀)) ⟨y, φ y⟩).2) := by
  have hbx : y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (W.r (W.e y₀))).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  have hP : ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) (W.r (W.e y₀))).symmL ℝ y).comp
      (W.Pc y₀ y) = W.P y := by
    ext1 v
    rw [ContinuousLinearMap.comp_apply, Pc_apply, W.r_e y]
    exact Trivialization.symmL_continuousLinearMapAt _ hbx _
  rw [DifferentialGeometry.continuousAlternatingMap_trivializationAt_apply]
  simp only [formVec, ι, ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]
  rw [← hP]
  rfl

omit [FiniteDimensional ℝ E] in
theorem continuous_formVec (k : ℕ) (φ : DifferentialForm 𝓘(ℝ, E) M k) :
    Continuous (W.formVec k φ) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  have hb : W.r (W.e y₀) = y₀ := W.r_e y₀
  have hy₀ : y₀ ∈ (chartAt E (W.r (W.e y₀))).source := by rw [hb]; exact mem_chart_source E y₀
  have hP := (ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin W.n)) (F := E) (G := ℝ) (ι := Fin k)).continuousAt.comp
      (W.continuousAt_Pc y₀)
  exact (hP.clm_apply (c11_localRep_continuousAt φ _ y₀ hy₀)).congr
    (Filter.eventuallyEq_of_mem ((chartAt E (W.r (W.e y₀))).open_source.mem_nhds hy₀)
      fun y hy => (W.c11_formVec_eq φ hy).symm)

/-- A `k`-form as a covector on `Λᵏ V*` through the metric: `β ↦ ⟨φ(y), ρ_y β⟩_g`. -/
def formCovec (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (k : ℕ)
    (φ : DifferentialForm 𝓘(ℝ, E) M k) (y : M) :
    (EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun β => metricExteriorInnerAt g y (φ y) (W.ρ k y β)
      map_add' := fun β γ => by
        have h := metricExteriorInnerAt_add_left g y (W.ρ k y β) (W.ρ k y γ) (φ y)
        have hs := metricExteriorInnerAt_symm g y (φ y) (W.ρ k y β + W.ρ k y γ)
        rw [metricExteriorInnerAt_symm g y (W.ρ k y β),
          metricExteriorInnerAt_symm g y (W.ρ k y γ)] at h
        simp only [map_add]
        exact hs.trans h
      map_smul' := fun c β => by
        have h := metricExteriorInnerAt_smul_left g y c (W.ρ k y β) (φ y)
        have hs := metricExteriorInnerAt_symm g y (φ y) (c • W.ρ k y β)
        rw [metricExteriorInnerAt_symm g y (W.ρ k y β)] at h
        simp only [map_smul, RingHom.id_apply, smul_eq_mul]
        exact hs.trans h }

theorem formCovec_apply (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (k : ℕ)
    (φ : DifferentialForm 𝓘(ℝ, E) M k) (y : M)
    (β : EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ) :
    W.formCovec g k φ y β = metricExteriorInnerAt g y (φ y) (W.ρ k y β) := rfl

theorem continuous_formCovec (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (k : ℕ)
    (φ : DifferentialForm 𝓘(ℝ, E) M k) : Continuous (W.formCovec g k φ) := by
  rw [continuous_clm_apply]
  intro β
  exact (contMDiff_metricExteriorInnerAt g φ (DifferentialForm.pullback W.e W.smooth_e
    (DifferentialForm.constant β))).continuous.congr fun y => rfl

/-- The rank-one matrix kernel of a form: `formKernel φ y y' β = ⟨φ(y'), ρ_{y'} β⟩_g · ι_y φ(y)`. -/
def formKernel (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (k : ℕ)
    (φ : DifferentialForm 𝓘(ℝ, E) M k) (y y' : M) :
    (EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ) :=
  (W.formCovec g k φ y').smulRight (W.formVec k φ y)

theorem continuous_formKernel (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (k : ℕ)
    (φ : DifferentialForm 𝓘(ℝ, E) M k) :
    Continuous fun p : M × M => W.formKernel g k φ p.1 p.2 :=
  (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ)
    (EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ)).continuous₂.comp
      (((W.continuous_formCovec g k φ).comp continuous_snd).prodMk
        ((W.continuous_formVec k φ).comp continuous_fst))

theorem exists_norm_formVec_le [CompactSpace M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : DifferentialForm 𝓘(ℝ, E) M k) (y : M),
      ‖W.formVec k φ y‖ ≤ C * √(metricExteriorInnerAt g y (φ y) (φ y)) := by
  obtain ⟨C, hC, hι⟩ := W.exists_norm_ι_le g k
  exact ⟨C, hC, fun φ y => hι y (φ y)⟩

theorem exists_norm_formCovec_le [CompactSpace M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : DifferentialForm 𝓘(ℝ, E) M k) (y : M),
      ‖W.formCovec g k φ y‖ ≤ C * √(metricExteriorInnerAt g y (φ y) (φ y)) := by
  obtain ⟨Cρ, hCρ, hρ⟩ := W.exists_sqrt_metricExteriorInnerAt_ρ_le g k
  refine ⟨Cρ, hCρ, fun φ y => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun β => ?_
  rw [formCovec_apply, Real.norm_eq_abs]
  have h0 := metricExteriorInnerAt_self_nonneg g y (φ y)
  calc |metricExteriorInnerAt g y (φ y) (W.ρ k y β)|
      ≤ √(metricExteriorInnerAt g y (φ y) (φ y)) *
          √(metricExteriorInnerAt g y (W.ρ k y β) (W.ρ k y β)) := by
        rw [← Real.sqrt_mul h0]
        exact Real.abs_le_sqrt (metricExteriorInnerAt_sq_le g y _ _)
    _ ≤ √(metricExteriorInnerAt g y (φ y) (φ y)) * (Cρ * ‖β‖) :=
        mul_le_mul_of_nonneg_left (hρ y β) (Real.sqrt_nonneg _)
    _ = Cρ * √(metricExteriorInnerAt g y (φ y) (φ y)) * ‖β‖ := by ring

/-- **Uniform bound for form kernels**: `‖formKernel φ y y'‖ ≤ C |φ(y)|_g |φ(y')|_g`. -/
theorem exists_norm_formKernel_le [CompactSpace M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : DifferentialForm 𝓘(ℝ, E) M k) (y y' : M),
      ‖W.formKernel g k φ y y'‖ ≤
        C * (√(metricExteriorInnerAt g y (φ y) (φ y)) *
          √(metricExteriorInnerAt g y' (φ y') (φ y'))) := by
  obtain ⟨Cι, hCι, hvec⟩ := W.exists_norm_formVec_le g k
  obtain ⟨Cρ, hCρ, hcov⟩ := W.exists_norm_formCovec_le g k
  refine ⟨Cρ * Cι, by positivity, fun φ y y' => ?_⟩
  rw [formKernel, ContinuousLinearMap.norm_smulRight_apply]
  calc ‖W.formCovec g k φ y'‖ * ‖W.formVec k φ y‖
      ≤ (Cρ * √(metricExteriorInnerAt g y' (φ y') (φ y'))) *
          (Cι * √(metricExteriorInnerAt g y (φ y) (φ y))) :=
        mul_le_mul (hcov φ y') (hvec φ y) (norm_nonneg _) (by positivity)
    _ = Cρ * Cι * (√(metricExteriorInnerAt g y (φ y) (φ y)) *
          √(metricExteriorInnerAt g y' (φ y') (φ y'))) := by ring

/-! #### Pairs of a function and a two-form (the even forms `Ω⁰ ⊕ Ω²` of a three-manifold) -/

/-- The Whitney model fibre of even forms on a three-manifold: `Λ⁰ V* × Λ² V*`. -/
def EvenFibre (n : ℕ) : Type :=
  (EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ)

instance (n : ℕ) : NormedAddCommGroup (EvenFibre n) :=
  inferInstanceAs (NormedAddCommGroup
    ((EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ)))

instance (n : ℕ) : NormedSpace ℝ (EvenFibre n) :=
  inferInstanceAs (NormedSpace ℝ
    ((EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ)))

instance (n : ℕ) : CompleteSpace (EvenFibre n) :=
  inferInstanceAs (CompleteSpace
    ((EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ)))

/-- First projection `EvenFibre n → Λ⁰ V*`. -/
def EvenFibre.fst (n : ℕ) : EvenFibre n →L[ℝ] (EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) :=
  ContinuousLinearMap.fst ℝ _ _

/-- Second projection `EvenFibre n → Λ² V*`. -/
def EvenFibre.snd (n : ℕ) : EvenFibre n →L[ℝ] (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ) :=
  ContinuousLinearMap.snd ℝ _ _

theorem EvenFibre.norm_fst_le (n : ℕ) : ‖EvenFibre.fst n‖ ≤ 1 :=
  ContinuousLinearMap.norm_fst_le _ _ _

theorem EvenFibre.norm_snd_le (n : ℕ) : ‖EvenFibre.snd n‖ ≤ 1 :=
  ContinuousLinearMap.norm_snd_le _ _ _

/-- Building an element of `EvenFibre n`. -/
def EvenFibre.mk {n : ℕ} (a : EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ)
    (b : EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ) : EvenFibre n := (a, b)

theorem EvenFibre.norm_mk_le {n : ℕ} {a : EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ}
    {b : EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ‖EvenFibre.mk a b‖ ≤ r :=
  norm_prod_le_iff.mpr ⟨ha, hb⟩

theorem EvenFibre.continuous_mk {n : ℕ} {X : Type*} [TopologicalSpace X]
    {a : X → EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ}
    {b : X → EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x => EvenFibre.mk (a x) (b x) :=
  ha.prodMk hb

/-- Whitney coordinates of a pair `(f, ω) ∈ Ω⁰ × Ω²`. -/
def pairVec (φ : DifferentialForm 𝓘(ℝ, E) M 0 × DifferentialForm 𝓘(ℝ, E) M 2) (y : M) :
    EvenFibre W.n :=
  EvenFibre.mk (W.formVec 0 φ.1 y) (W.formVec 2 φ.2 y)

/-- The metric covector of a pair `(f, ω)`. -/
def pairCovec (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (φ : DifferentialForm 𝓘(ℝ, E) M 0 × DifferentialForm 𝓘(ℝ, E) M 2) (y : M) :
    EvenFibre W.n →L[ℝ] ℝ :=
  (W.formCovec g 0 φ.1 y).comp (EvenFibre.fst W.n) + (W.formCovec g 2 φ.2 y).comp (EvenFibre.snd W.n)

/-- The rank-one matrix kernel of a pair: `β ↦ ⟨φ(y'), ρ_{y'} β⟩_g · ι_y φ(y)`. -/
def pairKernel (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (φ : DifferentialForm 𝓘(ℝ, E) M 0 × DifferentialForm 𝓘(ℝ, E) M 2) (y y' : M) :
    EvenFibre W.n →L[ℝ] EvenFibre W.n :=
  (W.pairCovec g φ y').smulRight (W.pairVec φ y)

omit [FiniteDimensional ℝ E] in
theorem continuous_pairVec (φ : DifferentialForm 𝓘(ℝ, E) M 0 × DifferentialForm 𝓘(ℝ, E) M 2) :
    Continuous (W.pairVec φ) :=
  EvenFibre.continuous_mk (W.continuous_formVec 0 φ.1) (W.continuous_formVec 2 φ.2)

theorem continuous_pairCovec (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (φ : DifferentialForm 𝓘(ℝ, E) M 0 × DifferentialForm 𝓘(ℝ, E) M 2) :
    Continuous (W.pairCovec g φ) :=
  ((W.continuous_formCovec g 0 φ.1).clm_comp continuous_const).add
    ((W.continuous_formCovec g 2 φ.2).clm_comp continuous_const)

theorem continuous_pairKernel (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (φ : DifferentialForm 𝓘(ℝ, E) M 0 × DifferentialForm 𝓘(ℝ, E) M 2) :
    Continuous fun p : M × M => W.pairKernel g φ p.1 p.2 :=
  (ContinuousLinearMap.smulRightL ℝ (EvenFibre W.n) (EvenFibre W.n)).continuous₂.comp
    (((W.continuous_pairCovec g φ).comp continuous_snd).prodMk
      ((W.continuous_pairVec φ).comp continuous_fst))

theorem norm_pairKernel (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (φ : DifferentialForm 𝓘(ℝ, E) M 0 × DifferentialForm 𝓘(ℝ, E) M 2) (y y' : M) :
    ‖W.pairKernel g φ y y'‖ = ‖W.pairCovec g φ y'‖ * ‖W.pairVec φ y‖ :=
  ContinuousLinearMap.norm_smulRight_apply _ _

private theorem c11_sqrt_le_left {a b : ℝ} (hb : 0 ≤ b) : √a ≤ √(a + b) :=
  Real.sqrt_le_sqrt (by linarith)

private theorem c11_sqrt_le_right {a b : ℝ} (ha : 0 ≤ a) : √b ≤ √(a + b) :=
  Real.sqrt_le_sqrt (by linarith)

theorem exists_norm_pairVec_le [CompactSpace M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : DifferentialForm 𝓘(ℝ, E) M 0 × DifferentialForm 𝓘(ℝ, E) M 2)
      (y : M), ‖W.pairVec φ y‖ ≤ C * √(metricExteriorInnerAt g y (φ.1 y) (φ.1 y) +
        metricExteriorInnerAt g y (φ.2 y) (φ.2 y)) := by
  obtain ⟨A₀, hA₀, hv₀⟩ := W.exists_norm_formVec_le g 0
  obtain ⟨A₂, hA₂, hv₂⟩ := W.exists_norm_formVec_le g 2
  refine ⟨A₀ + A₂, by positivity, fun φ y => EvenFibre.norm_mk_le ?_ ?_⟩
  · refine (hv₀ φ.1 y).trans ?_
    have h := c11_sqrt_le_left (a := metricExteriorInnerAt g y (φ.1 y) (φ.1 y))
      (metricExteriorInnerAt_self_nonneg g y (φ.2 y))
    have h0 := Real.sqrt_nonneg (metricExteriorInnerAt g y (φ.1 y) (φ.1 y))
    nlinarith
  · refine (hv₂ φ.2 y).trans ?_
    have h := c11_sqrt_le_right (b := metricExteriorInnerAt g y (φ.2 y) (φ.2 y))
      (metricExteriorInnerAt_self_nonneg g y (φ.1 y))
    have h0 := Real.sqrt_nonneg (metricExteriorInnerAt g y (φ.2 y) (φ.2 y))
    nlinarith

theorem exists_norm_pairCovec_le [CompactSpace M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : DifferentialForm 𝓘(ℝ, E) M 0 × DifferentialForm 𝓘(ℝ, E) M 2)
      (y : M), ‖W.pairCovec g φ y‖ ≤ C * √(metricExteriorInnerAt g y (φ.1 y) (φ.1 y) +
        metricExteriorInnerAt g y (φ.2 y) (φ.2 y)) := by
  obtain ⟨B₀, hB₀, hc₀⟩ := W.exists_norm_formCovec_le g 0
  obtain ⟨B₂, hB₂, hc₂⟩ := W.exists_norm_formCovec_le g 2
  refine ⟨B₀ + B₂, by positivity, fun φ y => (norm_add_le _ _).trans ?_⟩
  have h1 : ‖(W.formCovec g 0 φ.1 y).comp (EvenFibre.fst W.n)‖ ≤
      B₀ * √(metricExteriorInnerAt g y (φ.1 y) (φ.1 y) +
        metricExteriorInnerAt g y (φ.2 y) (φ.2 y)) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (EvenFibre.norm_fst_le W.n)).trans
        ((hc₀ φ.1 y).trans ?_))
    exact mul_le_mul_of_nonneg_left (c11_sqrt_le_left
      (metricExteriorInnerAt_self_nonneg g y (φ.2 y))) hB₀
  have h2 : ‖(W.formCovec g 2 φ.2 y).comp (EvenFibre.snd W.n)‖ ≤
      B₂ * √(metricExteriorInnerAt g y (φ.1 y) (φ.1 y) +
        metricExteriorInnerAt g y (φ.2 y) (φ.2 y)) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (EvenFibre.norm_snd_le W.n)).trans
        ((hc₂ φ.2 y).trans ?_))
    exact mul_le_mul_of_nonneg_left (c11_sqrt_le_right
      (metricExteriorInnerAt_self_nonneg g y (φ.1 y))) hB₂
  have := add_le_add h1 h2
  rw [← add_mul] at this
  exact this

/-- **Uniform bound for pair kernels**: `‖pairKernel φ y y'‖ ≤ C |φ(y)| |φ(y')|`, where
`|φ(y)|² = |f(y)|² + |ω(y)|²`. -/
theorem exists_norm_pairKernel_le [CompactSpace M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : DifferentialForm 𝓘(ℝ, E) M 0 × DifferentialForm 𝓘(ℝ, E) M 2)
      (y y' : M), ‖W.pairKernel g φ y y'‖ ≤
        C * (√(metricExteriorInnerAt g y (φ.1 y) (φ.1 y) +
            metricExteriorInnerAt g y (φ.2 y) (φ.2 y)) *
          √(metricExteriorInnerAt g y' (φ.1 y') (φ.1 y') +
            metricExteriorInnerAt g y' (φ.2 y') (φ.2 y'))) := by
  obtain ⟨A, hA, hv⟩ := W.exists_norm_pairVec_le g
  obtain ⟨B, hB, hc⟩ := W.exists_norm_pairCovec_le g
  refine ⟨B * A, by positivity, fun φ y y' => ?_⟩
  rw [norm_pairKernel]
  refine (mul_le_mul (hc φ y') (hv φ y) (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

end Data
end Whitney

/-! ### Mode-kernel series in Whitney coordinates (APS step A2.4)

For a family of pairs `φ_i = (f_i, ω_i) ∈ Ω⁰ × Ω²` on a compact manifold with a Whitney embedding
and scalar mode kernels `k_i(u, v)`, the series
`S((u,y),(v,y')) = Σ_i k_i(u,v) · pairKernel φ_i y y'  : Λ⁰V* × Λ²V* → Λ⁰V* × Λ²V*`
is bounded and continuous on `u, v ≥ 0` as soon as
`|k_i(u,v)| √(|φ_i(y)|² |φ_i(y')|²) ≤ m_i G(u,v)` with `Σ m_i < ∞` (Weierstrass M-test).
This is the form in which the APS cylinder kernels (and their `u`-derivatives) enter the gluing. -/

/-- The pointwise density `|f(y)|² + |ω(y)|²` of a pair `(f, ω) ∈ Ω⁰ × Ω²`. -/
def pairDensity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (φ : DifferentialForm 𝓘(ℝ, E) M 0 × DifferentialForm 𝓘(ℝ, E) M 2) (y : M) : ℝ :=
  metricExteriorInnerAt g y (φ.1 y) (φ.1 y) + metricExteriorInnerAt g y (φ.2 y) (φ.2 y)

theorem pairDensity_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (φ : DifferentialForm 𝓘(ℝ, E) M 0 × DifferentialForm 𝓘(ℝ, E) M 2) (y : M) :
    0 ≤ pairDensity g φ y :=
  add_nonneg (metricExteriorInnerAt_self_nonneg g y _) (metricExteriorInnerAt_self_nonneg g y _)

namespace Whitney
namespace Data

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (W : Data E M) (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {ι : Type*}

/-- One term `k_i(u,v) · pairKernel φ_i y y'` of a mode-kernel series (the scalar is put on the
vector side of the rank-one map). -/
def modeKernelTerm (k : ℝ) (φ : DifferentialForm 𝓘(ℝ, E) M 0 × DifferentialForm 𝓘(ℝ, E) M 2)
    (y y' : M) : EvenFibre W.n →L[ℝ] EvenFibre W.n :=
  (W.pairCovec g φ y').smulRight (k • W.pairVec φ y)

theorem norm_modeKernelTerm (k : ℝ)
    (φ : DifferentialForm 𝓘(ℝ, E) M 0 × DifferentialForm 𝓘(ℝ, E) M 2) (y y' : M) :
    ‖W.modeKernelTerm g k φ y y'‖ = |k| * ‖W.pairKernel g φ y y'‖ := by
  rw [modeKernelTerm, norm_pairKernel, ContinuousLinearMap.norm_smulRight_apply, norm_smul,
    Real.norm_eq_abs]
  ring

/-- The mode-kernel series `Σ_i k_i(u,v) · pairKernel φ_i y y'`. -/
def modeKernelSeries (k : ι → ℝ → ℝ → ℝ)
    (φ : ι → DifferentialForm 𝓘(ℝ, E) M 0 × DifferentialForm 𝓘(ℝ, E) M 2) (p q : ℝ × M) :
    EvenFibre W.n →L[ℝ] EvenFibre W.n :=
  ∑' i, W.modeKernelTerm g (k i p.1 q.1) (φ i) p.2 q.2

/-- Each term is bounded by `C m_i G(u,v)`. -/
theorem norm_modeKernel_term_le {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ φ y y', ‖W.pairKernel g φ y y'‖ ≤
      C * (√(pairDensity g φ y) * √(pairDensity g φ y')))
    {k : ι → ℝ → ℝ → ℝ}
    {φ : ι → DifferentialForm 𝓘(ℝ, E) M 0 × DifferentialForm 𝓘(ℝ, E) M 2}
    {m : ι → ℝ} {G : ℝ → ℝ → ℝ}
    (hdom : ∀ i u v y y', 0 ≤ u → 0 ≤ v →
      |k i u v| * √(pairDensity g (φ i) y * pairDensity g (φ i) y') ≤ m i * G u v)
    (i : ι) {p q : ℝ × M} (hp : 0 ≤ p.1) (hq : 0 ≤ q.1) :
    ‖W.modeKernelTerm g (k i p.1 q.1) (φ i) p.2 q.2‖ ≤ C * (m i * G p.1 q.1) := by
  rw [norm_modeKernelTerm]
  have hk := hC (φ i) p.2 q.2
  rw [← Real.sqrt_mul (pairDensity_nonneg g (φ i) p.2)] at hk
  calc |k i p.1 q.1| * ‖W.pairKernel g (φ i) p.2 q.2‖
      ≤ |k i p.1 q.1| * (C * √(pairDensity g (φ i) p.2 * pairDensity g (φ i) q.2)) :=
        mul_le_mul_of_nonneg_left hk (abs_nonneg _)
    _ = C * (|k i p.1 q.1| * √(pairDensity g (φ i) p.2 * pairDensity g (φ i) q.2)) := by ring
    _ ≤ C * (m i * G p.1 q.1) := mul_le_mul_of_nonneg_left (hdom i p.1 q.1 p.2 q.2 hp hq) hC0

/-- **Bound for mode-kernel series**: `‖S(p, q)‖ ≤ C (Σ_i m_i) G(u,v)` for `u, v ≥ 0`. -/
theorem norm_modeKernelSeries_le {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ φ y y', ‖W.pairKernel g φ y y'‖ ≤
      C * (√(pairDensity g φ y) * √(pairDensity g φ y')))
    {k : ι → ℝ → ℝ → ℝ}
    {φ : ι → DifferentialForm 𝓘(ℝ, E) M 0 × DifferentialForm 𝓘(ℝ, E) M 2}
    {m : ι → ℝ} {G : ℝ → ℝ → ℝ} (hms : Summable m)
    (hdom : ∀ i u v y y', 0 ≤ u → 0 ≤ v →
      |k i u v| * √(pairDensity g (φ i) y * pairDensity g (φ i) y') ≤ m i * G u v)
    {p q : ℝ × M} (hp : 0 ≤ p.1) (hq : 0 ≤ q.1) :
    ‖W.modeKernelSeries g k φ p q‖ ≤ C * ((∑' i, m i) * G p.1 q.1) := by
  have hsum : HasSum (fun i => C * (m i * G p.1 q.1)) (C * ((∑' i, m i) * G p.1 q.1)) :=
    (hms.hasSum.mul_right (G p.1 q.1)).mul_left C
  exact tsum_of_norm_bounded hsum fun i => W.norm_modeKernel_term_le g hC0 hC hdom i hp hq

/-- **Continuity of mode-kernel series** on `{u ≥ 0} × {v ≥ 0}` (Weierstrass M-test). -/
theorem continuousOn_modeKernelSeries {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ φ y y', ‖W.pairKernel g φ y y'‖ ≤
      C * (√(pairDensity g φ y) * √(pairDensity g φ y')))
    {k : ι → ℝ → ℝ → ℝ}
    {φ : ι → DifferentialForm 𝓘(ℝ, E) M 0 × DifferentialForm 𝓘(ℝ, E) M 2}
    {m : ι → ℝ} {G : ℝ → ℝ → ℝ} (hms : Summable m) (hm0 : ∀ i, 0 ≤ m i)
    (hG : ∀ u v, 0 ≤ u → 0 ≤ v → G u v ≤ 1)
    (hk : ∀ i, Continuous fun p : ℝ × ℝ => k i p.1 p.2)
    (hdom : ∀ i u v y y', 0 ≤ u → 0 ≤ v →
      |k i u v| * √(pairDensity g (φ i) y * pairDensity g (φ i) y') ≤ m i * G u v) :
    ContinuousOn (fun pq : (ℝ × M) × (ℝ × M) => W.modeKernelSeries g k φ pq.1 pq.2)
      {pq | 0 ≤ pq.1.1 ∧ 0 ≤ pq.2.1} := by
  have hcont : ∀ i, Continuous fun pq : (ℝ × M) × (ℝ × M) =>
      W.modeKernelTerm g (k i pq.1.1 pq.2.1) (φ i) pq.1.2 pq.2.2 := fun i =>
    (ContinuousLinearMap.smulRightL ℝ (EvenFibre W.n) (EvenFibre W.n)).continuous₂.comp
      (((W.continuous_pairCovec g (φ i)).comp (continuous_snd.comp continuous_snd)).prodMk
        (((hk i).comp ((continuous_fst.comp continuous_fst).prodMk
          (continuous_fst.comp continuous_snd))).smul
          ((W.continuous_pairVec (φ i)).comp (continuous_snd.comp continuous_fst))))
  refine continuousOn_tsum (u := fun i => C * m i) (fun i => (hcont i).continuousOn)
    (hms.mul_left C) fun i pq hpq => ?_
  refine (W.norm_modeKernel_term_le g hC0 hC hdom i hpq.1 hpq.2).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hm0 i) (hG _ _ hpq.1 hpq.2)) hC0

theorem modeKernelTerm_eq_smulRightL (k : ℝ)
    (φ : DifferentialForm 𝓘(ℝ, E) M 0 × DifferentialForm 𝓘(ℝ, E) M 2) (y y' : M) :
    W.modeKernelTerm g k φ y y' =
      ContinuousLinearMap.smulRightL ℝ (EvenFibre W.n) (EvenFibre W.n) (W.pairCovec g φ y')
        (k • W.pairVec φ y) := rfl

theorem hasDerivAt_modeKernelTerm {f : ℝ → ℝ} {f' u : ℝ} (hf : HasDerivAt f f' u)
    (φ : DifferentialForm 𝓘(ℝ, E) M 0 × DifferentialForm 𝓘(ℝ, E) M 2) (y y' : M) :
    HasDerivAt (fun z => W.modeKernelTerm g (f z) φ y y') (W.modeKernelTerm g f' φ y y') u := by
  have h := (ContinuousLinearMap.smulRightL ℝ (EvenFibre W.n) (EvenFibre W.n)
    (W.pairCovec g φ y')).hasFDerivAt.comp_hasDerivAt u (hf.smul_const (W.pairVec φ y))
  simp only [Function.comp_def] at h
  simp only [modeKernelTerm_eq_smulRightL]
  exact h

/-- **Termwise `u`-differentiation of mode-kernel series** at interior points `u > 0`: if
`∂_u k_i = k'_i` and both families are dominated as above, then
`∂_u S_k((u,y),(v,y')) = S_{k'}((u,y),(v,y'))`. -/
theorem hasDerivAt_modeKernelSeries {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ φ y y', ‖W.pairKernel g φ y y'‖ ≤
      C * (√(pairDensity g φ y) * √(pairDensity g φ y')))
    {k k' : ι → ℝ → ℝ → ℝ}
    {φ : ι → DifferentialForm 𝓘(ℝ, E) M 0 × DifferentialForm 𝓘(ℝ, E) M 2}
    {m m' : ι → ℝ} {G G' : ℝ → ℝ → ℝ} (hms : Summable m) (hms' : Summable m')
    (hm0' : ∀ i, 0 ≤ m' i) (hG' : ∀ u v, 0 ≤ u → 0 ≤ v → G' u v ≤ 1)
    (hdom : ∀ i u v y y', 0 ≤ u → 0 ≤ v →
      |k i u v| * √(pairDensity g (φ i) y * pairDensity g (φ i) y') ≤ m i * G u v)
    (hdom' : ∀ i u v y y', 0 ≤ u → 0 ≤ v →
      |k' i u v| * √(pairDensity g (φ i) y * pairDensity g (φ i) y') ≤ m' i * G' u v)
    (hderiv : ∀ i u v, 0 < u → HasDerivAt (fun w => k i w v) (k' i u v) u)
    {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v) (y y' : M) :
    HasDerivAt (fun w => W.modeKernelSeries g k φ (w, y) (v, y'))
      (W.modeKernelSeries g k' φ (u, y) (v, y')) u := by
  have hsum0 : Summable fun i => W.modeKernelTerm g (k i u v) (φ i) y y' :=
    Summable.of_norm_bounded ((hms.mul_right (G u v)).mul_left C) fun i =>
      W.norm_modeKernel_term_le g hC0 hC hdom i (p := (u, y)) (q := (v, y')) hu.le hv
  have h := hasDerivAt_tsum_of_isPreconnected (u := fun i => C * m' i) (t := Set.Ioi (0 : ℝ))
    (g := fun i z => W.modeKernelTerm g (k i z v) (φ i) y y')
    (g' := fun i z => W.modeKernelTerm g (k' i z v) (φ i) y y')
    (hms'.mul_left C) isOpen_Ioi isPreconnected_Ioi
    (fun i w hw => W.hasDerivAt_modeKernelTerm g (hderiv i w v hw) (φ i) y y')
    (fun i w hw => (W.norm_modeKernel_term_le g hC0 hC hdom' i (p := (w, y)) (q := (v, y'))
      (le_of_lt hw) hv).trans (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (hm0' i) (hG' _ _ (le_of_lt hw) hv)) hC0))
    hu hsum0 hu
  exact h

end Data
end Whitney

end IndexTheory
