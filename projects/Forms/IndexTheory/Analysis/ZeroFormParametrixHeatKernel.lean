import DifferentialGeometry.Analysis.Heat.Kernel.Representation
import DifferentialGeometry.Analysis.Heat.Kernel.DuhamelBound
import IndexTheory.Geometry.WhitneyFormMetricBound
import IndexTheory.Geometry.ZeroFormLaplacianBridge
import IndexTheory.Connection.HodgeLaplacianZeroFormConnectionBridge

/-!
# The zero-form Gaussian parametrix and the scalar heat kernel

* `abs_sub_heatKernel_le_of_forced`: a forced scalar heat solution with `O(s²)` forcing whose
  heat-kernel pairing starts at the point mass at `y` stays within `A t³` of the heat kernel
  (DifferentialGeometry's `L∞` Duhamel comparison).
* `tendsto_integral_heatKernel_sub_mul_of_weak`: weak point-mass convergence against smooth test
  functions with an `L¹` bound gives the shifted heat-kernel pairing limit.
* `exists_zeroForm_parametrix_heatKernel_sub_le`: for zero-form kernels `G, R` with the properties
  of `exists_global_gaussianParametrix_zeroForm`, `|G t x y 1 − K_t(x, y)| ≤ A t³` on `0 < t ≤ 1`,
  where `K` is the scalar heat kernel of `Δ₀ = −Δ_g`.
-/



noncomputable section

namespace IndexTheory

section ScalarHeatComparison
open Set Filter Topology MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

private local instance scMeasM : MeasurableSpace M := borel M
private local instance scBorelM : BorelSpace M := ⟨rfl⟩

/-- **Scalar heat-kernel comparison with a prescribed power.** Forcing bounded by `A s^power`
and the actual point-mass initial pairing give error at most `A t^(power+1)`. -/
theorem abs_sub_heatKernel_le_of_forced_pow (g : SmoothRiemannianMetric I M) {A : ℝ} (hA : 0 ≤ A) (power : ℕ)
    {u f : ℝ → M → ℝ} (y : M)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => u q.1 q.2) (Ioi 0 ×ˢ univ))
    (heq : ∀ s : ℝ, 0 < s → ∀ x : M, HasDerivAt (fun s' => u s' x)
      (laplacian (LeviCivita g) g (u s) x + f s x) s)
    (hf : ContinuousOn (fun q : ℝ × M => f q.1 q.2) (Ioi 0 ×ˢ univ))
    (hfb : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x : M, |f s x| ≤ A * s ^ power)
    (hinit : ∀ t : ℝ, 0 < t → ∀ x : M,
      Tendsto (fun s => ∫ z, heatKernel g (t - s) x z * u s z
          ∂riemannianVolumeMeasure (I := I) (M := M) g)
        (𝓝[>] 0) (𝓝 (heatKernel g t x y))) :
    ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x : M, |u t x - heatKernel g t x y| ≤ A * t ^ (power + 1) := by
  intro t ht x
  let D : RealTimeInterval :=
    { carrier := Ioi 0, regular := Ioi 0, initial := 1, initial_mem := mem_Ioi.mpr one_pos,
      regular_subset := subset_rfl, regular_isOpen := isOpen_Ioi,
      regular_mem_nhds := fun h => isOpen_Ioi.mem_nhds h }
  have hH : Parabolic.IsHeatForcedOnStationary D g f u :=
    { jointSmooth := hu
      jointCont := hu.continuousOn
      sliceSmooth := fun s hs => by
        have hι : ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞ (fun x : M => (s, x)) :=
          contMDiff_const.prodMk contMDiff_id
        exact contMDiffOn_univ.mp (hu.comp hι.contMDiffOn (fun x _ => ⟨hs, mem_univ x⟩))
      equation := fun s hs x => by
        simpa only [laplacianAt, stationaryMetricFamily,
          LeviCivita_eq_leviCivitaConnectionOfMetric] using heq s hs x }
  have hbd : ∀ s ∈ Ioo 0 t, ∀ z, ‖f s z‖ ≤ A * t ^ power := fun s hs z => by
    rw [Real.norm_eq_abs]
    exact (hfb s ⟨hs.1, hs.2.le.trans ht.2⟩ z).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1.le hs.2.le power) hA)
  have hint := intervalIntegrable_integral_heatKernel_mul_of_bounded g ht.1.le x
    (hf.mono (fun q hq => ⟨hq.1.1, mem_univ _⟩)) hbd
  have h := norm_sub_heatKernel_le_of_initial_pairing_tendsto g hH ht.1 (fun s hs => hs.1)
    ht.1 x y hint (fun s hs => ae_of_all _ (hbd s hs)) (by simpa only [sub_zero] using hinit t ht.1 x)
  rw [sub_zero, Real.norm_eq_abs] at h
  calc _ ≤ t * (A * t ^ power) := h
    _ = A * t ^ (power + 1) := by rw [pow_succ]; ring


/-- The quadratic-forcing specialization. -/
theorem abs_sub_heatKernel_le_of_forced (g : SmoothRiemannianMetric I M) {A : ℝ} (hA : 0 ≤ A)
    {u f : ℝ → M → ℝ} (y : M)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => u q.1 q.2) (Ioi 0 ×ˢ univ))
    (heq : ∀ s : ℝ, 0 < s → ∀ x : M, HasDerivAt (fun s' => u s' x)
      (laplacian (LeviCivita g) g (u s) x + f s x) s)
    (hf : ContinuousOn (fun q : ℝ × M => f q.1 q.2) (Ioi 0 ×ˢ univ))
    (hfb : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x : M, |f s x| ≤ A * s ^ 2)
    (hinit : ∀ t : ℝ, 0 < t → ∀ x : M,
      Tendsto (fun s => ∫ z, heatKernel g (t - s) x z * u s z
          ∂riemannianVolumeMeasure (I := I) (M := M) g)
        (𝓝[>] 0) (𝓝 (heatKernel g t x y))) :
    ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x : M, |u t x - heatKernel g t x y| ≤ A * t ^ 3 := by
  simpa only [Nat.reduceAdd] using
    abs_sub_heatKernel_le_of_forced_pow g hA 2 y hu heq hf hfb hinit

/-- **Shifted initial limit for scalar columns.** A weak point mass at `y` (against smooth test
functions) with eventually bounded `L¹` norm pairs with the shifted heat kernel to its column. -/
theorem tendsto_integral_heatKernel_sub_mul_of_weak (g : SmoothRiemannianMetric I M)
    {u : ℝ → M → ℝ} (y : M) {B : ℝ}
    (hweak : ∀ h : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ h →
      Tendsto (fun s => ∫ z, h z * u s z ∂riemannianVolumeMeasure (I := I) (M := M) g)
        (𝓝[>] 0) (𝓝 (h y)))
    (hL1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), Integrable (u s) (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      ∫ z, |u s z| ∂riemannianVolumeMeasure (I := I) (M := M) g ≤ B)
    {t : ℝ} (ht : 0 < t) (x : M) :
    Tendsto (fun s => ∫ z, heatKernel g (t - s) x z * u s z
        ∂riemannianVolumeMeasure (I := I) (M := M) g) (𝓝[>] 0) (𝓝 (heatKernel g t x y)) := by
  have h0 := hweak (fun z => heatKernel g t x z) (heatKernel_right_contMDiff g ht x)
  have hU := tendstoUniformly_heatKernel_sub g ht x
  have hcont : ∀ s, s < t → Continuous (fun z => heatKernel g (t - s) x z) := fun s hs =>
    (heatKernel_right_contMDiff g (sub_pos.mpr hs) x).continuous
  rw [← add_zero (heatKernel g t x y)]
  have hsplit : (fun s => ∫ z, heatKernel g (t - s) x z * u s z
      ∂riemannianVolumeMeasure (I := I) (M := M) g) =ᶠ[𝓝[>] 0]
      (fun s => (∫ z, heatKernel g t x z * u s z ∂riemannianVolumeMeasure (I := I) (M := M) g) +
        ∫ z, (heatKernel g (t - s) x z - heatKernel g t x z) * u s z
          ∂riemannianVolumeMeasure (I := I) (M := M) g) := by
    let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
    have hlt : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < t :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)
    filter_upwards [hL1, hlt] with s hs hst
    have hb1 : ∃ C, ∀ z, ‖heatKernel g (t - s) x z‖ ≤ C :=
      (hcont s hst).bounded_above_of_compact_support (HasCompactSupport.of_compactSpace _)
    have hb2 : ∃ C, ∀ z, ‖heatKernel g t x z‖ ≤ C :=
      (heatKernel_right_contMDiff g ht x).continuous.bounded_above_of_compact_support
        (HasCompactSupport.of_compactSpace _)
    have hi1 : Integrable (fun z => heatKernel g t x z * u s z)
        (riemannianVolumeMeasure (I := I) (M := M) g) :=
      hs.1.bdd_mul (heatKernel_right_contMDiff g ht x).continuous.aestronglyMeasurable
        (ae_of_all _ hb2.choose_spec)
    have hi2 : Integrable (fun z => (heatKernel g (t - s) x z - heatKernel g t x z) * u s z)
        (riemannianVolumeMeasure (I := I) (M := M) g) := by
      obtain ⟨C₁, hC₁⟩ := hb1
      obtain ⟨C₂, hC₂⟩ := hb2
      exact hs.1.bdd_mul ((hcont s hst).sub (heatKernel_right_contMDiff g ht x).continuous
        ).aestronglyMeasurable (ae_of_all _ (fun z => (norm_sub_le _ _).trans
          (add_le_add (hC₁ z) (hC₂ z)) : ∀ z, _ ≤ C₁ + C₂))
    rw [← integral_add hi1 hi2]
    congr 1
    funext z
    ring
  refine Tendsto.congr' hsplit.symm (h0.add ?_)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / (|B| + 1) := div_pos hε (by positivity)
  have hUε := Metric.tendstoUniformly_iff.mp hU _ hδ
  filter_upwards [hUε, hL1] with s hs hsL
  rw [dist_zero_right, Real.norm_eq_abs]
  calc |∫ z, (heatKernel g (t - s) x z - heatKernel g t x z) * u s z
        ∂riemannianVolumeMeasure (I := I) (M := M) g|
      ≤ ∫ z, |(heatKernel g (t - s) x z - heatKernel g t x z) * u s z|
          ∂riemannianVolumeMeasure (I := I) (M := M) g := abs_integral_le_integral_abs
    _ ≤ ∫ z, ε / (|B| + 1) * |u s z| ∂riemannianVolumeMeasure (I := I) (M := M) g := by
        apply integral_mono_of_nonneg (Eventually.of_forall (fun z => abs_nonneg _))
          (hsL.1.abs.const_mul _)
        refine Eventually.of_forall (fun z => ?_)
        show |(heatKernel g (t - s) x z - heatKernel g t x z) * u s z| ≤ ε / (|B| + 1) * |u s z|
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        have := hs z
        rw [Real.dist_eq, abs_sub_comm] at this
        exact this.le
    _ = ε / (|B| + 1) * ∫ z, |u s z| ∂riemannianVolumeMeasure (I := I) (M := M) g :=
        integral_const_mul _ _
    _ ≤ ε / (|B| + 1) * |B| :=
        mul_le_mul_of_nonneg_left (hsL.2.trans (le_abs_self B)) hδ.le
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg B]

end ScalarHeatComparison


section ZeroFormHeatComparison
open Bundle Manifold Set Filter Topology MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]
private abbrev zfcTangentContinuity :=
  IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x)
variable [zfcTangentContinuity (E := E) (M := M)]
attribute [local instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
private local instance zfcMeasM : MeasurableSpace M := borel M
private local instance zfcBorelM : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)] [PseudoEMetricSpace M]
  [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]
  [zfcTangentContinuity (E := E) (M := M)] in
/-- The value of a jointly smooth family of zero-form values is jointly smooth. -/
theorem contMDiffOn_zeroForm_value
    {σ : ℝ → ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 0]→L[ℝ] ℝ} {S : Set (ℝ × M)}
    (hσ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 0]→L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, σ z.1 z.2⟩ : TotalSpace (E [⋀^Fin 0]→L[ℝ] ℝ)
        (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin 0]→L[ℝ] ℝ))) S) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => σ z.1 z.2 (0 : Fin 0 → E)) S := by
  intro z hz
  have h := (contMDiffWithinAt_totalSpace.mp (hσ z hz)).2
  let L : (E [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ
      (Fin 0)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hL := (L.contMDiff.contMDiffAt).comp_contMDiffWithinAt z h
  refine hL.congr (fun w _ => ?_) ?_ <;>
  · dsimp [L]
    erw [continuousAlternatingMap_trivializationAt_apply (m := 0) (IM := 𝓘(ℝ, E)) (M := M)]
    change σ _ _ (0 : Fin 0 → E) = σ _ _ _
    exact congrArg _ (Subsingleton.elim _ _)

omit [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)] [PseudoEMetricSpace M]
  [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]
  [zfcTangentContinuity (E := E) (M := M)] in
/-- **`Δ₀`: the glued Gaussian parametrix has a prescribed-power error of the true heat kernel.** For kernels
`G, R` on zero-forms with the properties of `exists_global_gaussianParametrix_zeroForm` (heat
equation, residual bound (P3), weak initial condition (P4'), point-variable column bound, joint
smoothness), the value `G t x y 1` differs from DifferentialGeometry's scalar heat kernel
`K_t(x, y)` of `Δ₀` by at most `A t^(rate+3)` for `0 < t ≤ 1`, uniformly in `x, y`. -/
theorem exists_zeroForm_parametrix_heatKernel_sub_pow_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (o : ManifoldOrientation 𝓘(ℝ, E) M 4)
    (W : Whitney.Data E M)
    (G R : ℝ → M → M → (E [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 0]→L[ℝ] ℝ))
    (hheat : ∀ s : ℝ, 0 < s → ∀ (y : M) (b : E [⋀^Fin 0]→L[ℝ] ℝ),
        ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 0]→L[ℝ] ℝ)) ∞
          (fun x => (⟨x, G s x y b⟩ : TotalSpace (E [⋀^Fin 0]→L[ℝ] ℝ)
            (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin 0]→L[ℝ] ℝ))) ∧
        ∀ x : M, HasDerivAt (F := TangentSpace 𝓘(ℝ, E) x [⋀^Fin 0]→L[ℝ] ℝ) (fun s' => G s' x y b)
          (@HAdd.hAdd (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 0]→L[ℝ] ℝ)
            (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 0]→L[ℝ] ℝ) (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 0]→L[ℝ] ℝ) _
            (R s x y b)
            (rawBundleConnLap g ((LeviCivita g).alternating 0)
              (fun x' => G s x' y b) x)) s)
    (rate : ℕ)
    (hP3 : ∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x y : M,
        ‖W.transfer 0 (R s) x y‖ ≤ A * s ^ (rate + 2))
    (hP4 : ∀ (y : M) (b : E [⋀^Fin 0]→L[ℝ] ℝ) (h : DifferentialForm 𝓘(ℝ, E) M 0),
        Tendsto (fun s : ℝ => ∫ x, metricExteriorInnerAt g x (h x) (G s x y b)
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
          (𝓝[>] 0) (𝓝 (metricExteriorInnerAt g y (h y) b)))
    (hP1 : ContinuousOn (fun q : ℝ × M × M => W.transfer 0 (G q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    (hP2x : ∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ y : M,
        ∫ x, ‖W.transfer 0 (G s) x y‖ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A)
    (hJ : ∀ (y : M) (b : E [⋀^Fin 0]→L[ℝ] ℝ),
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 0]→L[ℝ] ℝ)) ∞
          (fun z : ℝ × M => (⟨z.2, G z.1 z.2 y b⟩ : TotalSpace (E [⋀^Fin 0]→L[ℝ] ℝ)
            (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin 0]→L[ℝ] ℝ))) (Ioi 0 ×ˢ univ) ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 0]→L[ℝ] ℝ)) ∞
          (fun z : ℝ × M => (⟨z.2, R z.1 z.2 y b⟩ : TotalSpace (E [⋀^Fin 0]→L[ℝ] ℝ)
            (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin 0]→L[ℝ] ℝ))) (Ioi 0 ×ˢ univ)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x y : M,
      |G t x y (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1) (0 : Fin 0 → E) -
        heatKernel g t x y| ≤ A * t ^ (rate + 3) := by
  classical
  let b₁ : E [⋀^Fin 0]→L[ℝ] ℝ := ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1
  obtain ⟨A3, hA30, hA3⟩ := hP3
  obtain ⟨A2, hA20, hA2⟩ := hP2x
  obtain ⟨Cι, hCι, hι⟩ := W.exists_norm_ι_le g 0
  have hb1 : ∀ y : M, ‖W.ι 0 y b₁‖ ≤ Cι := by
    intro y
    have h := hι y b₁
    rw [metricExteriorInnerAt_zeroForm g o (by norm_num) y b₁ b₁] at h
    change ‖W.ι 0 y b₁‖ ≤ Cι * Real.sqrt (1 * 1) at h
    rwa [mul_one, Real.sqrt_one, mul_one] at h
  -- values of zero-forms are bounded by norms of their Whitney images
  have hval : ∀ (K' : ℝ → M → M → (E [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 0]→L[ℝ] ℝ)) s x y,
      |K' s x y b₁ (0 : Fin 0 → E)| ≤ ‖W.transfer 0 (K' s) x y‖ * Cι := by
    intro K' s x y
    have heq : W.transfer 0 (K' s) x y (W.ι 0 y b₁) = W.ι 0 x (K' s x y b₁) := by
      change W.ι 0 x (K' s x y (W.ρ 0 y (W.ι 0 y b₁))) = _
      rw [W.ρ_ι]
    have hv : (W.ι 0 x (K' s x y b₁)) (0 : Fin 0 → EuclideanSpace ℝ (Fin W.n)) =
        K' s x y b₁ (0 : Fin 0 → E) := by
      change (K' s x y b₁) _ = _
      exact congrArg _ (Subsingleton.elim _ _)
    have hle := ContinuousAlternatingMap.le_opNorm (W.ι 0 x (K' s x y b₁))
      (0 : Fin 0 → EuclideanSpace ℝ (Fin W.n))
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, hv, Real.norm_eq_abs] at hle
    calc _ ≤ ‖W.ι 0 x (K' s x y b₁)‖ := hle
      _ = ‖W.transfer 0 (K' s) x y (W.ι 0 y b₁)‖ := by rw [heq]
      _ ≤ ‖W.transfer 0 (K' s) x y‖ * ‖W.ι 0 y b₁‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb1 y) (norm_nonneg (W.transfer 0 (K' s) x y))
  refine ⟨A3 * Cι, mul_nonneg hA30 hCι, fun t ht x y => ?_⟩
  let u : ℝ → M → ℝ := fun s x => G s x y b₁ (0 : Fin 0 → E)
  let f : ℝ → M → ℝ := fun s x => R s x y b₁ (0 : Fin 0 → E)
  have hu : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => u q.1 q.2)
      (Ioi 0 ×ˢ univ) := contMDiffOn_zeroForm_value (σ := fun s x => G s x y b₁) (hJ y b₁).1
  have hfc : ContinuousOn (fun q : ℝ × M => f q.1 q.2) (Ioi 0 ×ˢ univ) :=
    (contMDiffOn_zeroForm_value (σ := fun s x => R s x y b₁) (hJ y b₁).2).continuousOn
  have hslice : ∀ s : ℝ, 0 < s → ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (u s) := fun s hs => by
    have hι' : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ (fun x : M => (s, x)) :=
      contMDiff_const.prodMk contMDiff_id
    exact contMDiffOn_univ.mp (hu.comp hι'.contMDiffOn (fun x _ => ⟨hs, mem_univ x⟩))
  have heq : ∀ s : ℝ, 0 < s → ∀ x : M, HasDerivAt (fun s' => u s' x)
      (laplacian (LeviCivita g) g (u s) x + f s x) s := by
    intro s hs x
    let ev : (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (TangentSpace 𝓘(ℝ, E) x) ℝ
        (Fin 0)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hd := ev.hasFDerivAt.comp_hasDerivAt s ((hheat s hs y b₁).2 x)
    let α : DifferentialForm 𝓘(ℝ, E) M 0 := ⟨fun x' => G s x' y b₁, (hheat s hs y b₁).1⟩
    have hlap : ev (rawBundleConnLap g ((LeviCivita g).alternating 0)
        (fun x' => G s x' y b₁) x) = laplacian (LeviCivita g) g (u s) x := by
      have h1 := rawBundleConnLap_zeroForm_eq_neg_metricHodgeLaplacianZeroForm g o α x
      have h2 := toFunction_metricHodgeLaplacianZeroForm_ofFunction g o (DifferentialForm.toFunction α)
        (DifferentialForm.contMDiff_toFunction α) x
      rw [DifferentialForm.ofFunction_toFunction] at h2
      change ev (rawBundleConnLap g ((LeviCivita g).alternating 0) (fun y => α y) x) = _
      rw [h1]
      have hu' : DifferentialForm.toFunction α = u s := by
        funext x'
        change (G s x' y b₁).toFun (0 : Fin 0 → TangentSpace 𝓘(ℝ, E) x') = _
        rfl
      rw [← hu', ← neg_neg (laplacian (LeviCivita g) g (DifferentialForm.toFunction α) x), ← h2]
      rfl
    refine hd.congr_deriv ((map_add ev _ _).trans ?_)
    rw [hlap, add_comm]
    rfl
  have hfb : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x : M, |f s x| ≤ (A3 * Cι) * s ^ (rate + 2) := by
    intro s hs x
    calc |f s x| ≤ ‖W.transfer 0 (R s) x y‖ * Cι := hval R s x y
      _ ≤ (A3 * s ^ (rate + 2)) * Cι := mul_le_mul_of_nonneg_right (hA3 s hs x y) hCι
      _ = _ := by ring
  have hweak : ∀ h : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ h →
      Tendsto (fun s => ∫ z, h z * u s z ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
        (𝓝[>] 0) (𝓝 (h y)) := by
    intro h hh
    have hlim := hP4 y b₁ (DifferentialForm.ofFunction h hh)
    have hpt : ∀ (z : M) (β : TangentSpace 𝓘(ℝ, E) z [⋀^Fin 0]→L[ℝ] ℝ),
        metricExteriorInnerAt g z (DifferentialForm.ofFunction h hh z) β = h z * β (0 : Fin 0 → E) := by
      intro z β
      rw [metricExteriorInnerAt_zeroForm g o (by norm_num) z,
        show (![] : Fin 0 → TangentSpace 𝓘(ℝ, E) z) = 0 from Subsingleton.elim _ _]
      rfl
    have hfun : (fun s : ℝ => ∫ x, metricExteriorInnerAt g x (DifferentialForm.ofFunction h hh x)
        (G s x y b₁) ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) =
        fun s => ∫ z, h z * u s z ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g :=
      funext fun s => integral_congr_ae (ae_of_all _ fun z => hpt z _)
    rw [hfun] at hlim
    convert hlim using 2
    erw [hpt y]
    exact (mul_one _).symm
  have hL1 : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      Integrable (u s) (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) ∧
      ∫ z, |u s z| ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A2 * Cι := by
    let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ, E)) (M := M) g
    have hI : Ioc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT one_pos
    filter_upwards [hI] with s hs
    have hint : Integrable (u s) (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) :=
      (hslice s hs.1).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hc0 : Continuous (fun z => W.transfer 0 (G s) z y) :=
      hP1.comp_continuous (continuous_const.prodMk (continuous_id.prodMk continuous_const))
        (fun z => ⟨hs.1, mem_univ _⟩)
    have hcT : Continuous (fun z => ‖W.transfer 0 (G s) z y‖) :=
      Continuous.norm (E := (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ]
        (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 0]→L[ℝ] ℝ)) hc0
    refine ⟨hint, ?_⟩
    calc ∫ z, |u s z| ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g
        ≤ ∫ z, ‖W.transfer 0 (G s) z y‖ * Cι
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g :=
          integral_mono_of_nonneg (Eventually.of_forall (fun z => abs_nonneg _))
            ((hcT.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mul_const _)
            (Eventually.of_forall (fun z => hval G s z y))
      _ = (∫ z, ‖W.transfer 0 (G s) z y‖ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) *
            Cι := integral_mul_const _ _
      _ ≤ A2 * Cι := mul_le_mul_of_nonneg_right (hA2 s hs y) hCι
  have hinit := fun t' (ht' : 0 < t') x' =>
    tendsto_integral_heatKernel_sub_mul_of_weak g y hweak hL1 ht' x'
  simpa only [Nat.add_assoc] using
    abs_sub_heatKernel_le_of_forced_pow g (mul_nonneg hA30 hCι) (rate + 2) y hu heq hfc hfb hinit t ht x


omit [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)] [PseudoEMetricSpace M]
  [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]
  [zfcTangentContinuity (E := E) (M := M)] in
/-- The cubic-error specialization. -/
theorem exists_zeroForm_parametrix_heatKernel_sub_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (o : ManifoldOrientation 𝓘(ℝ, E) M 4)
    (W : Whitney.Data E M)
    (G R : ℝ → M → M → (E [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 0]→L[ℝ] ℝ))
    (hheat : ∀ s : ℝ, 0 < s → ∀ (y : M) (b : E [⋀^Fin 0]→L[ℝ] ℝ),
        ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 0]→L[ℝ] ℝ)) ∞
          (fun x => (⟨x, G s x y b⟩ : TotalSpace (E [⋀^Fin 0]→L[ℝ] ℝ)
            (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin 0]→L[ℝ] ℝ))) ∧
        ∀ x : M, HasDerivAt (F := TangentSpace 𝓘(ℝ, E) x [⋀^Fin 0]→L[ℝ] ℝ) (fun s' => G s' x y b)
          (@HAdd.hAdd (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 0]→L[ℝ] ℝ)
            (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 0]→L[ℝ] ℝ) (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 0]→L[ℝ] ℝ) _
            (R s x y b)
            (rawBundleConnLap g ((LeviCivita g).alternating 0)
              (fun x' => G s x' y b) x)) s)
    (hP3 : ∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x y : M,
        ‖W.transfer 0 (R s) x y‖ ≤ A * s ^ 2)
    (hP4 : ∀ (y : M) (b : E [⋀^Fin 0]→L[ℝ] ℝ) (h : DifferentialForm 𝓘(ℝ, E) M 0),
        Tendsto (fun s : ℝ => ∫ x, metricExteriorInnerAt g x (h x) (G s x y b)
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
          (𝓝[>] 0) (𝓝 (metricExteriorInnerAt g y (h y) b)))
    (hP1 : ContinuousOn (fun q : ℝ × M × M => W.transfer 0 (G q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    (hP2x : ∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ y : M,
        ∫ x, ‖W.transfer 0 (G s) x y‖ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A)
    (hJ : ∀ (y : M) (b : E [⋀^Fin 0]→L[ℝ] ℝ),
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 0]→L[ℝ] ℝ)) ∞
          (fun z : ℝ × M => (⟨z.2, G z.1 z.2 y b⟩ : TotalSpace (E [⋀^Fin 0]→L[ℝ] ℝ)
            (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin 0]→L[ℝ] ℝ))) (Ioi 0 ×ˢ univ) ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 0]→L[ℝ] ℝ)) ∞
          (fun z : ℝ × M => (⟨z.2, R z.1 z.2 y b⟩ : TotalSpace (E [⋀^Fin 0]→L[ℝ] ℝ)
            (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin 0]→L[ℝ] ℝ))) (Ioi 0 ×ˢ univ)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x y : M,
      |G t x y (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1) (0 : Fin 0 → E) -
        heatKernel g t x y| ≤ A * t ^ 3 := by
  simpa only [Nat.zero_add] using
    exists_zeroForm_parametrix_heatKernel_sub_pow_le g o W G R hheat 0 hP3 hP4 hP1 hP2x hJ

end ZeroFormHeatComparison

end IndexTheory
