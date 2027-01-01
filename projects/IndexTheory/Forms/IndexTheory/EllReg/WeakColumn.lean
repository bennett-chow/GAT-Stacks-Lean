import IndexTheory.EllReg.FrameRep

/-!
# The weak solution against the Gaussian column

Throughout, `f i` are integrable functions on a compact part `K₀` of the base set of the
form-bundle trivialization at `c`, the `L¹(K₀)` limits of the frame pairings of an `L²`-Cauchy
sequence of smooth forms `αₙ` (`exists_frame_limit`). The limit functional on a section `σ`
supported in `K₀` is `frameFunctional f K₀ σ = ∑ᵢ ∫_{K₀} crd c i (σ x) * f i x`.

* `tendsto_integral_mei_of_frameLimit`: `∫ ⟨αₙ, σ⟩ → frameFunctional f K₀ σ` for bounded measurable
  coordinates.
-/

noncomputable section

open Bundle Manifold Set Filter Topology MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff BigOperators

namespace IndexTheory

namespace EllReg

section Functional

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]

private local instance wcFD : FiniteDimensional ℝ (E [⋀^Fin m]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := m)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite
private local instance wcMeas : MeasurableSpace M := borel M
private local instance wcBorel : BorelSpace M := ⟨rfl⟩

/-- The limit functional in frame coordinates. -/
def frameFunctional (c : M) (f : Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ)) → M → ℝ)
    (K₀ : Set M) (μ : Measure M) (σ : ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) : ℝ :=
  ∑ i, ∫ x in K₀, crd c i (σ x) * f i x ∂μ

omit [T2Space M] [CompactSpace M] in
/-- Frame coordinates of a section smooth on an open set are continuous there (within the base
set). -/
theorem continuousOn_crd (c : M) {O : Set M}
    {σ : ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ}
    (hσ : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun x => (⟨x, σ x⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ))) O)
    (i : Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ))) :
    ContinuousOn (fun x => crd c i (σ x)) (O ∩ (formTriv (m := m) (E := E) c).baseSet) := by
  have hmaps : MapsTo (fun x => (⟨x, σ x⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
      (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
      (O ∩ (formTriv (m := m) (E := E) c).baseSet) (formTriv (m := m) (E := E) c).source :=
    fun x hx => (formTriv (m := m) (E := E) c).mem_source.mpr hx.2
  have h := ((Trivialization.contMDiffOn_iff hmaps).mp (hσ.mono inter_subset_left)).2.continuousOn
  have hrepr : Continuous (fun v : E [⋀^Fin m]→L[ℝ] ℝ => (fibreBasis m E).repr v i) :=
    ((fibreBasis m E).coord i).continuous_of_finiteDimensional
  have h3 := hrepr.comp_continuousOn h
  exact h3

/-- **Convergence to the limit functional.** -/
theorem tendsto_integral_mei_of_frameLimit (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (c : M)
    {K₀ : Set M} (hK₀ : IsCompact K₀) (hK₀b : K₀ ⊆ (formTriv (m := m) (E := E) c).baseSet)
    {α : ℕ → DifferentialForm 𝓘(ℝ, E) M m}
    {f : Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ)) → M → ℝ}
    (hf : ∀ i, Integrable (f i) ((riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g).restrict K₀))
    (hlim : ∀ i, Tendsto (fun n => ∫ x in K₀, |metricExteriorInnerAt g x (α n x) (frame c i x) -
      f i x| ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) atTop (𝓝 0))
    {σ : ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ} (hσ0 : ∀ x ∉ K₀, σ x = 0)
    {B : ℝ} (hσB : ∀ x ∈ K₀, ∀ i, |crd c i (σ x)| ≤ B)
    (hσm : ∀ i, AEStronglyMeasurable (fun x => crd c i (σ x))
      ((riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g).restrict K₀)) :
    Tendsto (fun n => ∫ x, metricExteriorInnerAt g x (α n x) (σ x)
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) atTop
      (𝓝 (frameFunctional c f K₀ (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) σ)) := by
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ, E)) (M := M) g
  let μ := riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g
  have hfin : IsFiniteMeasure (μ.restrict K₀) :=
    isFiniteMeasure_restrict.mpr hK₀.measure_lt_top.ne
  have hu : ∀ n i, Integrable (fun x => metricExteriorInnerAt g x (α n x) (frame c i x))
      (μ.restrict K₀) := fun n i =>
    ((continuousOn_mei_frame g c (α n).contMDiff i).mono hK₀b).integrableOn_compact hK₀
  have hbdd : ∀ i, ∀ᵐ x ∂(μ.restrict K₀), ‖crd c i (σ x)‖ ≤ B := fun i =>
    (ae_restrict_mem hK₀.measurableSet).mono (fun x hx => by
      rw [Real.norm_eq_abs]; exact hσB x hx i)
  have hsplit : ∀ n, ∫ x, metricExteriorInnerAt g x (α n x) (σ x) ∂μ =
      ∑ i, ∫ x in K₀, crd c i (σ x) * metricExteriorInnerAt g x (α n x) (frame c i x) ∂μ := by
    intro n
    have h0 : ∀ x ∉ K₀, metricExteriorInnerAt g x (α n x) (σ x) = 0 := by
      intro x hx
      rw [hσ0 x hx, metricExteriorInnerAt_symm, metricExteriorInnerAt_zero_left]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
    rw [← integral_finsetSum _ (fun i _ => (hu n i).bdd_mul (hσm i) (hbdd i))]
    refine setIntegral_congr_fun hK₀.measurableSet (fun x hx => ?_)
    exact mei_eq_sum_crd g c (hK₀b hx) _ _
  refine Tendsto.congr (fun n => (hsplit n).symm) ?_
  refine tendsto_finsetSum _ (fun i _ => ?_)
  have hB0 : 0 ≤ max B 0 := le_max_right _ _
  have hdiff : ∀ n, |∫ x in K₀, crd c i (σ x) * metricExteriorInnerAt g x (α n x) (frame c i x) ∂μ -
      ∫ x in K₀, crd c i (σ x) * f i x ∂μ| ≤
      max B 0 * ∫ x in K₀, |metricExteriorInnerAt g x (α n x) (frame c i x) - f i x| ∂μ := by
    intro n
    rw [← integral_sub ((hu n i).bdd_mul (hσm i) (hbdd i)) ((hf i).bdd_mul (hσm i) (hbdd i)),
      ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
      (Eventually.of_forall (fun x => abs_nonneg _)) (((hu n i).sub (hf i)).abs.const_mul _) ?_)
    filter_upwards [ae_restrict_mem hK₀.measurableSet] with x hx
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right ((hσB x hx i).trans (le_max_left _ _)) (abs_nonneg _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun n => max B 0 *
    ∫ x in K₀, |metricExteriorInnerAt g x (α n x) (frame c i x) - f i x| ∂μ)
    (fun n => norm_nonneg _) (fun n => ?_) ?_
  · exact (le_of_eq (Real.norm_eq_abs _)).trans (hdiff n)
  · simpa using (hlim i).const_mul (max B 0)

omit [T2Space M] [CompactSpace M] in
/-- Coordinates of the column have the coordinates of `∂ₛ P` as time derivative. -/
theorem hasDerivAt_crd_colExt (hn : (Module.finrank ℝ E : ℝ) = 4) (χ : M → ℝ) (e : M → M → ℝ)
    (C : M → (E [⋀^Fin m]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ)
    (N : ℕ) (c : M) {x : M} (hx : x ∈ (formTriv (m := m) (E := E) c).baseSet) {s : ℝ}
    (hs : 0 < s) (p : M) (a : E [⋀^Fin m]→L[ℝ] ℝ)
    (i : Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ))) :
    HasDerivAt (fun r => crd c i (colExt χ e C N r p a x)) (crd c i (dcolExt χ e C N s p a x)) s := by
  have h1 : HasDerivAt (fun r => colExt χ e C N r p a x) (dcolExt χ e C N s p a x) s := by
    have hb := hasDerivAt_bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (e p)
      (fun j y => χ y ^ 2 • C p a j y) N x hs
    rw [← dcolExt_of_pos χ e C N hn hs p a x] at hb
    refine hb.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hs] with r hr
    rw [colExt_of_pos χ e C N hn hr p a]
  let L : (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ((fibreBasis m E).coord i).toContinuousLinearMap.comp
      ((formTriv (m := m) (E := E) c).continuousLinearMapAt ℝ x)
  have hL : ∀ u, L u = crd c i u := by
    intro u
    simp only [L, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      Module.Basis.coord_apply, crd]
    rw [Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hx]
  have h2 := L.hasFDerivAt.comp_hasDerivAt s h1
  rw [hL] at h2
  exact h2.congr_deriv rfl |>.congr_of_eventuallyEq (Eventually.of_forall (fun r => (hL _).symm))

end Functional

section Fubini

/-- **Fubini for a time integral against an integrable weight.** -/
theorem integral_intervalIntegral_mul_swap {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : Integrable f μ) {a b : ℝ} (hab : a ≤ b)
    {G : ℝ → X → ℝ}
    (hGm : AEStronglyMeasurable (fun q : X × ℝ => G q.2 q.1) (μ.prod (volume.restrict (Ioc a b))))
    {B : ℝ} (hGB : ∀ᵐ q ∂(μ.prod (volume.restrict (Ioc a b))), ‖G q.2 q.1‖ ≤ B) :
    ∫ x, (∫ s in a..b, G s x) * f x ∂μ = ∫ s in a..b, ∫ x, G s x * f x ∂μ := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  have hint : Integrable (fun q : X × ℝ => G q.2 q.1 * f q.1)
      (μ.prod (volume.restrict (Ioc a b))) := by
    have h1 : Integrable (fun q : X × ℝ => f q.1 * (1 : ℝ)) (μ.prod (volume.restrict (Ioc a b))) :=
      hf.mul_prod (integrable_const (1 : ℝ))
    have h2 := h1.bdd_mul hGm hGB
    simpa only [mul_one] using h2
  simp only [intervalIntegral.integral_of_le hab]
  rw [← integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall (fun x => ?_))
  exact (integral_mul_const (f x) _).symm

theorem intervalIntegrable_integral_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : Integrable f μ) {a b : ℝ} (hab : a ≤ b)
    {G : ℝ → X → ℝ}
    (hGm : AEStronglyMeasurable (fun q : X × ℝ => G q.2 q.1) (μ.prod (volume.restrict (Ioc a b))))
    {B : ℝ} (hGB : ∀ᵐ q ∂(μ.prod (volume.restrict (Ioc a b))), ‖G q.2 q.1‖ ≤ B) :
    IntervalIntegrable (fun s => ∫ x, G s x * f x ∂μ) volume a b := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  have hint : Integrable (fun q : X × ℝ => G q.2 q.1 * f q.1)
      (μ.prod (volume.restrict (Ioc a b))) := by
    have h1 : Integrable (fun q : X × ℝ => f q.1 * (1 : ℝ)) (μ.prod (volume.restrict (Ioc a b))) :=
      hf.mul_prod (integrable_const (1 : ℝ))
    have h2 := h1.bdd_mul hGm hGB
    simpa only [mul_one] using h2
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact hint.integral_prod_right

/-- **Passing an approximate identity through an `L¹` limit.** If a bounded family of weights
`H s` tested against each `uₙ` converges to the bounded weight `h₀`, and `uₙ → f` in `L¹`, then the
same holds against `f`. -/
theorem tendsto_sum_integral_of_L1_limit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} [Fintype ι] {S : Type*} {l : Filter S} {H : S → X → ι → ℝ} {h₀ : X → ι → ℝ}
    {D : ℝ} (hHm : ∀ᶠ s in l, ∀ i, AEStronglyMeasurable (fun x => H s x i) μ)
    (hHb : ∀ᶠ s in l, ∀ i, ∀ᵐ x ∂μ, ‖H s x i‖ ≤ D)
    (h₀m : ∀ i, AEStronglyMeasurable (fun x => h₀ x i) μ) (h₀b : ∀ i, ∀ᵐ x ∂μ, ‖h₀ x i‖ ≤ D)
    {u : ℕ → ι → X → ℝ} {f : ι → X → ℝ} (hu : ∀ n i, Integrable (u n i) μ)
    (hf : ∀ i, Integrable (f i) μ)
    (hlim : ∀ i, Tendsto (fun n => ∫ x, |u n i x - f i x| ∂μ) atTop (𝓝 0))
    (hn : ∀ n, Tendsto (fun s => ∑ i, ∫ x, H s x i * u n i x ∂μ) l
      (𝓝 (∑ i, ∫ x, h₀ x i * u n i x ∂μ))) :
    Tendsto (fun s => ∑ i, ∫ x, H s x i * f i x ∂μ) l (𝓝 (∑ i, ∫ x, h₀ x i * f i x ∂μ)) := by
  -- the error made by replacing `f` with `uₙ`
  have herr : ∀ (G : X → ι → ℝ), (∀ i, AEStronglyMeasurable (fun x => G x i) μ) →
      (∀ i, ∀ᵐ x ∂μ, ‖G x i‖ ≤ D) → ∀ n,
      |∑ i, ∫ x, G x i * f i x ∂μ - ∑ i, ∫ x, G x i * u n i x ∂μ| ≤
        ∑ i, max D 0 * ∫ x, |u n i x - f i x| ∂μ := by
    intro G hGm hGb n
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    rw [← integral_sub ((hf i).bdd_mul (hGm i) (hGb i)) ((hu n i).bdd_mul (hGm i) (hGb i)),
      ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
      (Eventually.of_forall (fun x => abs_nonneg _))
      (((hu n i).sub (hf i)).abs.const_mul _) ?_)
    filter_upwards [hGb i] with x hx
    rw [← mul_sub, abs_mul, abs_sub_comm (f i x)]
    exact mul_le_mul_of_nonneg_right ((le_of_eq (Real.norm_eq_abs _).symm).trans
      (hx.trans (le_max_left _ _))) (abs_nonneg _)
  have hδ : Tendsto (fun n => ∑ i, max D 0 * ∫ x, |u n i x - f i x| ∂μ) atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset ι)
      (fun i _ => (hlim i).const_mul (max D 0))
    simpa using h
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨n, hn'⟩ := (hδ.eventually (gt_mem_nhds (show (0 : ℝ) < η / 3 by positivity))).exists
  filter_upwards [hHm, hHb, Metric.tendsto_nhds.mp (hn n) (η / 3) (by positivity)] with s hs1 hs2 hs3
  rw [Real.dist_eq] at hs3 ⊢
  have e1 := herr (H s) hs1 hs2 n
  have e2 := herr h₀ h₀m h₀b n
  calc |∑ i, ∫ x, H s x i * f i x ∂μ - ∑ i, ∫ x, h₀ x i * f i x ∂μ|
      ≤ |∑ i, ∫ x, H s x i * f i x ∂μ - ∑ i, ∫ x, H s x i * u n i x ∂μ| +
        |∑ i, ∫ x, H s x i * u n i x ∂μ - ∑ i, ∫ x, h₀ x i * u n i x ∂μ| +
        |∑ i, ∫ x, h₀ x i * u n i x ∂μ - ∑ i, ∫ x, h₀ x i * f i x ∂μ| := by
        have := abs_sub_le (∑ i, ∫ x, H s x i * f i x ∂μ) (∑ i, ∫ x, H s x i * u n i x ∂μ)
          (∑ i, ∫ x, h₀ x i * f i x ∂μ)
        have := abs_sub_le (∑ i, ∫ x, H s x i * u n i x ∂μ) (∑ i, ∫ x, h₀ x i * u n i x ∂μ)
          (∑ i, ∫ x, h₀ x i * f i x ∂μ)
        linarith
    _ < η := by
        rw [abs_sub_comm (∑ i, ∫ x, h₀ x i * u n i x ∂μ)]
        linarith

end Fubini

section ColumnFTC

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]

private local instance wfFD : FiniteDimensional ℝ (E [⋀^Fin m]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := m)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite
private local instance wfMeas : MeasurableSpace M := borel M
private local instance wfBorel : BorelSpace M := ⟨rfl⟩

omit [T2Space M] [CompactSpace M] in
/-- Coordinates of a jointly smooth family of sections are jointly continuous. -/
theorem continuousOn_crd_family {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] (c : M) {S : Set (P × M)}
    {σ : P → ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ}
    (hσ : ContMDiffOn (IP.prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun q : P × M => (⟨q.2, σ q.1 q.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ))) S)
    (i : Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ))) :
    ContinuousOn (fun q : P × M => crd c i (σ q.1 q.2))
      (S ∩ {q | q.2 ∈ (formTriv (m := m) (E := E) c).baseSet}) := by
  have hmaps : MapsTo (fun q : P × M => (⟨q.2, σ q.1 q.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
      (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
      (S ∩ {q | q.2 ∈ (formTriv (m := m) (E := E) c).baseSet})
      (formTriv (m := m) (E := E) c).source :=
    fun q hq => (formTriv (m := m) (E := E) c).mem_source.mpr hq.2
  have h := ((Trivialization.contMDiffOn_iff hmaps).mp (hσ.mono inter_subset_left)).2.continuousOn
  have hrepr : Continuous (fun v : E [⋀^Fin m]→L[ℝ] ℝ => (fibreBasis m E).repr v i) :=
    ((fibreBasis m E).coord i).continuous_of_finiteDimensional
  have h3 := hrepr.comp_continuousOn h
  exact h3

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] in
/-- The slice of a function of `((s, (p, a)), x)` at fixed `(p, a)` stays in the column domain. -/
theorem contMDiffOn_slice {V : Set M} {e : M → M → ℝ} {p : M} (hp : p ∈ V)
    (a : E [⋀^Fin m]→L[ℝ] ℝ)
    {σ : ℝ × (M × (E [⋀^Fin m]→L[ℝ] ℝ)) → ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ}
    (hσ : ContMDiffOn ((𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ))).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : (ℝ × (M × (E [⋀^Fin m]→L[ℝ] ℝ))) × M => (⟨z.2, σ z.1 z.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
      (colDom e V)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun q : ℝ × M => (⟨q.2, σ (q.1, (p, a)) q.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
      (Ioi 0 ×ˢ univ) := by
  have hι : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))
      ((𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ))).prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => ((q.1, (p, a)), q.2)) :=
    (contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd
  exact hσ.comp hι.contMDiffOn (fun q hq => ⟨hp, Or.inl hq.1⟩)

/-- **Time-derivative identity for the weak solution against the column.** For a fixed centre
`p ∈ V` and input `a`, if the limit functional kills the generator applied to the column at every
positive time, then `T(P₁) − T(P_ε) = ∫_ε^1 T(R_s) ds`. -/
theorem frameFunctional_colExt_sub (hn : (Module.finrank ℝ E : ℝ) = 4)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (K : ContMDiffSection 𝓘(ℝ, E) ((E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun x : M => (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ]
        TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ))
    {χ : M → ℝ} {e : M → M → ℝ}
    {C : M → (E [⋀^Fin m]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ}
    (N : ℕ) (c : M) {K₀ : Set M} (hK₀ : IsCompact K₀)
    (hK₀b : K₀ ⊆ (formTriv (m := m) (E := E) c).baseSet)
    {f : Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ)) → M → ℝ}
    (hf : ∀ i, Integrable (f i) ((riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g).restrict K₀))
    {V : Set M} (hV : IsOpen V)
    (he : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (V ×ˢ univ))
    (hβ : ∀ j : ℕ, ContMDiffOn ((𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (⟨z.2, χ z.2 ^ 2 • C z.1.1 z.1.2 j z.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
      ((V ×ˢ (univ : Set (E [⋀^Fin m]→L[ℝ] ℝ))) ×ˢ (univ : Set M)))
    {p : M} (hp : p ∈ V) (a : E [⋀^Fin m]→L[ℝ] ℝ)
    (hweak : ∀ s, 0 < s → frameFunctional c f K₀ (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
      (formGen g K (colExt χ e C N s p a)) = 0)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    frameFunctional c f K₀ (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
        (colExt χ e C N 1 p a) -
      frameFunctional c f K₀ (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
        (colExt χ e C N ε p a) =
      ∫ s in ε..1, frameFunctional c f K₀ (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
        (resExt g K χ e C N s p a) := by
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ, E)) (M := M) g
  let μ := riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g
  have hfin : IsFiniteMeasure (μ.restrict K₀) :=
    isFiniteMeasure_restrict.mpr hK₀.measure_lt_top.ne
  let B0 : Set M := (formTriv (m := m) (E := E) c).baseSet
  -- joint smoothness of the slices
  have hcol : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun q : ℝ × M => (⟨q.2, colExt χ e C N q.1 p a q.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
      (Ioi 0 ×ˢ univ) :=
    contMDiffOn_slice (e := e) hp a
    (σ := fun w x => colExt χ e C N w.1 w.2.1 w.2.2 x) (contMDiffOn_colExt (χ := χ) (C := C) N he hβ)
  have hdcol : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun q : ℝ × M => (⟨q.2, dcolExt χ e C N q.1 p a q.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
      (Ioi 0 ×ˢ univ) :=
    contMDiffOn_slice (e := e) hp a
    (σ := fun w x => dcolExt χ e C N w.1 w.2.1 w.2.2 x) (contMDiffOn_dcolExt (χ := χ) (C := C) N he hβ)
  have hres : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun q : ℝ × M => (⟨q.2, resExt g K χ e C N q.1 p a q.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
      (Ioi 0 ×ˢ univ) :=
    contMDiffOn_slice (e := e) hp a
    (σ := fun w x => resExt g K χ e C N w.1 w.2.1 w.2.2 x) (contMDiffOn_resExt (g := g) (K := K) (χ := χ) (C := C) N hV he hβ)
  have hgen : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun q : ℝ × M => (⟨q.2, formGen g K (colExt χ e C N q.1 p a) q.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
      (Ioi 0 ×ˢ univ) :=
    contMDiffOn_formGen_param (g := g) (K := K) (IP := 𝓘(ℝ, ℝ)) (isOpen_Ioi.prod isOpen_univ)
      (σ := fun s x => colExt χ e C N s p a x) hcol
  have hsub : Icc ε 1 ×ˢ K₀ ⊆ (Ioi 0 ×ˢ univ) ∩ {q : ℝ × M | q.2 ∈ B0} :=
    fun q hq => ⟨⟨lt_of_lt_of_le hε hq.1.1, mem_univ _⟩, hK₀b hq.2⟩
  have hcpt : IsCompact (Icc ε 1 ×ˢ K₀) := isCompact_Icc.prod hK₀
  -- bounds and measurability on the compact time-space window
  have hwin : ∀ {σ : ℝ → ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ},
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
        (fun q : ℝ × M => (⟨q.2, σ q.1 q.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
          (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ))) (Ioi 0 ×ˢ univ) →
      ∀ i, (∃ B : ℝ, ∀ q ∈ Icc ε 1 ×ˢ K₀, ‖crd c i (σ q.1 q.2)‖ ≤ B) ∧
        ContinuousOn (fun q : ℝ × M => crd c i (σ q.1 q.2)) (Icc ε 1 ×ˢ K₀) := by
    intro σ hσ i
    have h := (continuousOn_crd_family c hσ i).mono hsub
    exact ⟨hcpt.exists_bound_of_continuousOn h, h⟩
  -- the time integrals over the window, as functions of `x`
  have hGm : ∀ {σ : ℝ → ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ},
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
        (fun q : ℝ × M => (⟨q.2, σ q.1 q.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
          (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ))) (Ioi 0 ×ˢ univ) →
      ∀ i, AEStronglyMeasurable (fun q : M × ℝ => crd c i (σ q.2 q.1))
          ((μ.restrict K₀).prod (volume.restrict (Ioc ε 1))) ∧
        ∃ B : ℝ, ∀ᵐ q ∂((μ.restrict K₀).prod (volume.restrict (Ioc ε 1))),
          ‖crd c i (σ q.2 q.1)‖ ≤ B := by
    intro σ hσ i
    obtain ⟨⟨B, hB⟩, hcont⟩ := hwin hσ i
    have hcont'' := hcont.comp continuous_swap.continuousOn
      (fun q (hq : q ∈ K₀ ×ˢ Icc ε 1) => (⟨hq.2, hq.1⟩ : q.swap ∈ Icc ε 1 ×ˢ K₀))
    have hcont' : ContinuousOn (fun q : M × ℝ => crd c i (σ q.2 q.1)) (K₀ ×ˢ Icc ε 1) := hcont''
    rw [Measure.prod_restrict]
    refine ⟨(hcont'.mono (prod_mono subset_rfl Ioc_subset_Icc_self)).aestronglyMeasurable
      (hK₀.measurableSet.prod measurableSet_Ioc), B, ?_⟩
    filter_upwards [ae_restrict_mem (hK₀.measurableSet.prod measurableSet_Ioc)] with q hq
    exact hB (q.2, q.1) ⟨Ioc_subset_Icc_self hq.2, hq.1⟩
  have hxm : ∀ {σ : ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ} {B : ℝ} (i),
      ContinuousOn (fun x => crd c i (σ x)) K₀ → (∀ x ∈ K₀, ‖crd c i (σ x)‖ ≤ B) → ∀ j,
      Integrable (fun x => crd c i (σ x) * f j x) (μ.restrict K₀) := by
    intro σ B i hσ hB j
    refine (hf j).bdd_mul (c := B) (hσ.aestronglyMeasurable hK₀.measurableSet) ?_
    filter_upwards [ae_restrict_mem hK₀.measurableSet] with x hx
    exact hB x hx
  -- coordinates at fixed times
  have hslice : ∀ {σ : ℝ → ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ},
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
        (fun q : ℝ × M => (⟨q.2, σ q.1 q.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
          (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ))) (Ioi 0 ×ˢ univ) →
      ∀ s ∈ Icc ε 1, ∀ i, ∀ j, Integrable (fun x => crd c i (σ s x) * f j x) (μ.restrict K₀) := by
    intro σ hσ s hs i j
    obtain ⟨⟨B, hB⟩, hcont⟩ := hwin hσ i
    have hcs' := hcont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x (hx : x ∈ K₀) => (⟨hs, hx⟩ : (s, x) ∈ Icc ε 1 ×ˢ K₀))
    have hcs : ContinuousOn (fun x => crd c i (σ s x)) K₀ := hcs'
    exact hxm i hcs (fun x hx => hB (s, x) ⟨hs, hx⟩) j
  have hε1' : ε ∈ Icc ε 1 := ⟨le_rfl, hε1⟩
  have h11 : (1 : ℝ) ∈ Icc ε 1 := ⟨hε1, le_rfl⟩
  -- the fundamental theorem of calculus at each point of `K₀`
  have hftc : ∀ i, ∀ x ∈ K₀, crd c i (colExt χ e C N 1 p a x) - crd c i (colExt χ e C N ε p a x) =
      ∫ s in ε..1, crd c i (dcolExt χ e C N s p a x) := by
    intro i x hx
    obtain ⟨-, hcont⟩ := hwin (σ := fun s x => dcolExt χ e C N s p a x) hdcol i
    have hcs : ContinuousOn (fun s => crd c i (dcolExt χ e C N s p a x)) (uIcc ε 1) := by
      rw [uIcc_of_le hε1]
      have h' := hcont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun s (hs : s ∈ Icc ε 1) => (⟨hs, hx⟩ : (s, x) ∈ Icc ε 1 ×ˢ K₀))
      exact h'
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r => crd c i (colExt χ e C N r p a x)) (fun s hs => ?_)
      hcs.intervalIntegrable).symm
    rw [uIcc_of_le hε1] at hs
    exact hasDerivAt_crd_colExt hn χ e C N c (hK₀b hx) (lt_of_lt_of_le hε hs.1) p a i
  -- assemble
  have hdecomp : ∀ s ∈ uIcc ε 1, ∑ i, ∫ x in K₀, crd c i (dcolExt χ e C N s p a x) * f i x ∂μ =
      frameFunctional c f K₀ μ (resExt g K χ e C N s p a) := by
    intro s hs
    rw [uIcc_of_le hε1] at hs
    have h0 := hweak s (lt_of_lt_of_le hε hs.1)
    rw [← add_zero (frameFunctional c f K₀ μ (resExt g K χ e C N s p a)), ← h0, frameFunctional,
      frameFunctional, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← integral_add (hslice (σ := fun s x => resExt g K χ e C N s p a x) hres s hs i i)
      (hslice (σ := fun s x => formGen g K (colExt χ e C N s p a) x) hgen s hs i i)]
    refine setIntegral_congr_fun hK₀.measurableSet (fun x hx => ?_)
    have hd : dcolExt χ e C N s p a x = resExt g K χ e C N s p a x +
        formGen g K (colExt χ e C N s p a) x := by
      rw [resExt, sub_add_cancel]
    rw [hd, crd_add c i (hK₀b hx), add_mul]
  have hint_i : ∀ i, IntervalIntegrable
      (fun s => ∫ x in K₀, crd c i (dcolExt χ e C N s p a x) * f i x ∂μ) volume ε 1 := by
    intro i
    obtain ⟨hm, B, hB⟩ := hGm (σ := fun s x => dcolExt χ e C N s p a x) hdcol i
    exact intervalIntegrable_integral_mul (hf i) hε1 hm hB
  calc frameFunctional c f K₀ μ (colExt χ e C N 1 p a) - frameFunctional c f K₀ μ (colExt χ e C N ε p a)
      = ∑ i, ∫ x in K₀, (∫ s in ε..1, crd c i (dcolExt χ e C N s p a x)) * f i x ∂μ := by
        rw [frameFunctional, frameFunctional, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← integral_sub (hslice (σ := fun s x => colExt χ e C N s p a x) hcol 1 h11 i i)
          (hslice (σ := fun s x => colExt χ e C N s p a x) hcol ε hε1' i i)]
        refine setIntegral_congr_fun hK₀.measurableSet (fun x hx => ?_)
        rw [← sub_mul, hftc i x hx]
    _ = ∑ i, ∫ s in ε..1, ∫ x in K₀, crd c i (dcolExt χ e C N s p a x) * f i x ∂μ := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        obtain ⟨hm, B, hB⟩ := hGm (σ := fun s x => dcolExt χ e C N s p a x) hdcol i
        exact integral_intervalIntegral_mul_swap (hf i) hε1 hm hB
    _ = ∫ s in ε..1, ∑ i, ∫ x in K₀, crd c i (dcolExt χ e C N s p a x) * f i x ∂μ :=
        (intervalIntegral.integral_finsetSum (fun i _ => hint_i i)).symm
    _ = ∫ s in ε..1, frameFunctional c f K₀ μ (resExt g K χ e C N s p a) :=
        intervalIntegral.integral_congr hdecomp

/-- **The time-integrated residual against the weak solution.** If the residual of the column at
centre `p` is bounded on `(0, 1] × K₀`, then `s ↦ T(R_s)` is integrable and bounded on `(0, 1]`, and
its integral is the limit functional of `qCoord` (in frame coordinates). -/
theorem integral_frameFunctional_resExt
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (K : ContMDiffSection 𝓘(ℝ, E) ((E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun x : M => (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ]
        TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ))
    {χ : M → ℝ} {e : M → M → ℝ}
    {C : M → (E [⋀^Fin m]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ}
    (N : ℕ) (c : M) {K₀ : Set M} (hK₀ : IsCompact K₀)
    (hK₀b : K₀ ⊆ (formTriv (m := m) (E := E) c).baseSet)
    {f : Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ)) → M → ℝ}
    (hf : ∀ i, Integrable (f i) ((riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g).restrict K₀))
    {V : Set M} (hV : IsOpen V)
    (he : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (V ×ˢ univ))
    (hβ : ∀ j : ℕ, ContMDiffOn ((𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (⟨z.2, χ z.2 ^ 2 • C z.1.1 z.1.2 j z.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
      ((V ×ˢ (univ : Set (E [⋀^Fin m]→L[ℝ] ℝ))) ×ˢ (univ : Set M)))
    {p : M} (hp : p ∈ V) (a : E [⋀^Fin m]→L[ℝ] ℝ) {A : ℝ}
    (hA : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x ∈ K₀, metricExteriorInnerAt g x (resExt g K χ e C N s p a x)
      (resExt g K χ e C N s p a x) ≤ A) :
    IntervalIntegrable (fun s => frameFunctional c f K₀
        (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) (resExt g K χ e C N s p a)) volume 0 1 ∧
      (∃ B : ℝ, ∀ s ∈ Ioc (0 : ℝ) 1, |frameFunctional c f K₀
        (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) (resExt g K χ e C N s p a)| ≤ B) ∧
      ∫ s in (0 : ℝ)..1, frameFunctional c f K₀
          (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) (resExt g K χ e C N s p a) =
        ∑ i, ∫ x in K₀, (fibreBasis m E).repr (qCoord g K χ e C N c ((p, a), x)) i * f i x
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g := by
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ, E)) (M := M) g
  let μ := riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g
  have hfin : IsFiniteMeasure (μ.restrict K₀) :=
    isFiniteMeasure_restrict.mpr hK₀.measure_lt_top.ne
  let B0 : Set M := (formTriv (m := m) (E := E) c).baseSet
  obtain ⟨Cc, hCc0, hCc, -⟩ := exists_frame_comparability (m := m) g c hK₀ hK₀b
  have hres : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun q : ℝ × M => (⟨q.2, resExt g K χ e C N q.1 p a q.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
      (Ioi 0 ×ˢ univ) :=
    contMDiffOn_slice (e := e) hp a
      (σ := fun w x => resExt g K χ e C N w.1 w.2.1 w.2.2 x)
      (contMDiffOn_resExt (g := g) (K := K) (χ := χ) (C := C) N hV he hβ)
  have hA0 : 0 ≤ max A 0 := le_max_right _ _
  let Bc : ℝ := Cc * Real.sqrt (max A 0)
  have hcrdB : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x ∈ K₀, ∀ i,
      ‖crd c i (resExt g K χ e C N s p a x)‖ ≤ Bc := by
    intro s hs x hx i
    rw [Real.norm_eq_abs]
    refine (hCc x hx _ i).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hCc0)
    exact (hA s hs x hx).trans (le_max_left _ _)
  have hGm : ∀ i, AEStronglyMeasurable (fun q : M × ℝ => crd c i (resExt g K χ e C N q.2 p a q.1))
      ((μ.restrict K₀).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    intro i
    have h := continuousOn_crd_family c (σ := fun s x => resExt g K χ e C N s p a x) hres i
    have h2 := h.comp continuous_swap.continuousOn
      (fun q (hq : q ∈ K₀ ×ˢ Ioc (0 : ℝ) 1) =>
        (⟨⟨hq.2.1, mem_univ _⟩, hK₀b hq.1⟩ : q.swap ∈ (Ioi 0 ×ˢ univ) ∩ {q | q.2 ∈ B0}))
    have h3 : ContinuousOn (fun q : M × ℝ => crd c i (resExt g K χ e C N q.2 p a q.1))
        (K₀ ×ˢ Ioc (0 : ℝ) 1) := h2
    rw [Measure.prod_restrict]
    exact h3.aestronglyMeasurable (hK₀.measurableSet.prod measurableSet_Ioc)
  have hGB : ∀ i, ∀ᵐ q ∂((μ.restrict K₀).prod (volume.restrict (Ioc (0 : ℝ) 1))),
      ‖crd c i (resExt g K χ e C N q.2 p a q.1)‖ ≤ Bc := by
    intro i
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (hK₀.measurableSet.prod measurableSet_Ioc)] with q hq
    exact hcrdB q.2 hq.2 q.1 hq.1 i
  have hii : ∀ i, IntervalIntegrable
      (fun s => ∫ x in K₀, crd c i (resExt g K χ e C N s p a x) * f i x ∂μ) volume 0 1 :=
    fun i => intervalIntegrable_integral_mul (hf i) zero_le_one (hGm i) (hGB i)
  refine ⟨?_, ?_, ?_⟩
  · have h := IntervalIntegrable.sum (Finset.univ) (fun i _ => hii i)
    refine h.congr (fun s _ => ?_)
    simp only [Finset.sum_apply, frameFunctional]
    rfl
  · refine ⟨∑ i, Bc * ∫ x in K₀, |f i x| ∂μ, fun s hs => ?_⟩
    rw [frameFunctional]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    refine (abs_integral_le_integral_abs).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall (fun x => abs_nonneg _))
      ((hf i).abs.const_mul _) ?_
    filter_upwards [ae_restrict_mem hK₀.measurableSet] with x hx
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((le_of_eq (Real.norm_eq_abs _).symm).trans
      (hcrdB s hs x hx i)) (abs_nonneg _)
  · -- the coordinates of `qCoord` are the time integrals of the coordinates
    have hq : ∀ x ∈ K₀, ∀ i, (fibreBasis m E).repr (qCoord g K χ e C N c ((p, a), x)) i =
        ∫ s in (0 : ℝ)..1, crd c i (resExt g K χ e C N s p a x) := by
      intro x hx i
      rw [intervalIntegral.integral_of_le zero_le_one, qCoord]
      have hcont : ContinuousOn (fun s => (formTriv (m := m) (E := E) c
          ⟨x, resExt g K χ e C N s p a x⟩).2) (Ioi 0) := by
        have hmaps : MapsTo (fun q : ℝ × M => (⟨q.2, resExt g K χ e C N q.1 p a q.2⟩ :
            TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
            ((Ioi 0 ×ˢ univ) ∩ {q | q.2 ∈ B0}) (formTriv (m := m) (E := E) c).source :=
          fun q hq => (formTriv (m := m) (E := E) c).mem_source.mpr hq.2
        have h := ((Trivialization.contMDiffOn_iff hmaps).mp
          (hres.mono inter_subset_left)).2.continuousOn
        have h2 := h.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun s (hs : s ∈ Ioi (0 : ℝ)) =>
            (⟨⟨hs, mem_univ _⟩, hK₀b hx⟩ : (s, x) ∈ (Ioi 0 ×ˢ univ) ∩ {q : ℝ × M | q.2 ∈ B0}))
        exact h2
      have hbnd : ∀ s ∈ Ioc (0 : ℝ) 1, ‖(formTriv (m := m) (E := E) c
          ⟨x, resExt g K χ e C N s p a x⟩).2‖ ≤
          ∑ j, Bc * ‖fibreBasis m E j‖ := by
        intro s hs
        set v := (formTriv (m := m) (E := E) c ⟨x, resExt g K χ e C N s p a x⟩).2
        rw [← (fibreBasis m E).sum_repr v]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hcrdB s hs x hx j) (norm_nonneg _)
      have hint : Integrable (fun s => (formTriv (m := m) (E := E) c
          ⟨x, resExt g K χ e C N s p a x⟩).2) (volume.restrict (Ioc (0 : ℝ) 1)) := by
        have hfin' : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
          isFiniteMeasure_restrict.mpr (by simp)
        refine Integrable.of_bound ((hcont.mono (fun s hs => hs.1)).aestronglyMeasurable
          measurableSet_Ioc) (∑ j, Bc * ‖fibreBasis m E j‖) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact hbnd s hs
      let L : (E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] ℝ := ((fibreBasis m E).coord i).toContinuousLinearMap
      have h := L.integral_comp_comm hint
      simp only [L, LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply] at h
      rw [← h]
      rfl
    calc ∫ s in (0 : ℝ)..1, frameFunctional c f K₀ μ (resExt g K χ e C N s p a)
        = ∑ i, ∫ s in (0 : ℝ)..1, ∫ x in K₀, crd c i (resExt g K χ e C N s p a x) * f i x ∂μ := by
          rw [← intervalIntegral.integral_finsetSum (fun i _ => hii i)]
          rfl
      _ = ∑ i, ∫ x in K₀, (∫ s in (0 : ℝ)..1, crd c i (resExt g K χ e C N s p a x)) * f i x ∂μ := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          exact (integral_intervalIntegral_mul_swap (hf i) zero_le_one (hGm i) (hGB i)).symm
      _ = _ := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          refine setIntegral_congr_fun hK₀.measurableSet (fun x hx => ?_)
          rw [hq x hx i]

/-- **The column against the weak solution converges as `s → 0⁺`.** -/
theorem tendsto_frameFunctional_colExt (hn : (Module.finrank ℝ E : ℝ) = 4)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (K : ContMDiffSection 𝓘(ℝ, E) ((E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun x : M => (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ]
        TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ))
    {χ : M → ℝ} {e : M → M → ℝ}
    {C : M → (E [⋀^Fin m]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ}
    (N : ℕ) (c : M) {K₀ : Set M} (hK₀ : IsCompact K₀)
    (hK₀b : K₀ ⊆ (formTriv (m := m) (E := E) c).baseSet)
    {f : Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ)) → M → ℝ}
    (hf : ∀ i, Integrable (f i) ((riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g).restrict K₀))
    {V : Set M} (hV : IsOpen V)
    (he : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (V ×ˢ univ))
    (hβ : ∀ j : ℕ, ContMDiffOn ((𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (⟨z.2, χ z.2 ^ 2 • C z.1.1 z.1.2 j z.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
      ((V ×ˢ (univ : Set (E [⋀^Fin m]→L[ℝ] ℝ))) ×ˢ (univ : Set M)))
    {p : M} (hp : p ∈ V) (a : E [⋀^Fin m]→L[ℝ] ℝ)
    (hweak : ∀ s, 0 < s → frameFunctional c f K₀ (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
      (formGen g K (colExt χ e C N s p a)) = 0)
    {A : ℝ} (hA : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x ∈ K₀, metricExteriorInnerAt g x
      (resExt g K χ e C N s p a x) (resExt g K χ e C N s p a x) ≤ A) :
    Tendsto (fun s => frameFunctional c f K₀ (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
        (colExt χ e C N s p a)) (𝓝[>] 0)
      (𝓝 (frameFunctional c f K₀ (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
          (colExt χ e C N 1 p a) -
        ∑ i, ∫ x in K₀, (fibreBasis m E).repr (qCoord g K χ e C N c ((p, a), x)) i * f i x
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)) := by
  obtain ⟨hii, ⟨B, hB⟩, hint⟩ := integral_frameFunctional_resExt g K N c hK₀ hK₀b hf hV he hβ hp a hA
  rw [← hint]
  have heq : ∀ s ∈ Ioc (0 : ℝ) 1, frameFunctional c f K₀
      (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) (colExt χ e C N s p a) =
      frameFunctional c f K₀ (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
        (colExt χ e C N 1 p a) -
        (∫ r in (0 : ℝ)..1, frameFunctional c f K₀
          (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) (resExt g K χ e C N r p a)) +
        ∫ r in (0 : ℝ)..s, frameFunctional c f K₀
          (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) (resExt g K χ e C N r p a) := by
    intro s hs
    have h := frameFunctional_colExt_sub hn g K N c hK₀ hK₀b hf hV he hβ hp a hweak hs.1 hs.2
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hii.mono_set (by rw [uIcc_of_le hs.1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hs.2))
      (hii.mono_set (by rw [uIcc_of_le hs.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hs.1.le le_rfl))
    linarith
  have hc : Tendsto (fun s : ℝ => max B 0 * |s|) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun s : ℝ => max B 0 * |s|) (𝓝 0) (𝓝 (max B 0 * |(0 : ℝ)|)) :=
      (continuous_const.mul continuous_abs).tendsto 0
    rw [abs_zero, mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hsmall : Tendsto (fun s => ∫ r in (0 : ℝ)..s, frameFunctional c f K₀
      (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) (resExt g K χ e C N r p a))
      (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall (fun s => norm_nonneg _)) ?_ hc
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
    rw [sub_zero]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s) (C := max B 0)
      (f := fun r => frameFunctional c f K₀
        (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) (resExt g K χ e C N r p a))
      (fun r hr => by
        rw [uIoc_of_le hs.1.le] at hr
        exact (le_of_eq (Real.norm_eq_abs _)).trans ((hB r ⟨hr.1, hr.2.trans hs.2.le⟩).trans
          (le_max_left _ _)))
    rw [sub_zero] at h
    exact h
  have hlim := (tendsto_const_nhds (x := frameFunctional c f K₀
      (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) (colExt χ e C N 1 p a) -
      ∫ r in (0 : ℝ)..1, frameFunctional c f K₀
        (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) (resExt g K χ e C N r p a))).add hsmall
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
  exact (heq s ⟨hs.1, hs.2.le⟩).symm

end ColumnFTC

end EllReg

end IndexTheory
