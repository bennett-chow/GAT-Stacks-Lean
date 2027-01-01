import RicciFlow.VolumeDichotomy.ScalarDuhamel
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Monotone Dirichlet density exhaustion and positive-source comparison.
The finite-domain kernel is represented by its nonnegative density relative to
the prescribed kernel. Monotonicity and supremum one express convergence of the
measures; compact spatial support is retained in the geometric realization.
No global integrability or global comparison inequality is an input.
-/
noncomputable section
open Set MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology
namespace RicciFlow.VolumeDichotomy

section MeasureSpace
variable {X : Type*} [MeasurableSpace X]

/-- Monotone convergence of weighted nonnegative initial/source terms. -/
theorem positiveSource_lintegral_of_density_exhaustion
    (μ₀ : Measure X) (κ : Kernel ℝ X) [IsSFiniteKernel κ] (τ : Measure ℝ)
    (u : X → ℝ≥0∞) (q : ℝ → X → ℝ≥0∞)
    (hu : Measurable u) (hq : Measurable (Function.uncurry q))
    (a : ℕ → X → ℝ≥0∞) (w : ℕ → ℝ → X → ℝ≥0∞)
    (ha : ∀ n, Measurable (a n)) (hw : ∀ n, Measurable (Function.uncurry (w n)))
    (ham : Monotone a) (hwm : ∀ t, Monotone (fun n => w n t))
    (hasup : ∀ y, ⨆ n, a n y = 1) (hwsup : ∀ t y, ⨆ n, w n t y = 1)
    (C : ℝ≥0∞)
    (hfinite : ∀ n, (∫⁻ y, a n y * u y ∂μ₀) +
      (∫⁻ t, ∫⁻ y, w n t y * q t y ∂κ t ∂τ) ≤ C) :
    (∫⁻ y, u y ∂μ₀) + (∫⁻ t, ∫⁻ y, q t y ∂κ t ∂τ) ≤ C := by
  have hmonoU : Monotone (fun n => fun y => a n y * u y) :=
    fun i j hij y => mul_le_mul_of_nonneg_right (ham hij y) zero_le
  have hmonoQ (t : ℝ) : Monotone (fun n => fun y => w n t y * q t y) :=
    fun i j hij y => mul_le_mul_of_nonneg_right (hwm t hij y) zero_le
  have hU : (∫⁻ y, u y ∂μ₀) = ⨆ n, ∫⁻ y, a n y * u y ∂μ₀ := by
    calc
      _ = ∫⁻ y, ⨆ n, a n y * u y ∂μ₀ := by
        congr 1
        funext y
        rw [← ENNReal.iSup_mul, hasup, one_mul]
      _ = _ := lintegral_iSup (fun n => (ha n).mul hu) hmonoU
  have hQ (t : ℝ) : (∫⁻ y, q t y ∂κ t) = ⨆ n, ∫⁻ y, w n t y * q t y ∂κ t := by
    calc
      _ = ∫⁻ y, ⨆ n, w n t y * q t y ∂κ t := by
        congr 1
        funext y
        rw [← ENNReal.iSup_mul, hwsup, one_mul]
      _ = _ := lintegral_iSup
        (fun n => ((hw n).of_uncurry_left).mul hq.of_uncurry_left) (hmonoQ t)
  have hmeas (n : ℕ) : Measurable (fun t => ∫⁻ y, w n t y * q t y ∂κ t) :=
    ((hw n).mul hq).lintegral_kernel_prod_right
  have hm : Monotone (fun n => fun t => ∫⁻ y, w n t y * q t y ∂κ t) :=
    fun i j hij t => lintegral_mono (hmonoQ t hij)
  have hQt : (∫⁻ t, ∫⁻ y, q t y ∂κ t ∂τ) =
      ⨆ n, ∫⁻ t, ∫⁻ y, w n t y * q t y ∂κ t ∂τ := by
    simp_rw [hQ]
    exact lintegral_iSup hmeas hm
  rw [hU, hQt, ENNReal.iSup_add_iSup_of_monotone
    (fun i j hij => lintegral_mono (hmonoU hij))
    (fun i j hij => lintegral_mono (hm hij))]
  exact iSup_le hfinite

/-- Finite total nonnegative mass gives all Bochner integrability obligations,
including spatial source integrability at almost every time. -/
theorem positiveSource_integrable_of_lintegral_bound
    (μ₀ : Measure X) (κ : Kernel ℝ X) [IsSFiniteKernel κ] (τ : Measure ℝ)
    (u : X → ℝ) (q : ℝ → X → ℝ)
    (hu : Measurable u) (hq : Measurable (Function.uncurry q))
    (hu0 : ∀ y, 0 ≤ u y) (hq0 : ∀ t y, 0 ≤ q t y) (C : ℝ) (hC : 0 ≤ C)
    (hbound : (∫⁻ y, ENNReal.ofReal (u y) ∂μ₀) +
      (∫⁻ t, ∫⁻ y, ENNReal.ofReal (q t y) ∂κ t ∂τ) ≤ ENNReal.ofReal C) :
    Integrable u μ₀ ∧ (∀ᵐ t ∂τ, Integrable (q t) (κ t)) ∧
      Integrable (fun t => ∫ y, q t y ∂κ t) τ ∧
      (∫ y, u y ∂μ₀) + (∫ t, ∫ y, q t y ∂κ t ∂τ) ≤ C := by
  have hUfin : (∫⁻ y, ENNReal.ofReal (u y) ∂μ₀) < ⊤ :=
    lt_of_le_of_lt (le_add_right le_rfl |>.trans hbound) ENNReal.ofReal_lt_top
  have hQfin : (∫⁻ t, ∫⁻ y, ENNReal.ofReal (q t y) ∂κ t ∂τ) < ⊤ :=
    lt_of_le_of_lt (le_add_left le_rfl |>.trans hbound) ENNReal.ofReal_lt_top
  have huI : Integrable u μ₀ := ⟨hu.stronglyMeasurable.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hu0)).2 hUfin⟩
  have hqe : Measurable (fun t => ∫⁻ y, ENNReal.ofReal (q t y) ∂κ t) :=
    hq.ennreal_ofReal.lintegral_kernel_prod_right
  have hqae : ∀ᵐ t ∂τ, Integrable (q t) (κ t) := by
    filter_upwards [ae_lt_top hqe hQfin.ne] with t ht
    exact ⟨hq.of_uncurry_left.stronglyMeasurable.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (hq0 t))).2 ht⟩
  have hexpect : ∀ᵐ t ∂τ, ENNReal.ofReal (∫ y, q t y ∂κ t) =
      ∫⁻ y, ENNReal.ofReal (q t y) ∂κ t := by
    filter_upwards [hqae] with t ht
    exact ofReal_integral_eq_lintegral_ofReal ht (Eventually.of_forall (hq0 t))
  have hexpect0 (t : ℝ) : 0 ≤ ∫ y, q t y ∂κ t := integral_nonneg (hq0 t)
  have htime : Integrable (fun t => ∫ y, q t y ∂κ t) τ :=
    ⟨hq.stronglyMeasurable.integral_kernel_prod_right.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hexpect0)).2 (by
        rwa [lintegral_congr_ae hexpect])⟩
  refine ⟨huI, hqae, htime, ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff hC).mp
  rw [ENNReal.ofReal_add (integral_nonneg hu0) (integral_nonneg hexpect0),
    ofReal_integral_eq_lintegral_ofReal huI (Eventually.of_forall hu0),
    ofReal_integral_eq_lintegral_ofReal htime (Eventually.of_forall hexpect0),
    lintegral_congr_ae hexpect]
  exact hbound

end MeasureSpace

open DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff
section Canonical
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A concrete Dirichlet-kernel realization, including finite spatial scope.
The associated truncated measure is `(κ x t).withDensity (weight x n t)`.
The compact domain may depend on the exhaustion index, and the pole time zero
is included. Constructing these kernel densities remains a separate PDE input. -/
structure DirichletDensityExhaustion (μ : M → ℝ → Measure M) where
  kernel : M → Kernel ℝ M
  sfinite : ∀ x, IsSFiniteKernel (kernel x)
  kernel_eq : ∀ x t, t ≤ 0 → kernel x t = μ x t
  weight : M → ℕ → ℝ → M → ℝ≥0∞
  measurable : ∀ x n, Measurable (Function.uncurry (weight x n))
  monotone : ∀ x t, Monotone (fun n => weight x n t)
  supremum : ∀ x t y, ⨆ n, weight x n t y = 1
  domain : ℕ → Set M
  compact : ∀ n, IsCompact (domain n)
  support : ∀ x n t y, t ≤ 0 → y ∉ domain n → weight x n t y = 0

def DirichletDensityExhaustion.truncatedMeasure {μ : M → ℝ → Measure M}
    (e : DirichletDensityExhaustion μ) (x : M) (n : ℕ) (t : ℝ) : Measure M :=
  (e.kernel x t).withDensity (e.weight x n t)

omit [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] in
/-- The weighted comparison terms are exactly integrals against the truncated
kernel measures, rather than integrals against an unrelated test quantity. -/
theorem DirichletDensityExhaustion.lintegral_truncatedMeasure
    {μ : M → ℝ → Measure M} (e : DirichletDensityExhaustion μ)
    (x : M) (n : ℕ) (t : ℝ) (ht : t ≤ 0)
    (F : M → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ y, F y ∂e.truncatedMeasure x n t) =
      ∫⁻ y, e.weight x n t y * F y ∂μ x t := by
  dsimp only [DirichletDensityExhaustion.truncatedMeasure]
  rw [e.kernel_eq x t ht]
  exact lintegral_withDensity_eq_lintegral_mul _ (e.measurable x n).of_uncurry_left hF

omit [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] in
theorem DirichletDensityExhaustion.truncatedMeasure_monotone
    {μ : M → ℝ → Measure M} (e : DirichletDensityExhaustion μ) (x : M) (t : ℝ) :
    Monotone (fun n => e.truncatedMeasure x n t) := by
  intro i j hij
  exact withDensity_mono (Eventually.of_forall (e.monotone x t hij))

/-- Finite-domain source comparison only. All integrands are nonnegative and
the densities vanish off the compact domains in the realization. -/
def FiniteDirichletSourceComparisonStatement
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (μ : M → ℝ → Measure M)
    (e : DirichletDensityExhaustion μ) : Prop :=
  ∀ (x : M) (s : ℝ), s < 0 → ∀ U Q : ℝ → M → ℝ,
    ContinuousOn (Function.uncurry U) (Icc s 0 ×ˢ (univ : Set M)) →
    ContinuousOn (Function.uncurry Q) (Icc s 0 ×ˢ (univ : Set M)) →
    (∀ t ∈ Icc s 0, ContMDiff I 𝓘(ℝ) ∞ (U t)) →
    (∀ t ∈ Icc s 0, ∀ y : M, 0 ≤ U t y) →
    (∀ t ∈ Icc s 0, ∀ y : M, 0 ≤ Q t y) →
    (∀ t ∈ Icc s 0, ∀ y : M, ∃ d : ℝ,
      HasDerivWithinAt (fun v => U v y) d (Icc s 0) t ∧
      laplacian (LeviCivita (scalarCanonicalMetric hn t))
        (scalarCanonicalMetric hn t) (U t) y + Q t y ≤ d) →
    ∀ n : ℕ, (∫⁻ y, e.weight x n s y * ENNReal.ofReal (U s y) ∂μ x s) +
      (∫⁻ t in Icc s 0, ∫⁻ y, e.weight x n t y * ENNReal.ofReal (Q t y) ∂μ x t) ≤
        ENNReal.ofReal (U 0 x)

/-- Monotone Dirichlet exhaustion supplies every integrability obligation and
the global positive-source comparison. No global comparison is assumed. -/
theorem positiveSourceComparison_of_dirichletDensityExhaustion
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (μ : M → ℝ → Measure M)
    (e : DirichletDensityExhaustion μ)
    (hfinite : FiniteDirichletSourceComparisonStatement hn μ e) :
    PositiveSourceDuhamelComparisonStatement hn μ := by
  classical
  intro x s hs U Q hU hQ hspace hU0 hQ0 hpde
  let : IsSFiniteKernel (e.kernel x) := e.sfinite x
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let W : Set (ℝ × M) := Icc s 0 ×ˢ (univ : Set M)
  let q : ℝ → M → ℝ := fun t y => if t ∈ Icc s 0 then Q t y else 0
  have hqeq : ∀ t ∈ Icc s 0, q t = Q t := by
    intro t ht; funext y; simp only [q, ite_eq_left ht]
  have hqmeas : Measurable (Function.uncurry q) := by
    have hh := hQ.measurable_piecewise (continuousOn_const (c := (0 : ℝ)))
      (measurableSet_Icc.prod MeasurableSet.univ)
    have heq : Function.uncurry q = W.piecewise (Function.uncurry Q) (fun _ => 0) := by
      funext z
      simp only [q, W, Set.piecewise, Function.uncurry, Set.mem_prod, Set.mem_univ, and_true]
    rw [heq]
    exact hh
  have hqnonneg : ∀ t y, 0 ≤ q t y := by
    intro t y
    by_cases ht : t ∈ Icc s 0
    · rw [hqeq t ht]; exact hQ0 t ht y
    · simp only [q, ite_eq_right ht, le_refl]
  have hs0 : s ∈ Icc s 0 := ⟨le_rfl, hs.le⟩
  have humeas : Measurable (U s) := (hspace s hs0).continuous.measurable
  have htotal := positiveSource_lintegral_of_density_exhaustion (μ x s) (e.kernel x)
    (volume.restrict (Icc s 0)) (fun y => ENNReal.ofReal (U s y))
    (fun t y => ENNReal.ofReal (q t y)) humeas.ennreal_ofReal hqmeas.ennreal_ofReal
    (fun n => e.weight x n s) (e.weight x)
    (fun n => (e.measurable x n).of_uncurry_left) (e.measurable x)
    (e.monotone x s) (e.monotone x) (e.supremum x s) (e.supremum x)
    (ENNReal.ofReal (U 0 x)) (by
      intro n
      have hh := hfinite x s hs U Q hU hQ hspace hU0 hQ0 hpde n
      convert hh using 1
      congr 1
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [hqeq t ht, e.kernel_eq x t ht.2])
  have hresult := positiveSource_integrable_of_lintegral_bound (μ x s) (e.kernel x)
    (volume.restrict (Icc s 0)) (U s) q humeas hqmeas
    (hU0 s hs0) hqnonneg (U 0 x) (hU0 0 ⟨hs.le, le_rfl⟩ x) htotal
  have hae : ∀ᵐ t ∂(volume.restrict (Icc s 0)),
      (∫ y, q t y ∂e.kernel x t) = ∫ y, Q t y ∂μ x t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [hqeq t ht, e.kernel_eq x t ht.2]
  refine ⟨hresult.1, ?_, hresult.2.2.1.congr hae, ?_⟩
  · filter_upwards [hresult.2.1, ae_restrict_mem measurableSet_Icc] with t ht hwin
    rwa [hqeq t hwin, e.kernel_eq x t hwin.2] at ht
  · have hh := hresult.2.2.2
    rwa [integral_congr_ae hae] at hh

end Canonical
end RicciFlow.VolumeDichotomy
