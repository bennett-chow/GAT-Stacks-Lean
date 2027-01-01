/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitRowRadialSplitting
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity

/-! # Radial mass at a row shell point, closed over two local children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone`, the Claim (source lines 5776–5826): "by the local
`H_n`-concentration bounds of `ν_{x'∞; t}` … the bound holds for small `τ'` whenever
`q∞(x'∞) > r²`".

`RowShellRadialMassStatement` is proved here with `ℓ₀ = √a / 2`, over two named
children, both local statements at a shell point `z`:

* `RowShellParabolicRadialLowerStatement`: the row almost radial function is, on late
  rows, at least `q∞(z) - ε` on the chart image of a neighbourhood of `z` over a fixed
  backward time window `[t i - θ, t i]` (the source's local smooth convergence
  `q_i → q∞` on the regular part, with `∂_t q∞ = 0`);
* `RowShellKernelConcentrationStatement`: the conjugate kernel based at the row point
  `(chart i z, t i)` gives mass at least `1 - ε` to the chart image of any fixed
  neighbourhood of `z`, at all times in a fixed backward window, on late rows (the
  source's local `H_n`-concentration at a regular point).

The assembly (proved): the time-averaged integral of `q₊` is bounded below through the
genuine continuity of the moving conjugate integral on the row
(`continuousOn_conjugate_moving_integral`), the row's own joint smoothness of `q`
(`almostRadialPotential_contMDiffOn`) and a set-indicator bound. No higher-order slice
convergence from `SplitStaticLimit.metric_converges` is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open scoped Manifold ContDiff Topology ENNReal BigOperators
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The children -/

/-- **Local parabolic lower bound for the row almost radial function.** At a shell
point `z`, for every `ε > 0` there are a neighbourhood `U` of `z` and a backward window
`θ > 0` such that on late rows the row almost radial function is at least
`q∞(z) - ε` on `chart i '' U` at all times of `[t i - θ, t i]`. -/
def RowShellParabolicRadialLowerStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (_hrows : SplitStaticRows k A X δ y),
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ (t : ℕ → ℝ) (_hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2)
    (L : SplitStaticLimit k X y t) (a b R : ℝ), 0 < a →
  ∀ z ∈ L.shell a b R, ∀ ε > 0, ∃ U ∈ 𝓝 z, ∃ θ > 0, ∀ᶠ i in atTop,
    ∀ s ∈ Icc (t (L.subsequence i) - θ) (t (L.subsequence i)), ∀ x ∈ U,
      L.radialPotential z - ε ≤ almostRadialPotential
        (X (L.subsequence i)).data.S.base.metric (X (L.subsequence i)).kernel
        (X (L.subsequence i)).time 1 (X (L.subsequence i)).data.basepoint
        (y (L.subsequence i)) s (L.chart i x)

/-- **Local concentration of the row kernels at a shell point.** For a shell point `z`,
every neighbourhood `U` of `z` and every `ε > 0` there is a backward window `θ > 0`
such that on late rows the conjugate kernel based at `(chart i z, t i)` gives mass at
least `1 - ε` to `chart i '' U` at every time of `[t i - θ, t i)`. -/
def RowShellKernelConcentrationStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (_hrows : SplitStaticRows k A X δ y),
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ (t : ℕ → ℝ) (_hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2)
    (L : SplitStaticLimit k X y t) (a b R : ℝ), 0 < a →
  ∀ z ∈ L.shell a b R, ∀ U ∈ 𝓝 z, ∀ ε > 0, ∃ θ > 0, ∀ᶠ i in atTop,
    ∀ s ∈ Ico (t (L.subsequence i) - θ) (t (L.subsequence i)),
      ENNReal.ofReal (1 - ε) ≤ conjugateKernelMeasure
        (X (L.subsequence i)).data.S.base.metric (X (L.subsequence i)).kernel
        (t (L.subsequence i)) (L.chart i z) s (L.chart i '' U)

/-! ## The row averaging bound -/

/-- On one row, a lower bound `c ≥ 0` for the almost radial function on a set `S`, and
conjugate mass at least `m` of `S`, at all times of `[t - 2τ, t - τ]`, bound the
time-averaged conjugate integral of its positive part below by `c * m`. -/
theorem SplitStaticRows.averagedRadialMass_lower {k : ℕ} {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} (hrows : SplitStaticRows k A X δ y)
    {t : ℕ → ℝ} (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) (n : ℕ)
    (x₀ : (X n).data.M) (S : Set (X n).data.M) {τ c m : ℝ} (hτ : 0 < τ)
    (hτ1 : τ ≤ 1 / 2) (hc : 0 ≤ c)
    (hq : ∀ s ∈ Icc (t n - 2 * τ) (t n - τ), ∀ x ∈ S,
      c ≤ almostRadialPotential (X n).data.S.base.metric (X n).kernel (X n).time 1
        (X n).data.basepoint (y n) s x)
    (hν : ∀ s ∈ Icc (t n - 2 * τ) (t n - τ),
      ENNReal.ofReal m ≤ conjugateKernelMeasure (X n).data.S.base.metric (X n).kernel
        (t n) x₀ s S) :
    c * m ≤ τ⁻¹ * ∫ s in (t n - 2 * τ)..(t n - τ),
      ∫ x, max (almostRadialPotential (X n).data.S.base.metric (X n).kernel (X n).time 1
        (X n).data.basepoint (y n) s x) 0
      ∂conjugateKernelMeasure (X n).data.S.base.metric (X n).kernel (t n) x₀ s := by
  set g := (X n).data.S.base.metric
  set K := (X n).kernel
  set q := almostRadialPotential g K (X n).time 1 (X n).data.basepoint (y n)
  set J := Icc (t n - 2 * τ) (t n - τ) with hJdef
  have hks := hrows.kernelStart_lt_slice hage n
  have hks' := hrows.kernel_start n
  have hδ := hrows.tolerance_pos n
  have hδle := hrows.tolerance_le n
  have hinv : (4 : ℝ) ≤ (δ n)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hδ]
    linarith
  obtain ⟨hag1, hag2⟩ := hage n
  simp only [splittingStart, one_pow, mul_one] at hks'
  have hJks : J ⊆ Icc (X n).kernelStart (t n) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hJband : J ⊆ Icc (splittingStart (X n).time (δ n) 1) (splittingEnd (X n).time (δ n) 1) :=
    fun s hs => by
      simp only [splittingStart, splittingEnd, one_pow, mul_one]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hgT : MetricFamilyLocallySmoothOn g (X n).kernelStart (X n).time :=
    (X n).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular (hrows.regular n)
  have hgt : MetricFamilyLocallySmoothOn g (X n).kernelStart (t n) :=
    (X n).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular
      ((Icc_subset_Icc le_rfl (by linarith)).trans (hrows.regular n))
  have hK : IsEvolvingHeatKernel g (X n).kernelStart (t n) K :=
    (X n).isKernel.restrict hgT le_rfl hks (by linarith)
  have hqsmooth := almostRadialPotential_contMDiffOn (X n).isKernel le_rfl
    (U := J) (fun s hs => ⟨(hJks hs).1, by linarith [hs.2]⟩)
    (fun j => ((hrows.split n).smooth j).mono (prod_mono hJband Subset.rfl)) 1
    (X n).data.basepoint
  have hqc : ContinuousOn (Function.uncurry fun s x => max (q s x) 0) (J ×ˢ univ) :=
    continuous_max.comp_continuousOn (hqsmooth.continuousOn.prodMk continuousOn_const)
  have hF := hK.continuousOn_conjugate_moving_integral hgt hks le_rfl x₀ hJks
    (fun s x => max (q s x) 0) hqc
  have hpt : ∀ s ∈ J, c * m ≤ ∫ x, max (q s x) 0 ∂conjugateKernelMeasure g K (t n) x₀ s := by
    intro s hs
    have hsks := hJks hs
    have _ := hK.isProbabilityMeasure_conjugate hsks.1 hsks.2 le_rfl x₀
    set ν := conjugateKernelMeasure g K (t n) x₀ s
    have hqs : Continuous (fun x => q s x) :=
      hqsmooth.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        (fun x => ⟨hs, mem_univ x⟩)
    set S' := {x | c ≤ q s x} with hS'def
    have hS' : MeasurableSet S' := (isClosed_le continuous_const hqs).measurableSet
    have hSS' : S ⊆ S' := fun x hx => hq s hs x hx
    have hmS' : m ≤ ν.real S' := by
      rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top ν S')]
      exact (hν s hs).trans (measure_mono hSS')
    have hmax : Integrable (fun x => max (q s x) 0) ν :=
      (hqs.max continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hle : ∫ x, S'.indicator (fun _ => c) x ∂ν ≤ ∫ x, max (q s x) 0 ∂ν := by
      refine integral_mono ((integrable_const c).indicator hS') hmax (fun x => ?_)
      by_cases hx : x ∈ S'
      · rw [indicator_of_mem hx]
        exact le_max_of_le_left hx
      · rw [indicator_of_notMem hx]
        exact le_max_right _ _
    rw [integral_indicator_const c hS', smul_eq_mul] at hle
    calc c * m ≤ c * ν.real S' := mul_le_mul_of_nonneg_left hmS' hc
      _ = ν.real S' * c := mul_comm _ _
      _ ≤ _ := hle
  have hab : t n - 2 * τ ≤ t n - τ := by linarith
  have hint := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_const (μ := volume) (c := c * m))
    (hF.intervalIntegrable_of_Icc hab) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  have hlen : t n - τ - (t n - 2 * τ) = τ := by ring
  rw [hlen] at hint
  rw [le_inv_mul_iff₀ hτ]
  linarith

/-! ## The closure -/

/-- **`RowShellRadialMassStatement` closed over its two local children**, with
`ℓ₀ = √a / 2`. -/
theorem rowShellRadialMass_of_children {k : ℕ}
    (hlow : RowShellParabolicRadialLowerStatement.{u} E k)
    (hconc : RowShellKernelConcentrationStatement.{u} E k) :
    RowShellRadialMassStatement.{u} E k := by
  intro hdim A X δ y hrows htime hself t hage L a b R ha
  refine ⟨Real.sqrt a / 2, by positivity, fun ℓ hℓ z hz => ?_⟩
  obtain ⟨U, hU, θ₁, hθ₁, hev₁⟩ :=
    hlow hdim A X δ y hrows htime hself t hage L a b R ha z hz (a / 4) (by positivity)
  obtain ⟨θ₂, hθ₂, hev₂⟩ :=
    hconc hdim A X δ y hrows htime hself t hage L a b R ha z hz U hU (1 / 2) (by norm_num)
  have hℓsq : 0 < ℓ ^ 2 := pow_pos hℓ.1 2
  set τ := min (ℓ ^ 2 / 32) (min (θ₁ / 2) (min (θ₂ / 2) (1 / 2))) with hτdef
  have hτ : 0 < τ := lt_min (div_pos hℓsq (by norm_num)) (lt_min (half_pos hθ₁)
    (lt_min (half_pos hθ₂) (by norm_num)))
  have hτ1 : τ ≤ θ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hτ2 : τ ≤ θ₂ / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ3 : τ ≤ 1 / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨τ, ⟨hτ, min_le_left _ _⟩, ?_⟩
  filter_upwards [hev₁, hev₂] with i h1 h2
  have hqz : a ≤ L.radialPotential z := hz.1.1
  have key := hrows.averagedRadialMass_lower hage (L.subsequence i) (L.chart i z)
    (L.chart i '' U) (c := 3 * a / 4) (m := 1 / 2) hτ hτ3 (by positivity)
    (by
      rintro s hs _ ⟨x, hx, rfl⟩
      have h := h1 s ⟨by linarith [hs.1], by linarith [hs.2]⟩ x hx
      linarith)
    (by
      intro s hs
      have h := h2 s ⟨by linarith [hs.1], by linarith [hs.2]⟩
      norm_num at h ⊢
      exact h)
  have hℓa : ℓ ^ 2 ≤ a / 4 := by
    have h := pow_le_pow_left₀ hℓ.1.le hℓ.2 2
    rw [div_pow, Real.sq_sqrt ha.le] at h
    norm_num at h
    linarith
  linarith

end RicciFlow.Bamler.Structure
