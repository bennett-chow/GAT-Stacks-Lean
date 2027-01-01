/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitFromStrongSplitting
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import DifferentialGeometry.Geometry.Metric.Evaluation

/-! # The Gram identity `∇y∞ · ∇y∞ = δ` in the limit

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem
`Thm_limit_from_strong_splitting` (line 5331), identity `∇y∞_j · ∇y∞_l = δ_jl` of
`eq_y_infty_identities`.

We prove `StrongSplittingSliceGramStatement` (the frozen child of
`RicciFlow.Bamler.Structure.LimitFromStrongSplitting`) over two named children:

* `SliceGramChartConvergenceStatement E k` (local differential geometry): the row Gram
  matrices of the gradients, read through the slice charts, converge locally uniformly
  to the Gram matrix of the limit. This is the `C¹` convergence of the coordinates and
  the `C⁰` convergence of the pulled back metrics in a chart.
* `SliceChartVolumeLowerStatement E` (local measure theory): the row volume at time
  `T + t` of the chart image of a neighbourhood is eventually bounded below. This is the
  change of variables formula for the injective charts and the `C⁰` convergence of the
  pulled back metrics.

The glue (`strongSplittingSliceGram_of_children`): if the limit Gram defect at `z₀` is
`D > 0`, the row Gram defect is `≥ D / 2` on the chart image of a neighbourhood of `z₀`,
the density floor at `σ = 0` (time `T + t`, the time of
`LimitRow.eventually_gram_integral_le`) and the volume child give conjugate mass
`≥ c m` there, so the `L¹` Gram error is `≥ D c m / 2`, against Prop 12.21.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving
open Bamler
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-- The row Gram entry `⟨∇yᵢ_a, ∇yᵢ_b⟩` at time `T + t`. -/
def rowGramEntry {Y : ℝ} (Z : LimitRow.{u} E Y) {k : ℕ} (y : Fin k → ℝ → Z.M → ℝ)
    (t : ℝ) (a b : Fin k) (x : Z.M) : ℝ :=
  (Z.S.base.metric (Z.T + t)).inner x
    (gradientFun (Z.S.base.metric (Z.T + t)) (y a (Z.T + t)) x)
    (gradientFun (Z.S.base.metric (Z.T + t)) (y b (Z.T + t)) x)

/-! ## Children -/

variable (E) in
/-- **Child (Gram convergence through the charts).** Bamler III (arXiv:2009.03243v2),
proof of `Thm_limit_from_strong_splitting`, around line 5331 of `RF-30-arxiv-2.tex`:
the coordinates converge in `C^∞_loc`, so their gradients converge locally uniformly.
In a chart `c` at `z₀`, eventually `chart ∘ c.symm` is a local diffeomorphism (its
pulled back metric converges to a positive definite one and `d = dim E`), the row Gram
entry at `chart (c.symm w)` is `(Φᵢ^* gᵢ)^{-1}(d(yᵢ ∘ Φᵢ), d(yᵢ ∘ Φᵢ))`, and this
converges uniformly near `c z₀` to the limit Gram entry, which is continuous. -/
def SliceGramChartConvergenceStatement (k : ℕ) : Prop :=
  ∀ (Y : ℝ) (X : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (X i).M → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ t : ℝ, t < 0 →
    ∀ (d : ℕ) (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
      [IsManifold (𝓡 d) ∞ N] [T2Space N] [SigmaCompactSpace N]
      (g : SmoothRiemannianMetric (𝓡 d) N), d = Module.finrank ℝ E →
    ∀ L : SliceConvergence X φ t g, ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ yinf : Fin k → N → ℝ,
      L.CoordinateLimit y ψ yinf →
      ∀ a b z₀, ∀ ε : ℝ, 0 < ε → ∃ V ∈ 𝓝 z₀, ∀ᶠ i in atTop, ∀ z ∈ V,
        |rowGramEntry (X (φ (ψ i))) (y (φ (ψ i))) t a b (L.chart (ψ i) z) -
          g.inner z₀ (gradientFun g (yinf a) z₀) (gradientFun g (yinf b) z₀)| ≤ ε

variable (E) in
/-- **Child (volume of chart images).** Bamler III (arXiv:2009.03243v2), proof of
`Thm_limit_from_strong_splitting`, around line 5331 of `RF-30-arxiv-2.tex` ("the chart
volumes converge"): for a neighbourhood `V` of `z₀`, eventually the chart image of `V`
contains a measurable set of row volume `≥ m > 0` at time `T + t`. Proof: a compact
coordinate ball `B ⊆ V` is eventually inside the chart domain (exhaustion), where the
chart is injective; by change of variables its image has volume
`∫_B √det(Φᵢ^* gᵢ) → vol_g(B) > 0`, using `d = dim E`. -/
def SliceChartVolumeLowerStatement : Prop :=
  ∀ (Y : ℝ) (X : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (t : ℝ)
    (d : ℕ) (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] [T2Space N] [SigmaCompactSpace N]
    (g : SmoothRiemannianMetric (𝓡 d) N), d = Module.finrank ℝ E →
    ∀ L : SliceConvergence X φ t g, ∀ z₀ : N, ∀ V ∈ 𝓝 z₀, ∃ m : ℝ, 0 < m ∧
      ∀ᶠ i in atTop, ∃ A : Set (X (φ i)).M, MeasurableSet A ∧ A ⊆ L.chart i '' V ∧
        ENNReal.ofReal m ≤ sliceVolume (X (φ i)).S.base.metric ((X (φ i)).T + t) A

/-! ## Row facts -/

namespace LimitRow

variable {Y : ℝ}

/-- Eventually `T + t` lies in the splitting band of the row tolerance. -/
theorem eventually_mem_band {X : ℕ → LimitRow.{u} E Y}
    (hlim : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0)) {t : ℝ} (ht : t < 0) :
    ∀ᶠ i in atTop, (X i).T + t ∈
      Icc (splittingStart (X i).T (X i).tolerance 1) (splittingEnd (X i).T (X i).tolerance 1) := by
  have hnt : 0 < -t := neg_pos.mpr ht
  have h1 : ∀ᶠ i in atTop, (X i).tolerance ≤ -t := hlim.eventually (ge_mem_nhds hnt)
  have h2 : ∀ᶠ i in atTop, (X i).tolerance ≤ (-t)⁻¹ :=
    hlim.eventually (ge_mem_nhds (inv_pos.mpr hnt))
  filter_upwards [h1, h2] with i hi1 hi2
  have hpos := (X i).tolerance_mem.1
  have hinv : -t ≤ (X i).tolerance⁻¹ := by
    have := inv_anti₀ hpos hi2
    rwa [inv_inv] at this
  simp only [splittingStart, splittingEnd, one_pow, mul_one, mem_Icc]
  constructor <;> linarith

/-- In the band, the row Gram defect is integrable for the conjugate measure. -/
theorem integrable_gram {Z : LimitRow.{u} E Y} {k : ℕ} {y : Fin k → ℝ → Z.M → ℝ}
    (hy : IsStrongSplittingMap Z.S.base.metric Z.K Z.T Z.tolerance 1 Z.p y) {t : ℝ}
    (ht : t < 0)
    (hb : Z.T + t ∈ Icc (splittingStart Z.T Z.tolerance 1) (splittingEnd Z.T Z.tolerance 1))
    (a b : Fin k) :
    Continuous (fun x => |rowGramEntry Z y t a b x - (if a = b then 1 else 0)|) ∧
    Integrable (fun x => |rowGramEntry Z y t a b x - (if a = b then 1 else 0)|)
      (conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p (Z.T + t)) := by
  have hpr : IsProbabilityMeasure
      (conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p (Z.T + t)) :=
    Z.heatKernel.isProbabilityMeasure_conjugate hb.1 (by linarith) le_rfl Z.p
  have hu (j : Fin k) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y j (Z.T + t)) :=
    splitting_component_contMDiff (hy.smooth j) hb
  let G := Z.S.base.metric (Z.T + t)
  let Xa : ContMDiffSection 𝓘(ℝ, E) E ∞ (TangentSpace 𝓘(ℝ, E) : Z.M → Type _) :=
    ⟨gradientFun G (y a (Z.T + t)), gradientFun_smooth G (hu a)⟩
  let Xb : ContMDiffSection 𝓘(ℝ, E) E ∞ (TangentSpace 𝓘(ℝ, E) : Z.M → Type _) :=
    ⟨gradientFun G (y b (Z.T + t)), gradientFun_smooth G (hu b)⟩
  have hc : Continuous (fun x => rowGramEntry Z y t a b x) :=
    (Geometry.Metric.contMDiff_metric_inner G Xa Xb).continuous
  have hc' : Continuous (fun x => |rowGramEntry Z y t a b x - (if a = b then 1 else 0)|) :=
    (hc.sub continuous_const).abs
  refine ⟨hc', ?_⟩
  exact integrableOn_univ.mp (hc'.continuousOn.integrableOn_compact isCompact_univ)

end LimitRow

/-! ## The glue -/

/-- **`∇y∞ · ∇y∞ = δ`, over the two children.** -/
theorem strongSplittingSliceGram_of_children {k : ℕ}
    (hC : SliceGramChartConvergenceStatement.{u} E k)
    (hV : SliceChartVolumeLowerStatement.{u} E) :
    StrongSplittingSliceGramStatement.{u} E k := by
  intro Y X y hlim hy φ hφ t ht d N _ _ _ _ _ g hd L ψ hψ yinf hyinf a b z₀
  by_contra hne
  set G := g.inner z₀ (gradientFun g (yinf a) z₀) (gradientFun g (yinf b) z₀) with hG
  set e : ℝ := if a = b then 1 else 0 with he
  set D : ℝ := |G - e| with hD
  have hD0 : 0 < D := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨V, hVmem, hev1⟩ := hC Y X y hlim hy φ hφ t ht d N g hd L ψ hψ yinf hyinf a b z₀
    (D / 2) (by positivity)
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) N
  obtain ⟨K₀, hK₀, hK₀mem⟩ := exists_compact_mem_nhds z₀
  obtain ⟨η, hη, c, hc, hev2⟩ := L.density_lower K₀ hK₀
  obtain ⟨m, hm, hev3⟩ := hV Y X φ t d N g hd L z₀ (V ∩ K₀) (inter_mem hVmem hK₀mem)
  have hψt := hψ.tendsto_atTop
  have hφψt := (hφ.comp hψ).tendsto_atTop
  have hev4 := hφψt.eventually (LimitRow.eventually_gram_integral_le hlim hy ht
    (ε := D / 2 * (c * m) / 2) (by positivity))
  have hev5 := hφψt.eventually (LimitRow.eventually_mem_band hlim ht)
  obtain ⟨i, hi1, hi2, hi3, hi4, hi5⟩ :=
    (hev1.and ((hψt.eventually hev2).and ((hψt.eventually hev3).and (hev4.and hev5)))).exists
  simp only [Function.comp] at hi4 hi5
  set Z := X (φ (ψ i)) with hZ
  obtain ⟨A, hAm, hAV, hAvol⟩ := hi3
  set ν := conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p (Z.T + t) with hν
  set f : Z.M → ℝ := fun x => |rowGramEntry Z (y (φ (ψ i))) t a b x - e| with hf
  obtain ⟨hfc, hfi⟩ := LimitRow.integrable_gram (hy (φ (ψ i))) ht hi5 a b
  -- pointwise lower bounds on `A`
  have hA (x : Z.M) (hx : x ∈ A) :
      D / 2 ≤ f x ∧ c ≤ Z.K Z.p Z.T x (Z.T + t) := by
    obtain ⟨z, ⟨hzV, hzK⟩, rfl⟩ := hAV hx
    refine ⟨?_, ?_⟩
    · have h1 := hi1 z hzV
      have h2 : D ≤ |G - rowGramEntry Z (y (φ (ψ i))) t a b (L.chart (ψ i) z)| +
          |rowGramEntry Z (y (φ (ψ i))) t a b (L.chart (ψ i) z) - e| := abs_sub_le _ _ _
      rw [abs_sub_comm] at h2
      simp only [hf]
      linarith
    · have := hi2 0 ⟨by linarith, hη.le⟩ z hzK
      simpa using this
  -- the conjugate mass of `A`
  have hνA : ENNReal.ofReal c * ENNReal.ofReal m ≤ ν A := by
    rw [hν, conjugateKernelMeasure_of_lt _ _ (by linarith) _, withDensity_apply _ hAm]
    calc ENNReal.ofReal c * ENNReal.ofReal m
        ≤ ENNReal.ofReal c * sliceVolume Z.S.base.metric (Z.T + t) A := by gcongr
      _ = ∫⁻ _ in A, ENNReal.ofReal c ∂sliceVolume Z.S.base.metric (Z.T + t) := by
          rw [setLIntegral_const]
      _ ≤ _ := setLIntegral_mono' hAm fun x hx => ENNReal.ofReal_le_ofReal (hA x hx).2
  -- the integral lower bound
  have hlow : ENNReal.ofReal (D / 2 * (c * m)) ≤ ENNReal.ofReal (∫ x, f x ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall fun x => abs_nonneg _)]
    calc ENNReal.ofReal (D / 2 * (c * m))
        = ENNReal.ofReal (D / 2) * (ENNReal.ofReal c * ENNReal.ofReal m) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hc.le]
      _ ≤ ENNReal.ofReal (D / 2) * ν A := by gcongr
      _ = ∫⁻ _ in A, ENNReal.ofReal (D / 2) ∂ν := by rw [setLIntegral_const]
      _ ≤ ∫⁻ x in A, ENNReal.ofReal (f x) ∂ν :=
          setLIntegral_mono' hAm fun x hx => ENNReal.ofReal_le_ofReal (hA x hx).1
      _ ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂ν := setLIntegral_le_lintegral _ _
  have hup : ∫ x, f x ∂ν ≤ D / 2 * (c * m) / 2 := hi4 a b
  have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hlow.trans
    (ENNReal.ofReal_le_ofReal hup))
  have hpos : 0 < D / 2 * (c * m) := by positivity
  linarith

end RicciFlow.Bamler.Structure
