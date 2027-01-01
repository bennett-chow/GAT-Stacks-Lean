/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitRowShellRadialMass
import RicciFlow.Bamler.Structure.ConeLimitRadialWindow
import RicciFlow.Analysis.Heat.Evolving.MeanVariation

/-! # The two local children of the row shell radial mass bound

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone`, the Claim (source lines 5776–5826).

* `rowShellParabolicRadialLower_of_radialWindow`: the local parabolic lower bound
  `RowShellParabolicRadialLowerStatement` follows from the time-window convergence child
  `RadialWindowConvergenceStatement`, by contradiction along a bad subsequence and the
  restriction `SplitStaticLimit.reindex` of the limit to that subsequence.
* `rowShellKernelConcentration_of_cutoff`: the local kernel concentration
  `RowShellKernelConcentrationStatement` follows from the named child
  `RowCutoffLaplacianStatement` (row cutoffs `φ_i = ψ ∘ (chart i)⁻¹` with a uniform
  Laplacian bound), through the genuine conjugate mean variation bound
  `abs_conjugate_integral_sub_le_heat_residual` and continuity up to the pole.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open scoped Manifold ContDiff Topology ENNReal BigOperators Interval
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## Restriction of a static split limit to a subsequence -/

/-- A static split limit restricted along a strictly monotone reindexing `φ`: every field
survives, with subsequence `L.subsequence ∘ φ`, chart domains and charts `· (φ i)`. -/
def SplitStaticLimit.reindex {k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} (L : SplitStaticLimit k X y t)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) : SplitStaticLimit k X y t where
  subsequence := L.subsequence ∘ φ
  strictMono := L.strictMono.comp hφ
  entropy := L.entropy
  entropy_converges := L.entropy_converges.comp hφ.tendsto_atTop
  age := L.age
  age_pos := L.age_pos
  age_converges := L.age_converges.comp hφ.tendsto_atTop
  Limit := L.Limit
  metric := L.metric
  potential := L.potential
  coordinate := L.coordinate
  potential_smooth := L.potential_smooth
  coordinate_smooth := L.coordinate_smooth
  domain i := L.domain (φ i)
  domain_open i := L.domain_open (φ i)
  exhausts K hK := hφ.tendsto_atTop.eventually (L.exhausts K hK)
  chart i := L.chart (φ i)
  chart_smooth i := L.chart_smooth (φ i)
  chart_embedding i := L.chart_embedding (φ i)
  metric_converges c hc K hKc hK := by
    obtain ⟨η, hη, h⟩ := L.metric_converges c hc K hKc hK
    exact ⟨η, hη, fun p => (h p).comp_subseq hφ⟩
  potential_converges c hc := (L.potential_converges c hc).comp_subseq hφ
  coordinate_converges a c hc := (L.coordinate_converges a c hc).comp_subseq hφ
  tests h h0 h1 := (L.tests h h0 h1).comp hφ.tendsto_atTop
  ricci_flat := L.ricci_flat
  local_split := L.local_split

/-! ## The parabolic radial lower bound from the window child -/

/-- Uniform `C⁰` convergence on a compact set, evaluated along converging points. -/
theorem tendsto_comp_of_mapCInf {U Q : Set (ℝ × EuclideanSpace ℝ (Fin 4))}
    {F : ℕ → ℝ × EuclideanSpace ℝ (Fin 4) → ℝ} {f : ℝ × EuclideanSpace ℝ (Fin 4) → ℝ}
    (h : MapCInfConvergenceOnCompacts U F f) (hQ : IsCompact Q) (hQU : Q ⊆ U)
    (hf : ContinuousOn f Q) {p : ℕ → ℝ × EuclideanSpace ℝ (Fin 4)}
    {p₀ : ℝ × EuclideanSpace ℝ (Fin 4)} (hp₀ : p₀ ∈ Q) (hp : Tendsto p atTop (𝓝 p₀))
    (hpQ : ∀ᶠ m in atTop, p m ∈ Q) :
    Tendsto (fun m => F m (p m)) atTop (𝓝 (f p₀)) :=
  (tendstoUniformlyOn_of_cPConvergence (h Q hQ hQU 0)).tendsto_comp (hf p₀ hp₀)
    (tendsto_nhdsWithin_iff.mpr ⟨hp, hpQ⟩)

/-- **`RowShellParabolicRadialLowerStatement` from the window child.** -/
theorem rowShellParabolicRadialLower_of_radialWindow {k : ℕ}
    (hwin : RadialWindowConvergenceStatement.{u} E k) :
    RowShellParabolicRadialLowerStatement.{u} E k := by
  intro hdim A X δ y hrows _htime hself t hage L a b R _ha z _hz ε hε
  by_contra hbad
  simp only [not_exists, not_and, not_forall, Filter.not_eventually, not_le,
    exists_prop] at hbad
  let c := chartAt (EuclideanSpace ℝ (Fin 4)) z
  have hzs : z ∈ c.source := mem_chart_source _ z
  let V : ℕ → Set L.Limit := fun n => c.source ∩ c ⁻¹' Metric.ball (c z) (1 / ((n : ℝ) + 1))
  have hV (n : ℕ) : V n ∈ 𝓝 z :=
    c.continuousAt hzs |>.preimage_mem_nhds (Metric.ball_mem_nhds _ (by positivity))
      |> Filter.inter_mem (c.open_source.mem_nhds hzs)
  obtain ⟨φ, hφ, hP⟩ := extraction_forall_of_frequently
    (fun n => hbad (V n) (hV n) (1 / ((n : ℝ) + 1)) (by positivity))
  choose s hs x hx hlt using hP
  let L' := L.reindex φ hφ
  have hc : c ∈ atlas (EuclideanSpace ℝ (Fin 4)) L'.Limit := chart_mem_atlas _ z
  have hzt : c z ∈ c.target := c.map_source hzs
  obtain ⟨W⟩ := hwin hdim A X δ y hrows hself t hage L' c hc {c z} isCompact_singleton
    (singleton_subset_iff.mpr hzt)
  set ψ := W.subsequence
  -- the moving points
  have hψ (m : ℕ) : 1 / ((ψ m : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
    have : (m : ℝ) ≤ ψ m := by exact_mod_cast W.strictMono.id_le m
    gcongr
  have hσ : Tendsto (fun m => s (ψ m) - t (L.subsequence (φ (ψ m)))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using h0.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h0
      (fun m => ?_) (fun m => ?_)
    · have := (hs (ψ m)).1
      have := hψ m
      linarith
    · have := (hs (ψ m)).2
      have : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
      linarith
  have hw : Tendsto (fun m => c (x (ψ m))) atTop (𝓝 (c z)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact ((hx (ψ m)).2.le).trans (hψ m)
  have hxs (m : ℕ) : x (ψ m) ∈ c.source := (hx (ψ m)).1
  -- a compact neighbourhood of `(0, c z)` in the window
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp W.nbhd_open (c z) (W.subset_nbhd rfl)
  set η := W.width
  have hη := W.width_pos
  let Q : Set (ℝ × EuclideanSpace ℝ (Fin 4)) :=
    Icc (-(η / 2)) (η / 2) ×ˢ Metric.closedBall (c z) (r / 2)
  have hQ : IsCompact Q := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hQU : Q ⊆ Ioo (-η) η ×ˢ W.nbhd := by
    rintro ⟨σ, w⟩ ⟨hσ', hw'⟩
    refine ⟨⟨by linarith [hσ'.1], by linarith [hσ'.2]⟩, hball ?_⟩
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hw') (half_lt_self hr)
  have hp₀ : ((0 : ℝ), c z) ∈ Q :=
    ⟨⟨by linarith, by linarith⟩, Metric.mem_closedBall_self (by linarith)⟩
  have hp : Tendsto (fun m => (s (ψ m) - t (L.subsequence (φ (ψ m))), c (x (ψ m)))) atTop
      (𝓝 ((0 : ℝ), c z)) := hσ.prodMk_nhds hw
  have hpQ : ∀ᶠ m in atTop,
      (s (ψ m) - t (L.subsequence (φ (ψ m))), c (x (ψ m))) ∈ Q :=
    hp.eventually (prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
      (Metric.closedBall_mem_nhds _ (by linarith)))
  -- the limits of the four ingredients
  have hpot : Tendsto (fun m => kernelPotential (X (L.subsequence (φ (ψ m)))).data.S.base.metric
      (X (L.subsequence (φ (ψ m)))).kernel (s (ψ m)) (X (L.subsequence (φ (ψ m)))).time
      (X (L.subsequence (φ (ψ m)))).data.basepoint (L.chart (φ (ψ m)) (x (ψ m)))) atTop
      (𝓝 (L.potential z)) := by
    have h := tendsto_comp_of_mapCInf W.potential_converges hQ hQU
      (W.potential_smooth.continuousOn.mono hQU) hp₀ hp hpQ
    have e : W.potential 0 (c.symm (c z)) = L.potential z := by
      rw [c.left_inv hzs, W.potential_zero]
      rfl
    rw [← e]
    refine h.congr fun m => ?_
    exact congrArg₂ (fun r w => kernelPotential
      (X (L.subsequence (φ (ψ m)))).data.S.base.metric (X (L.subsequence (φ (ψ m)))).kernel r
      (X (L.subsequence (φ (ψ m)))).time (X (L.subsequence (φ (ψ m)))).data.basepoint
      (L.chart (φ (ψ m)) w)) (add_sub_cancel _ _) (c.left_inv (hxs m))
  have hcoord (a : Fin k) : Tendsto (fun m => y (L.subsequence (φ (ψ m))) a (s (ψ m))
      (L.chart (φ (ψ m)) (x (ψ m)))) atTop (𝓝 (L.coordinate a z)) := by
    have h := tendsto_comp_of_mapCInf (W.coordinate_converges a) hQ hQU
      ((W.coordinate_smooth a).continuousOn.mono hQU) hp₀ hp hpQ
    have e : W.coordinate a 0 (c.symm (c z)) = L.coordinate a z := by
      rw [c.left_inv hzs, W.coordinate_zero a]
      rfl
    rw [← e]
    refine h.congr fun m => ?_
    exact congrArg₂ (fun r w => y (L.subsequence (φ (ψ m))) a r (L.chart (φ (ψ m)) w))
      (add_sub_cancel _ _) (c.left_inv (hxs m))
  have hW : Tendsto (fun m => pointedNashEntropy
      (X (L.subsequence (φ (ψ m)))).data.S.base.metric (X (L.subsequence (φ (ψ m)))).kernel
      ((X (L.subsequence (φ (ψ m)))).time - 1) (X (L.subsequence (φ (ψ m)))).time
      (X (L.subsequence (φ (ψ m)))).data.basepoint) atTop (𝓝 L.entropy) :=
    L'.entropy_converges.comp W.strictMono.tendsto_atTop
  have hA : Tendsto (fun m => (X (L.subsequence (φ (ψ m)))).time - s (ψ m)) atTop
      (𝓝 L.age) := by
    have h := (L'.age_converges.comp W.strictMono.tendsto_atTop).sub hσ
    rw [sub_zero] at h
    refine h.congr fun m => ?_
    simp only [Function.comp_apply]
    change (X (L.subsequence (φ (ψ m)))).time - t (L.subsequence (φ (ψ m))) -
      (s (ψ m) - t (L.subsequence (φ (ψ m)))) = _
    ring
  have hlim : Tendsto (fun m => almostRadialPotential
      (X (L.subsequence (φ (ψ m)))).data.S.base.metric (X (L.subsequence (φ (ψ m)))).kernel
      (X (L.subsequence (φ (ψ m)))).time 1 (X (L.subsequence (φ (ψ m)))).data.basepoint
      (y (L.subsequence (φ (ψ m)))) (s (ψ m)) (L.chart (φ (ψ m)) (x (ψ m)))) atTop
      (𝓝 (L.radialPotential z)) := by
    unfold almostRadialPotential SplitStaticLimit.radialPotential
    simp only [one_pow]
    exact ((hA.const_mul 4).mul (hpot.sub hW)).sub
      (tendsto_finsetSum _ fun a _ => (hcoord a).pow 2)
  have hle := le_of_tendsto' hlim fun m => (hlt (ψ m)).le
  linarith

/-! ## Kernel concentration from row cutoffs -/

/-- **Child (row cutoffs with a uniform Laplacian bound).** Around any point `z` of a
static split limit and inside any neighbourhood `U` of `z`, late rows carry smooth
cutoffs `φ_i ≤ 1` with `φ_i (chart i z) = 1`, supported in `chart i '' U`, whose
Laplacians are bounded by one constant `C` at all times of a fixed backward window
`[t i - η, t i]`. (Take `φ_i = ψ ∘ c ∘ (chart i)⁻¹` for a fixed bump `ψ` in a chart `c`
of the limit; the bound is the `C¹` convergence of the pulled back row metrics,
`SplitStaticLimit.metric_converges`, on the support of `ψ`.) -/
def RowCutoffLaplacianStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ (L : SplitStaticLimit k X y t) (z : L.Limit), ∀ U ∈ 𝓝 z, ∃ C : ℝ, ∃ η > 0,
    ∀ᶠ i in atTop, ∃ φ : (X (L.subsequence i)).data.M → ℝ,
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ φ ∧ tsupport φ ⊆ L.chart i '' U ∧ (∀ x, φ x ≤ 1) ∧
      φ (L.chart i z) = 1 ∧
      ∀ r ∈ Icc (t (L.subsequence i) - η) (t (L.subsequence i)), ∀ x,
        |sliceLaplacian (X (L.subsequence i)).data.S.base.metric r φ x| ≤ C

/-- On one row, a smooth cutoff `φ ≤ 1` supported in `S` with `φ x₀ = 1` and Laplacian
bounded by `C` on `[t - θ, t]` gives the conjugate kernel based at `(x₀, t)` mass at
least `1 - C (t - s)` on `S` at every time `s ∈ [t - θ, t)`. -/
theorem SplitStaticRows.conjugate_mass_lower_of_cutoff {k : ℕ} {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} (hrows : SplitStaticRows k A X δ y)
    {t : ℕ → ℝ} (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) (n : ℕ)
    (x₀ : (X n).data.M) (S : Set (X n).data.M) (φ : (X n).data.M → ℝ)
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ φ) (hsupp : tsupport φ ⊆ S) (hle : ∀ x, φ x ≤ 1)
    (hx₀ : φ x₀ = 1) {C θ : ℝ} (hθ1 : θ ≤ 1)
    (hlap : ∀ r ∈ Icc (t n - θ) (t n), ∀ x,
      |sliceLaplacian (X n).data.S.base.metric r φ x| ≤ C) :
    ∀ s ∈ Ico (t n - θ) (t n), ENNReal.ofReal (1 - C * (t n - s)) ≤
      conjugateKernelMeasure (X n).data.S.base.metric (X n).kernel (t n) x₀ s S := by
  intro s hs
  set g := (X n).data.S.base.metric
  set K := (X n).kernel
  have hks' := hrows.kernel_start n
  have hδ := hrows.tolerance_pos n
  have hδle := hrows.tolerance_le n
  have hinv : (4 : ℝ) ≤ (δ n)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hδ]
    linarith
  obtain ⟨hag1, hag2⟩ := hage n
  simp only [splittingStart, one_pow, mul_one] at hks'
  have hK := (X n).isKernel
  have hg : MetricFamilyLocallySmoothOn g (X n).kernelStart (X n).time :=
    (X n).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular (hrows.regular n)
  have hsks : (X n).kernelStart ≤ s := by linarith [hs.1]
  have hst : s < t n := hs.2
  have htT : t n ≤ (X n).time := by linarith
  have hC : 0 ≤ C :=
    (abs_nonneg _).trans (hlap (t n) ⟨by linarith [hs.1, hs.2], le_rfl⟩ x₀)
  let ν := fun r => conjugateKernelMeasure g K (t n) x₀ r
  let F := fun r => ∫ x, φ x ∂ν r
  have hφc : Continuous φ := hφ.continuous
  have hu : ∀ d, ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (Function.uncurry fun (_ : ℝ) => φ) (Icc s d ×ˢ univ) :=
    fun d => (hφ.comp contMDiff_snd).contMDiffOn
  -- the variation bound on `[s, d]`, `d < t n`
  have hvar : ∀ d ∈ Ico s (t n), F d - F s ≤ C * (t n - s) := by
    intro d hd
    have h := abs_conjugate_integral_sub_le_heat_residual hK hg hsks hd.2 htT x₀
      (fun _ => φ) (hu d) (right_mem_Icc.mpr hd.1) (left_mem_Icc.mpr hd.1)
    dsimp only at h
    have hB : ∀ r ∈ Ι s d, ‖∫ x, |derivWithin (fun _ => φ x) (Icc s d) r -
        laplacian (LeviCivita (g r)) (g r) φ x| ∂ν r‖ ≤ C := by
      intro r hr
      rw [uIoc_of_le hd.1] at hr
      have _ := hK.isProbabilityMeasure_conjugate (hsks.trans hr.1.le)
        (hr.2.trans hd.2.le) htT x₀
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
        (integrable_const C) (ae_of_all _ fun x => ?_)).trans_eq (by simp)
      simp only [derivWithin_fun_const, Pi.zero_apply, zero_sub, abs_neg]
      exact hlap r ⟨by linarith [hr.1, hs.1], hr.2.trans hd.2.le⟩ x
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const hB
    rw [abs_of_nonneg (by linarith [hd.1] : (0 : ℝ) ≤ d - s)] at hI
    have h1 := (le_abs_self _).trans h
    have h2 := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans hI)
    have h3 : C * (d - s) ≤ C * (t n - s) :=
      mul_le_mul_of_nonneg_left (by linarith [hd.2]) hC
    change F d - F s ≤ _ at h1
    linarith
  -- continuity up to the pole
  have hFc : ContinuousOn F (Icc s (t n)) :=
    hK.continuousOn_conjugate_moving_integral hg (hsks.trans_lt hst) htT x₀
      (fun r hr => ⟨hsks.trans hr.1, hr.2⟩) (fun _ => φ)
      (hφc.comp continuous_snd).continuousOn
  have hFt : F (t n) = 1 := by
    change ∫ x, φ x ∂conjugateKernelMeasure g K (t n) x₀ (t n) = 1
    rw [conjugateKernelMeasure_self, integral_dirac, hx₀]
  have hlim : F (t n) - F s ≤ C * (t n - s) := by
    have _ := right_nhdsWithin_Ico_neBot hst
    have ht : Tendsto F (𝓝[Ico s (t n)] (t n)) (𝓝 (F (t n))) :=
      ((hFc (t n) (right_mem_Icc.mpr hst.le)).mono Ico_subset_Icc_self).tendsto
    exact le_of_tendsto (ht.sub_const (F s)) (eventually_nhdsWithin_of_forall hvar)
  -- the cutoff integral is at most the mass of the support
  have _ := hK.isProbabilityMeasure_conjugate hsks hst.le htT x₀
  have hT : MeasurableSet (tsupport φ) := (isClosed_tsupport φ).measurableSet
  have hint : F s ≤ (ν s).real (tsupport φ) := by
    have hφi : Integrable φ (ν s) :=
      hφc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hle' : F s ≤ ∫ x, (tsupport φ).indicator (fun _ => (1 : ℝ)) x ∂ν s := by
      refine integral_mono hφi ((integrable_const (1 : ℝ)).indicator hT) (fun x => ?_)
      by_cases hx : x ∈ tsupport φ
      · rw [indicator_of_mem hx]
        exact hle x
      · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
    rwa [integral_indicator_const _ hT, smul_eq_mul, mul_one] at hle'
  rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
  have hmono : (ν s).real (tsupport φ) ≤ (ν s S).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsupp)
  change _ ≤ (ν s S).toReal
  linarith

/-- **`RowShellKernelConcentrationStatement` from the row cutoff child.** -/
theorem rowShellKernelConcentration_of_cutoff {k : ℕ}
    (hcut : RowCutoffLaplacianStatement.{u} E k) :
    RowShellKernelConcentrationStatement.{u} E k := by
  intro hdim A X δ y hrows _htime _hself t hage L a b R _ha z _hz U hU ε hε
  obtain ⟨C, η, hη, hev⟩ := hcut hdim A X δ y hrows t hage L z U hU
  set θ := min (min η 1) (ε / (|C| + 1)) with hθdef
  have hC1 : 0 < |C| + 1 := by positivity
  have hθ : 0 < θ := lt_min (lt_min hη one_pos) (div_pos hε hC1)
  have hθη : θ ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have hθ1 : θ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hθε : θ ≤ ε / (|C| + 1) := min_le_right _ _
  refine ⟨θ, hθ, ?_⟩
  filter_upwards [hev] with i hi
  obtain ⟨φ, hφ, hsupp, hle, hz1, hlap⟩ := hi
  intro s hs
  have h := hrows.conjugate_mass_lower_of_cutoff hage (L.subsequence i) (L.chart i z)
    (L.chart i '' U) φ hφ hsupp hle hz1 hθ1
    (fun r hr x => hlap r ⟨by linarith [hr.1], hr.2⟩ x) s hs
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) h
  have hgap : t (L.subsequence i) - s ≤ θ := by linarith [hs.1]
  have hgap0 : 0 ≤ t (L.subsequence i) - s := by linarith [hs.2]
  have hCθ : C * (t (L.subsequence i) - s) ≤ ε := by
    calc C * (t (L.subsequence i) - s) ≤ |C| * θ :=
          mul_le_mul (le_abs_self C) hgap hgap0 (abs_nonneg C)
      _ ≤ |C| * (ε / (|C| + 1)) := mul_le_mul_of_nonneg_left hθε (abs_nonneg C)
      _ ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ hC1]
          nlinarith [abs_nonneg C]
  linarith

end RicciFlow.Bamler.Structure
