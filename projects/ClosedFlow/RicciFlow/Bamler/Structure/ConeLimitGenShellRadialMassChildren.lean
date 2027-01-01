/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitGenShellRadialMass
import RicciFlow.Bamler.Structure.ConeLimitGenRadialConvergence
import RicciFlow.Bamler.Structure.ConeLimitRowShellRadialMassChildren

/-! # The two local children of the row shell radial mass bound, dimension `n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone`, the Claim (source lines 5776–5826). The mirror of
`ConeLimitRowShellRadialMassChildren` over `SplitStaticLimitGen`:

* `rowShellParabolicRadialLowerGen_of_radialWindow`, from the dimension-`n` window child
  `RadialWindowConvergenceStatementGen` (proved, `radialWindowConvergenceGen_proved`);
* `rowShellKernelConcentrationGen_of_cutoff`, from `RowCutoffLaplacianStatementGen`, through
  the dimension-generic one-row bound `SplitStaticRows.conjugate_mass_lower_of_cutoff`.
-/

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
def SplitStaticLimitGen.reindex {n k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} (L : SplitStaticLimitGen n k X y t)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) : SplitStaticLimitGen n k X y t where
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
theorem tendsto_comp_of_mapCInfGen {n : ℕ} {U Q : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {F : ℕ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (h : MapCInfConvergenceOnCompacts U F f) (hQ : IsCompact Q) (hQU : Q ⊆ U)
    (hf : ContinuousOn f Q) {p : ℕ → ℝ × EuclideanSpace ℝ (Fin n)}
    {p₀ : ℝ × EuclideanSpace ℝ (Fin n)} (hp₀ : p₀ ∈ Q) (hp : Tendsto p atTop (𝓝 p₀))
    (hpQ : ∀ᶠ m in atTop, p m ∈ Q) :
    Tendsto (fun m => F m (p m)) atTop (𝓝 (f p₀)) :=
  (tendstoUniformlyOn_of_cPConvergence (h Q hQ hQU 0)).tendsto_comp (hf p₀ hp₀)
    (tendsto_nhdsWithin_iff.mpr ⟨hp, hpQ⟩)

/-- **`RowShellParabolicRadialLowerStatementGen` from the window child.** -/
theorem rowShellParabolicRadialLower_of_radialWindowGen {n k : ℕ}
    (hwin : RadialWindowConvergenceStatementGen.{u} E n k) :
    RowShellParabolicRadialLowerStatementGen.{u} E n k := by
  intro hdim hk A X δ y hrows _htime hself t hage L a b R _ha z _hz ε hε
  by_contra hbad
  simp only [not_exists, not_and, not_forall, Filter.not_eventually, not_le,
    exists_prop] at hbad
  let c := chartAt (EuclideanSpace ℝ (Fin n)) z
  have hzs : z ∈ c.source := mem_chart_source _ z
  let V : ℕ → Set L.Limit := fun j => c.source ∩ c ⁻¹' Metric.ball (c z) (1 / ((j : ℝ) + 1))
  have hV (j : ℕ) : V j ∈ 𝓝 z :=
    c.continuousAt hzs |>.preimage_mem_nhds (Metric.ball_mem_nhds _ (by positivity))
      |> Filter.inter_mem (c.open_source.mem_nhds hzs)
  obtain ⟨φ, hφ, hP⟩ := extraction_forall_of_frequently
    (fun j => hbad (V j) (hV j) (1 / ((j : ℝ) + 1)) (by positivity))
  choose s hs x hx hlt using hP
  let L' := L.reindex φ hφ
  have hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) L'.Limit := chart_mem_atlas _ z
  have hzt : c z ∈ c.target := c.map_source hzs
  obtain ⟨W⟩ := hwin hdim hk A X δ y hrows hself t hage L' c hc {c z} isCompact_singleton
    (singleton_subset_iff.mpr hzt)
  set ψ := W.subsequence
  -- the moving points
  have hψ (m : ℕ) : 1 / ((ψ m : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
    have : (m : ℝ) ≤ ψ m := by exact_mod_cast W.strictMono.id_le m
    gcongr
  have hσ : Tendsto (fun m => s (ψ m) - t (L.subsequence (φ (ψ m)))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Tendsto (fun j : ℕ => -(1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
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
  let Q : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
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
    have h := tendsto_comp_of_mapCInfGen W.potential_converges hQ hQU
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
    have h := tendsto_comp_of_mapCInfGen (W.coordinate_converges a) hQ hQU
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
    unfold almostRadialPotential SplitStaticLimitGen.radialPotential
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
`SplitStaticLimitGen.metric_converges`, on the support of `ψ`.) -/
def RowCutoffLaplacianStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k : ℕ) : Prop :=
  Module.finrank ℝ E = n → k < n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ (L : SplitStaticLimitGen n k X y t) (z : L.Limit), ∀ U ∈ 𝓝 z, ∃ C : ℝ, ∃ η > 0,
    ∀ᶠ i in atTop, ∃ φ : (X (L.subsequence i)).data.M → ℝ,
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ φ ∧ tsupport φ ⊆ L.chart i '' U ∧ (∀ x, φ x ≤ 1) ∧
      φ (L.chart i z) = 1 ∧
      ∀ r ∈ Icc (t (L.subsequence i) - η) (t (L.subsequence i)), ∀ x,
        |sliceLaplacian (X (L.subsequence i)).data.S.base.metric r φ x| ≤ C

/-- **`RowShellKernelConcentrationStatementGen` from the row cutoff child.** -/
theorem rowShellKernelConcentration_of_cutoffGen {n k : ℕ}
    (hcut : RowCutoffLaplacianStatementGen.{u} E n k) :
    RowShellKernelConcentrationStatementGen.{u} E n k := by
  intro hdim hk A X δ y hrows _htime _hself t hage L a b R _ha z _hz U hU ε hε
  obtain ⟨C, η, hη, hev⟩ := hcut hdim hk A X δ y hrows t hage L z U hU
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
