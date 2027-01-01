/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173ConeFloorChordsGen
import RicciFlow.Bamler.Structure.Prop173ConeAnnulusCharts
import RicciFlow.Bamler.Structure.PotentialSublevelEntropyGen

/-! # Rescaled annulus charts for the cone-link test in Proposition 17.3, dimension `k + 2`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Prop_eps_reg_codim_4_weaker` (~7332, lines 7336–7345). The port of
`Prop173ConeAnnulusCharts` from `ℝ²` to `ℝ^k` split coordinates.

Proved here:

* `nSplitConeRayNoncollapseGen`: noncollapsed curvature control at ray points, from the floor,
  the potential-sublevel entropy bound in dimension `k + 2` and the volume noncollapsing;
* `nSplitConeChartDistanceGen`: row distances across the rescaled box;
* `nSplitConeVertexChartGen_of_children`, `nSplitConeAnnulusChartsGen_of_vertexChart`: the
  rescaled normal charts and the annulus charts `NSplitConeAnnulusChartsStatementGen`;
* `nSplitConeFloorChordsGen`: the frozen `NSplitConeFloorChordsStatementGen E n`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-! ## The rescaling and the chart box -/

/-- The cone rescaling `(θ, r, u) ↦ (θ, λ r, α + λ u)` about the vertex point `α`. -/
def nSplitConeScale {k : ℕ} (α : EuclideanSpace ℝ (Fin k)) (l : ℝ) (p : NSplitConeModel k) :
    NSplitConeModel k :=
  (p.1, l • p.2 + ((0 : ℝ), α))

/-- The compact box `θ ∈ [-1, ℓ + 1]`, `1/4 ≤ r ≤ 4`, `|u| ≤ 1` around one period of the unit
annulus. -/
def nSplitConeChartBox (k : ℕ) (ℓ : ℝ) : Set (NSplitConeModel k) :=
  Icc (-1) (ℓ + 1) ×ˢ Icc (1 / 4) 4 ×ˢ Metric.closedBall 0 1

/-- The derivative `(v_θ, v_r, v_u) ↦ (v_θ, λ v_r, λ v_u)` of the rescaling. -/
def nSplitConeScaleDeriv (k : ℕ) (l : ℝ) : NSplitConeModel k →L[ℝ] NSplitConeModel k :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin k))).prod
    (l • ContinuousLinearMap.snd ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin k)))

theorem nSplitConeScale_hasFDerivAt {k : ℕ} (α : EuclideanSpace ℝ (Fin k)) (l : ℝ)
    (p : NSplitConeModel k) :
    HasFDerivAt (nSplitConeScale α l) (nSplitConeScaleDeriv k l) p := by
  have h := ((ContinuousLinearMap.fst ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin k))).hasFDerivAt
    (x := p)).prodMk
    (((l • ContinuousLinearMap.snd ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin k))).hasFDerivAt
      (x := p)).add_const ((0 : ℝ), α))
  exact h

theorem nSplitConeScale_contDiff {k : ℕ} (α : EuclideanSpace ℝ (Fin k)) (l : ℝ) :
    ContDiff ℝ ∞ (nSplitConeScale α l) := by
  unfold nSplitConeScale
  fun_prop

theorem nSplitConeQuadratic_scale {k : ℕ} (α : EuclideanSpace ℝ (Fin k)) (l : ℝ)
    (p v : NSplitConeModel k) :
    nSplitConeQuadratic (nSplitConeScale α l p) (nSplitConeScaleDeriv k l v) =
      l ^ 2 * nSplitConeQuadratic p v := by
  have h1 : nSplitConeScaleDeriv k l v = (v.1, l • v.2) := rfl
  have h2 : (nSplitConeScale α l p).2.1 = l * p.2.1 := by simp [nSplitConeScale]
  rw [h1]
  unfold nSplitConeQuadratic
  rw [h2]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs]
  ring

theorem norm_nSplitConeScaleDeriv_le {k : ℕ} {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (v : NSplitConeModel k) : ‖nSplitConeScaleDeriv k l v‖ ≤ ‖v‖ := by
  have h : nSplitConeScaleDeriv k l v = (v.1, l • v.2) := rfl
  rw [h, Prod.norm_def, Prod.norm_def (x := v), norm_smul, Real.norm_of_nonneg hl0]
  exact max_le_max le_rfl (mul_le_of_le_one_left (norm_nonneg _) hl1)

theorem nSplitConeQuadratic_nonneg {k : ℕ} (p v : NSplitConeModel k) :
    0 ≤ nSplitConeQuadratic p v := by
  unfold nSplitConeQuadratic
  positivity

theorem nSplitConeQuadratic_le_seven {k : ℕ} {p : NSplitConeModel k} (h0 : 0 ≤ p.2.1)
    (h2 : p.2.1 ≤ 2) (v : NSplitConeModel k) :
    nSplitConeQuadratic p v ≤ 7 * ‖v‖ ^ 2 := by
  have hθ : |v.1| ≤ ‖v‖ := by
    rw [← Real.norm_eq_abs]; exact norm_fst_le v
  have hr : |v.2.1| ≤ ‖v‖ := by
    rw [← Real.norm_eq_abs]; exact (norm_fst_le v.2).trans (norm_snd_le v)
  have hu : ‖v.2.2‖ ≤ ‖v‖ := (norm_snd_le v.2).trans (norm_snd_le v)
  have sθ : v.1 ^ 2 ≤ ‖v‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hθ 2
  have sr : v.2.1 ^ 2 ≤ ‖v‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hr 2
  have su : ‖v.2.2‖ ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
  have hp : p.2.1 ^ 2 ≤ 4 := by nlinarith
  have : p.2.1 ^ 2 * v.1 ^ 2 ≤ 4 * ‖v‖ ^ 2 :=
    mul_le_mul hp sθ (sq_nonneg _) (by norm_num)
  have hQ : nSplitConeQuadratic p v = v.2.1 ^ 2 + p.2.1 ^ 2 * v.1 ^ 2 + ‖v.2.2‖ ^ 2 := rfl
  rw [hQ]
  linarith [sq_nonneg ‖v‖]

/-! ## The child statements -/

/-- **Rescaled normal charts at the vertex line, `k` coordinates.** As
`TwoSplitConeVertexChartStatement` with `ℝ^k` in place of `ℝ²`. -/
def NSplitConeVertexChartStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  Module.finrank ℝ E = k + 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ),
  NormalizedSplitRowsGen k A X δ y →
  ∀ t : ℕ → ℝ, (∀ i, t i ∈ Icc (-2 : ℝ) (-1)) →
  ∀ C : NSplitConeLinkCharts X y t,
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ (α : EuclideanSpace ℝ (Fin k)) (ρ : ℝ), 0 < ρ →
  (∀ p : NSplitConeModel k, 0 < p.2.1 → p.2.1 ≤ 1 → p.2.2 = α →
    ∃ q : ℕ → NSplitConeModel k, Tendsto q atTop (𝓝 p) ∧ ∀ᶠ i in atTop,
      ENNReal.ofReal ρ ≤ curvatureRadius (X (C.subsequence (φ i))).data.S
        (C.chart (φ i) (q i)) (t (C.subsequence (φ i)))) →
  ∀ η' : ℝ, 0 < η' → η' ≤ 1 → ∃ σ l₀ : ℝ, 0 < σ ∧ 0 < l₀ ∧
    ∀ l : ℝ, 0 < l → l ≤ l₀ → ∀ᶠ i in atTop,
      ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E (X (C.subsequence (φ i))).data.M ∞,
        (∀ p ∈ nSplitConeChartBox k C.length,
          C.chart (φ i) (nSplitConeScale α l p) ∈ Φ.target) ∧
        ∀ z ∈ Φ.source, ∀ w : E,
          σ ^ 2 * (1 - η') ^ 2 * ‖w‖ ^ 2 ≤
            ((X (C.subsequence (φ i))).data.S.base.metric (t (C.subsequence (φ i)))).inner
              (Φ z) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z w) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z w) ∧
          ((X (C.subsequence (φ i))).data.S.base.metric (t (C.subsequence (φ i)))).inner
              (Φ z) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z w) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z w) ≤
            σ ^ 2 * (1 + η') ^ 2 * ‖w‖ ^ 2

/-- **Noncollapsed curvature control at ray points, `k` coordinates.** As
`TwoSplitConeRayNoncollapseStatement`, with volume `v s^{finrank E}`. -/
def NSplitConeRayNoncollapseStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  Module.finrank ℝ E = k + 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ),
  NormalizedSplitRowsGen k A X δ y →
  ∀ t : ℕ → ℝ, (∀ i, t i ∈ Icc (-2 : ℝ) (-1)) →
  ∀ C : NSplitConeLinkCharts X y t,
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ (α : EuclideanSpace ℝ (Fin k)) (ρ : ℝ), 0 < ρ →
  (∀ p : NSplitConeModel k, 0 < p.2.1 → p.2.1 ≤ 1 → p.2.2 = α →
    ∃ q : ℕ → NSplitConeModel k, Tendsto q atTop (𝓝 p) ∧ ∀ᶠ i in atTop,
      ENNReal.ofReal ρ ≤ curvatureRadius (X (C.subsequence (φ i))).data.S
        (C.chart (φ i) (q i)) (t (C.subsequence (φ i)))) →
  ∃ s v : ℝ, 0 < s ∧ 0 < v ∧ ∀ l : ℝ, 0 < l → l ≤ 1 →
    ∃ q : ℕ → NSplitConeModel k, Tendsto q atTop (𝓝 ((0 : ℝ), l, α)) ∧ ∀ᶠ i in atTop,
      (∀ z ∈ riemannianBallOf
          ((X (C.subsequence (φ i))).data.S.base.metric (t (C.subsequence (φ i))))
          (C.chart (φ i) (q i)) s,
        Real.sqrt (Tensor0SBundle.normSq0S
          ((X (C.subsequence (φ i))).data.S.base.metric (t (C.subsequence (φ i)))) z 4
          (metricRm04At
            ((X (C.subsequence (φ i))).data.S.base.metric (t (C.subsequence (φ i)))) z)) ≤
          s⁻¹ ^ 2) ∧
      ENNReal.ofReal (v * s ^ Module.finrank ℝ E) ≤ riemannianVolumeMeasure 𝓘(ℝ, E) _
        ((X (C.subsequence (φ i))).data.S.base.metric (t (C.subsequence (φ i))))
        (riemannianBallOf
          ((X (C.subsequence (φ i))).data.S.base.metric (t (C.subsequence (φ i))))
          (C.chart (φ i) (q i)) s)

/-- **Row distances across the rescaled box, `k` coordinates.** As
`TwoSplitConeChartDistanceStatement`. -/
def NSplitConeChartDistanceStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ)
    (t : ℕ → ℝ) (C : NSplitConeLinkCharts X y t) (φ : ℕ → ℕ), StrictMono φ →
  ∀ (α : EuclideanSpace ℝ (Fin k)) (l : ℝ), 0 < l → l ≤ 1 →
  ∀ q : ℕ → NSplitConeModel k, Tendsto q atTop (𝓝 ((0 : ℝ), l, α)) →
  ∀ᶠ i in atTop, ∀ p ∈ nSplitConeChartBox k C.length,
    riemannianEDistOf ((X (C.subsequence (φ i))).data.S.base.metric (t (C.subsequence (φ i))))
        (C.chart (φ i) (q i)) (C.chart (φ i) (nSplitConeScale α l p)) <
      ENNReal.ofReal (twoSplitConeChartDistanceConstant C.length * l)

/-! ## Noncollapsing at ray points -/

/-- **Noncollapsed curvature control at ray points.** -/
theorem nSplitConeRayNoncollapseGen (k : ℕ) : NSplitConeRayNoncollapseStatementGen.{u} E k := by
  intro hdim A X δ y hrows t ht C φ hφ α ρ hρ hray
  have hτ := C.age_pos
  have hn : 0 < Module.finrank ℝ E := by omega
  have hnR : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
  have hnR1 : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
  set F : ℝ := C.entropy + (1 + ‖α‖ ^ 2) / (4 * C.age) + 1 with hFdef
  set B := potentialSublevelEntropyBudgetGen (Module.finrank ℝ E) A F with hBdef
  set s : ℝ := min (ρ / 2) (1 / 10) with hsdef
  have hs : 0 < s := lt_min (by positivity) (by norm_num)
  have hsρ : s < ρ := (min_le_left _ _).trans_lt (by linarith)
  have hs10 : s ≤ 1 / 10 := min_le_right _ _
  set c₀ := RicciFlow.Bamler.Volume.noncollapseVolumeConstant (Module.finrank ℝ E) with hc₀def
  have hc₀ : 0 < c₀ := RicciFlow.Bamler.Volume.noncollapseVolumeConstant_pos _
  refine ⟨s, c₀ * Real.exp (-B) / (Module.finrank ℝ E : ℝ) ^ Module.finrank ℝ E, hs,
    by positivity, fun l hl hl1 => ?_⟩
  set p : NSplitConeModel k := ((0 : ℝ), l, α) with hpdef
  obtain ⟨q, hq, hev⟩ := hray p hl hl1 rfl
  refine ⟨q, hq, ?_⟩
  -- the potential bound at the chart points
  set K : Set (NSplitConeModel k) := Metric.closedBall p (l / 2) with hKdef
  have hK : IsCompact K := isCompact_closedBall p _
  have hKsub : K ⊆ {p' | 0 < p'.2.1} := by
    intro p' hp'
    have hd : dist p' p ≤ l / 2 := hp'
    have h1 : dist p'.2.1 p.2.1 ≤ dist p' p := by
      rw [Prod.dist_eq (x := p') (y := p)]
      refine le_trans ?_ (le_max_right _ _)
      rw [Prod.dist_eq (x := p'.2) (y := p.2)]
      exact le_max_left _ _
    rw [Real.dist_eq] at h1
    change 0 < p'.2.1
    have := (abs_le.mp (h1.trans hd)).1
    have hp1 : p.2.1 = l := rfl
    linarith
  have hpot := hφ.tendsto_atTop.eventually
    (C.potential_converges K hK hKsub (1 / 2) (by norm_num))
  have hqK : ∀ᶠ i in atTop, q i ∈ K := hq.eventually
    (Metric.closedBall_mem_nhds p (by positivity))
  have hcont : Continuous (nSplitConePotential (k := k) C.entropy C.age) := by
    unfold nSplitConePotential
    fun_prop
  have hmod : ∀ᶠ i in atTop, nSplitConePotential C.entropy C.age (q i) <
      nSplitConePotential C.entropy C.age p + 1 / 2 :=
    ((hcont.tendsto p).comp hq).eventually (gt_mem_nhds (by linarith))
  have hpF : nSplitConePotential C.entropy C.age p + 1 / 2 + 1 / 2 ≤ F := by
    have hnum : p.2.1 ^ 2 + ‖p.2.2‖ ^ 2 ≤ 1 + ‖α‖ ^ 2 := by
      change l ^ 2 + ‖α‖ ^ 2 ≤ 1 + ‖α‖ ^ 2
      nlinarith
    have : (p.2.1 ^ 2 + ‖p.2.2‖ ^ 2) / (4 * C.age) ≤ (1 + ‖α‖ ^ 2) / (4 * C.age) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    simp only [nSplitConePotential, hFdef]
    linarith
  filter_upwards [hev, hpot, hqK, hmod] with i hrad hpi hqi hmi
  -- the row data
  set j := C.subsequence (φ i) with hjdef
  set x := C.chart (φ i) (q i) with hxdef
  have hfx : kernelPotential (X j).data.S.base.metric (X j).kernel (t j) 0
      (X j).data.basepoint x ≤ F := by
    have := (abs_le.mp (hpi (q i) hqi)).2
    linarith
  have htime := hrows.time_eq j
  have hδ : δ j ∈ Ioc (0 : ℝ) (1 / 4) := ⟨hrows.tolerance_pos j, hrows.tolerance_le j⟩
  have ha : (X j).kernelStart ≤ splittingStart (X j).time (δ j) 1 := by
    rw [htime]; exact hrows.kernel_start j
  have hJ : Icc (X j).kernelStart (X j).time ⊆ (X j).domain.regular := by
    rw [htime]; exact hrows.regular j
  have hy : Real.exp (-F / 4) / 2 ≤ Real.exp (-kernelPotential (X j).data.S.base.metric
      (X j).kernel (t j) 0 (X j).data.basepoint x / 4) := by
    have h1 : Real.exp (-F / 4) ≤ Real.exp (-kernelPotential (X j).data.S.base.metric
        (X j).kernel (t j) 0 (X j).data.basepoint x / 4) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 := Real.exp_pos (-F / 4)
    linarith
  have hN1 := (X j).entropy_lower_on_potential_sublevel_gen hn A F htime hδ ha hJ
    (hrows.entropy j) (hrows.static j) (ht j) x hy
  -- the flow window
  set S := (X j).data.S with hSdef
  set a := (X j).kernelStart with hadef
  have hS : IsSolutionOn S := (X j).data.isSolution
  have hg := (X j).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hflow : Ioo a (X j).time ⊆ (X j).domain.regular := Ioo_subset_Icc_self.trans hJ
  have hcarrier : Icc a (X j).time ⊆ (X j).domain.carrier :=
    hJ.trans (X j).domain.regular_subset
  have hinv : 4 ≤ (δ j)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hδ.1]
    linarith [hδ.2]
  have ha4 : a ≤ -4 := by
    have h := hrows.kernel_start j
    simp only [splittingStart, one_pow, mul_one, zero_sub] at h
    linarith
  have htb : t j ≤ (X j).time := by rw [htime]; linarith [(ht j).2]
  have hat : a ≤ t j := by linarith [(ht j).1]
  set r : ℝ := s / (Module.finrank ℝ E : ℝ) with hrdef
  have hr : 0 < r := div_pos hs hnR
  have hrs : r ≤ s := div_le_self hs.le hnR1
  have hr2 : r ^ 2 ≤ 1 / 10 := by nlinarith
  -- the entropy at scale `r²`
  have hm := RicciFlow.Bamler.Entropy.pointedNashEntropy_antitoneOn_scale S hS (X j).isKernel
    hg htb (fun r hr => hflow ⟨hr.1, hr.2.trans_le htb⟩)
    (fun r hr => hcarrier ⟨hr.1, hr.2.trans htb⟩) hn x
  have hNr : -B ≤ pointedNashEntropy S.family.metric (X j).kernel (t j - r ^ 2) (t j) x := by
    have h1 : r ^ 2 ∈ Ioc 0 (t j - a) := ⟨by positivity, by linarith [(ht j).1]⟩
    have h2 : (1 / 10 : ℝ) ∈ Ioc 0 (t j - a) := ⟨by norm_num, by linarith [(ht j).1]⟩
    exact hN1.trans (hm h1 h2 hr2)
  -- the curvature bound on the ball of radius `s`
  have hradius : ENNReal.ofReal s < curvatureRadius S x (t j) :=
    ((ENNReal.ofReal_lt_ofReal_iff hρ).mpr hsρ).trans_le hrad
  have hb := isCurvatureRadius_of_lt S hs hradius
  have htD : t j ∈ (X j).domain.carrier := hcarrier ⟨hat, htb⟩
  have hcurv : ∀ z, riemannianEDistOf (S.base.metric (t j)) x z < ENNReal.ofReal s →
      curvDerivNorm 0 (S.base.metric (t j)) z ≤ s⁻¹ ^ 2 := by
    intro z hz
    change Real.sqrt (Tensor0SBundle.normSq0S (S.base.metric (t j)) z 4
      (S.base.rm04 (t j) z)) ≤ _
    have htt : |t j - t j| ≤ s ^ 2 := by
      simpa only [sub_self, abs_zero] using sq_nonneg s
    exact hb.2 (t j) htD htt z hz
  refine ⟨fun z hz => ?_, ?_⟩
  · rw [← RicciFlow.Geometry.Curvature.curvDerivNorm_zero_eq_sqrt_normSq]
    exact hcurv z hz
  · have hnR0 : (Module.finrank ℝ E : ℝ) ≠ 0 := hnR.ne'
    have hscalar : ∀ z ∈ riemannianBallOf (S.family.metric (t j)) x r,
        metricScalarAt (S.family.metric (t j)) z ≤ r⁻¹ ^ 2 := by
      intro z hz
      have hzs : riemannianEDistOf (S.base.metric (t j)) x z < ENNReal.ofReal s :=
        lt_of_lt_of_le hz (ENNReal.ofReal_le_ofReal hrs)
      have hc := hcurv z hzs
      calc metricScalarAt (S.family.metric (t j)) z
          ≤ |metricScalarAt (S.family.metric (t j)) z| := le_abs_self _
        _ ≤ ((Module.finrank ℝ E : ℕ) : ℝ) ^ 2 * curvDerivNorm 0 (S.base.metric (t j)) z :=
          RicciFlow.Geometry.Curvature.abs_scalar_le_curvDerivNorm _ _
        _ ≤ ((Module.finrank ℝ E : ℕ) : ℝ) ^ 2 * s⁻¹ ^ 2 := by gcongr
        _ = r⁻¹ ^ 2 := by rw [hrdef]; field_simp
    have hv := RicciFlow.Bamler.Volume.volume_ball_ge_entropy_of_scalar_le S hS (X j).isKernel
      hg hflow hcarrier hr (by linarith [(ht j).1]) htb hn x hscalar
    have : IsFiniteMeasure (riemannianVolumeMeasure 𝓘(ℝ, E) (X j).data.M
        (S.base.metric (t j))) :=
      riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (S.base.metric (t j))
    apply ENNReal.ofReal_le_of_le_toReal
    have hmono : (sliceVolume S.family.metric (t j)).real
        (riemannianBallOf (S.family.metric (t j)) x r) ≤
        (riemannianVolumeMeasure 𝓘(ℝ, E) (X j).data.M (S.base.metric (t j))
          (riemannianBallOf (S.base.metric (t j)) x s)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono (riemannianBallOf_mono _ _ hrs))
    refine le_trans ?_ (hv.trans hmono)
    have hexp : Real.exp (-B) ≤
        Real.exp (pointedNashEntropy S.family.metric (X j).kernel (t j - r ^ 2) (t j) x) :=
      Real.exp_le_exp.mpr hNr
    calc c₀ * Real.exp (-B) / (Module.finrank ℝ E : ℝ) ^ Module.finrank ℝ E *
          s ^ Module.finrank ℝ E = c₀ * Real.exp (-B) * r ^ Module.finrank ℝ E := by
          rw [hrdef, div_pow]; ring
      _ ≤ _ := by gcongr

/-! ## Row distances across the rescaled box -/

theorem nSplitConeQuadratic_le_of_bounds {k : ℕ} {x w : NSplitConeModel k} {l L : ℝ}
    (hx0 : 0 ≤ x.2.1) (hx : x.2.1 ≤ 5 * l) (hθ : |w.1| ≤ L) (hr : |w.2.1| ≤ 4 * l)
    (hu : ‖w.2.2‖ ≤ 2 * l) :
    nSplitConeQuadratic x w ≤ l ^ 2 * (24 + 25 * L ^ 2) := by
  have sq : ∀ {a b : ℝ}, |a| ≤ b → a ^ 2 ≤ b ^ 2 := fun {a b} h => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have sθ := sq hθ
  have sr := sq hr
  have su : ‖w.2.2‖ ^ 2 ≤ (2 * l) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
  have sx : x.2.1 ^ 2 ≤ (5 * l) ^ 2 := pow_le_pow_left₀ hx0 hx 2
  have hm : x.2.1 ^ 2 * w.1 ^ 2 ≤ (5 * l) ^ 2 * L ^ 2 :=
    mul_le_mul sx sθ (sq_nonneg _) (sq_nonneg _)
  have hQ : nSplitConeQuadratic x w = w.2.1 ^ 2 + x.2.1 ^ 2 * w.1 ^ 2 + ‖w.2.2‖ ^ 2 := rfl
  rw [hQ]
  nlinarith

theorem norm_le_of_nSplit_component_bounds {k : ℕ} {w : NSplitConeModel k} {l L : ℝ}
    (hL : 0 ≤ L) (hl1 : l ≤ 1) (hθ : |w.1| ≤ L) (hr : |w.2.1| ≤ 4 * l)
    (hu : ‖w.2.2‖ ≤ 2 * l) : ‖w‖ ≤ L + 4 := by
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **Row distances across the rescaled box.** -/
theorem nSplitConeChartDistanceGen (k : ℕ) : NSplitConeChartDistanceStatementGen.{u} E k := by
  intro X y t C φ hφ α l hl hl1 q hq
  set ℓ := C.length with hℓdef
  have hℓ : 0 < ℓ := C.length_pos
  set K' : Set (NSplitConeModel k) := Icc (-2) (ℓ + 2) ×ˢ Icc (l / 8) (5 * l) ×ˢ
    Metric.closedBall α (2 * l) with hK'def
  have hK' : IsCompact K' :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  have hK'c : Convex ℝ K' :=
    (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_closedBall _ _))
  have hK'pos : K' ⊆ {p | 0 < p.2.1} := fun p hp => by
    have := hp.2.1.1
    change 0 < p.2.1
    have : 0 < l / 8 := by positivity
    linarith
  set ε : ℝ := l ^ 2 / (ℓ + 6) ^ 2 with hεdef
  have hε : 0 < ε := by positivity
  have hev1 := hφ.tendsto_atTop.eventually (C.exhausts K' hK' hK'pos)
  have hev2 := hφ.tendsto_atTop.eventually (C.metric_converges K' hK' hK'pos ε hε)
  have hev3 := hq.eventually (Metric.ball_mem_nhds ((0 : ℝ), l, α)
    (by positivity : (0 : ℝ) < l / 10))
  filter_upwards [hev1, hev2, hev3] with i hdom hmet hqi p hp
  set c := C.chart (φ i) with hcdef
  set g := (X (C.subsequence (φ i))).data.S.base.metric (t (C.subsequence (φ i))) with hgdef
  set b := nSplitConeScale α l p with hbdef
  set a := q i with hadef
  -- component bounds
  have hda : dist a ((0 : ℝ), l, α) < l / 10 := hqi
  rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff] at hda
  obtain ⟨ha0, ha1, ha2⟩ := hda
  rw [Real.dist_eq] at ha0 ha1
  obtain ⟨ha0a, ha0b⟩ := abs_lt.mp ha0
  obtain ⟨ha1a, ha1b⟩ := abs_lt.mp ha1
  obtain ⟨⟨hp0a, hp0b⟩, ⟨hp1a, hp1b⟩, hp2⟩ := hp
  have hp2' : ‖p.2.2‖ ≤ 1 := mem_closedBall_zero_iff.mp hp2
  have hb0 : b.1 = p.1 := rfl
  have hb1 : b.2.1 = l * p.2.1 := by simp [hbdef, nSplitConeScale]
  have hb2 : b.2.2 = l • p.2.2 + α := by simp [hbdef, nSplitConeScale]
  have hl10 : l / 10 ≤ 1 / 10 := by linarith
  have hlp : ‖l • p.2.2‖ ≤ l := by
    rw [norm_smul, Real.norm_of_nonneg hl.le]
    nlinarith [mul_le_mul_of_nonneg_left hp2' hl.le]
  have haK : a ∈ K' := by
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
    rw [Metric.mem_closedBall]
    linarith
  have m1a : l * (1 / 4) ≤ l * p.2.1 := mul_le_mul_of_nonneg_left hp1a hl.le
  have m1b : l * p.2.1 ≤ l * 4 := mul_le_mul_of_nonneg_left hp1b hl.le
  have hbK : b ∈ K' := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [hb0]; linarith
    · rw [hb0]; linarith
    · rw [hb1]; linarith
    · rw [hb1]; linarith
    · rw [Metric.mem_closedBall, hb2, dist_eq_norm, add_sub_cancel_right]
      linarith
  obtain ⟨w, hwdef⟩ : ∃ w : NSplitConeModel k, w = b - a := ⟨_, rfl⟩
  have hw0 : |w.1| ≤ ℓ + 2 := by
    rw [abs_le]; simp only [hwdef, Prod.fst_sub]; rw [hb0]
    constructor <;> linarith
  have hw1 : |w.2.1| ≤ 4 * l := by
    rw [abs_le]; simp only [hwdef, Prod.snd_sub, Prod.fst_sub]; rw [hb1]
    constructor <;> linarith
  have hw2 : ‖w.2.2‖ ≤ 2 * l := by
    have e : w.2.2 = l • p.2.2 + (α - a.2.2) := by
      rw [hwdef, Prod.snd_sub, Prod.snd_sub, hb2]
      abel
    rw [e]
    have h2 : ‖α - a.2.2‖ < l / 10 := by rw [← dist_eq_norm, dist_comm]; exact ha2
    linarith [norm_add_le (l • p.2.2) (α - a.2.2)]
  have hwn : ‖w‖ ≤ ℓ + 6 := by
    have := norm_le_of_nSplit_component_bounds (by linarith) hl1 hw0 hw1 hw2
    linarith
  -- the segment
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ → NSplitConeModel k, γ = fun τ => a + τ • w := ⟨_, rfl⟩
  have hγK : ∀ τ ∈ Icc (0 : ℝ) 1, γ τ ∈ K' := by
    intro τ hτ
    have h := hK'c.add_smul_sub_mem haK hbK hτ
    simpa [hγdef, hwdef] using h
  have hγd : ∀ τ : ℝ, HasFDerivAt γ ((ContinuousLinearMap.id ℝ ℝ).smulRight w) τ := by
    intro τ
    have h := ((hasFDerivAt_id (𝕜 := ℝ) τ).smul_const w).const_add a
    rw [hγdef]
    exact h
  have hγs : ContDiff ℝ ∞ γ := by
    rw [hγdef]; fun_prop
  have hpath : DifferentialGeometry.Analysis.Calculus.PiecewiseContMDiffOn 𝓘(ℝ, E) 1
      (c ∘ γ) 0 1 := by
    refine DifferentialGeometry.Analysis.Calculus.PiecewiseContMDiffOn.of_contMDiffOn ?_
    have h := ((C.smooth (φ i)).mono hdom).comp hγs.contMDiff.contMDiffOn
      (fun τ hτ => hγK τ hτ)
    exact h.of_le (by norm_num)
  have hdist := riemannianEDistOf_le_riemannianPathELength g (c ∘ γ) hpath zero_le_one
  have hγ0 : (c ∘ γ) 0 = c a := by simp [hγdef]
  have hγ1 : (c ∘ γ) 1 = c b := by simp [hγdef, hwdef]
  rw [hγ0, hγ1] at hdist
  refine hdist.trans_lt ?_
  -- the speed bound
  set L : ℝ := l * (5 * ℓ + 15) with hLdef
  have hspeed : ∀ τ ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (Real.sqrt (g.inner ((c ∘ γ) τ)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (c ∘ γ) τ 1) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (c ∘ γ) τ 1))) ≤
        ENNReal.ofReal L := by
    intro τ hτ
    have hτK := hγK τ (Ioo_subset_Icc_self hτ)
    have hcd : MDifferentiableAt 𝓘(ℝ, NSplitConeModel k) 𝓘(ℝ, E) c (γ τ) :=
      ((C.smooth (φ i)).mdifferentiableOn (by simp) (γ τ) (hdom hτK)).mdifferentiableAt
        ((C.openDomain_open (φ i)).mem_nhds (hdom hτK))
    have hder : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (c ∘ γ) τ 1 =
        mfderiv 𝓘(ℝ, NSplitConeModel k) 𝓘(ℝ, E) c (γ τ) w := by
      rw [(hcd.hasMFDerivAt.comp τ (hγd τ).hasMFDerivAt).mfderiv]
      change mfderiv 𝓘(ℝ, NSplitConeModel k) 𝓘(ℝ, E) c (γ τ)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight w 1) = _
      rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul]
    rw [hder]
    change ENNReal.ofReal (Real.sqrt (g.inner (c (γ τ))
      (mfderiv 𝓘(ℝ, NSplitConeModel k) 𝓘(ℝ, E) c (γ τ) w)
      (mfderiv 𝓘(ℝ, NSplitConeModel k) 𝓘(ℝ, E) c (γ τ) w))) ≤ ENNReal.ofReal L
    have hm := hmet (γ τ) hτK w
    have hQ : nSplitConeQuadratic (γ τ) w ≤ l ^ 2 * (24 + 25 * (ℓ + 2) ^ 2) :=
      nSplitConeQuadratic_le_of_bounds
        (by linarith [hτK.2.1.1, (by positivity : 0 < l / 8)]) hτK.2.1.2 hw0 hw1 hw2
    have hε2 : ε * ‖w‖ ^ 2 ≤ l ^ 2 := by
      rw [hεdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : ‖w‖ ^ 2 ≤ (ℓ + 6) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hwn 2
      exact mul_le_mul_of_nonneg_left this (sq_nonneg l)
    have hk : 24 + 25 * (ℓ + 2) ^ 2 + 1 ≤ (5 * ℓ + 15) ^ 2 := by nlinarith only [hℓ]
    have h2 : ε * ‖w‖ ^ 2 + nSplitConeQuadratic (γ τ) w ≤ L ^ 2 := by
      have h3 : l ^ 2 * (24 + 25 * (ℓ + 2) ^ 2 + 1) ≤ l ^ 2 * (5 * ℓ + 15) ^ 2 :=
        mul_le_mul_of_nonneg_left hk (sq_nonneg l)
      have h4 : L ^ 2 = l ^ 2 * (5 * ℓ + 15) ^ 2 := by rw [hLdef]; ring
      rw [h4]
      linarith
    have hG := (sub_le_iff_le_add.mp (abs_le.mp hm).2).trans h2
    have hL0 : 0 ≤ L := by positivity
    exact ENNReal.ofReal_le_ofReal ((Real.sqrt_le_sqrt hG).trans_eq (Real.sqrt_sq hL0))
  calc riemannianPathELength g (c ∘ γ) 0 1 ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal L :=
        setLIntegral_mono' measurableSet_Ioo hspeed
    _ = ENNReal.ofReal L := by
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
    _ < ENNReal.ofReal (twoSplitConeChartDistanceConstant ℓ * l) := by
        rw [ENNReal.ofReal_lt_ofReal_iff
            (by unfold twoSplitConeChartDistanceConstant; positivity),
          hLdef, twoSplitConeChartDistanceConstant]
        nlinarith

/-! ## The vertex charts -/

/-- **The vertex charts over the ray noncollapsing and the box distances.** -/
theorem nSplitConeVertexChartGen_of_children (k : ℕ)
    (hN : NSplitConeRayNoncollapseStatementGen.{u} E k)
    (hD : NSplitConeChartDistanceStatementGen.{u} E k) :
    NSplitConeVertexChartStatementGen.{u} E k := by
  intro hdim A X δ y hrows t ht C φ hφ α ρ hρ hray η' hη' hη'1
  obtain ⟨s, v, hs, hv, hsv⟩ := hN hdim A X δ y hrows t ht C φ hφ α ρ hρ hray
  have hn : 0 < Module.finrank ℝ E := by omega
  have : NeZero (Module.finrank ℝ E) := ⟨Nat.pos_iff_ne_zero.mp hn⟩
  set r₀ := RicciFlow.Geometry.Comparison.curvatureVolumeChartRadius
    (Module.finrank ℝ E) v η' hη' with hr₀def
  have hr₀ : 0 < r₀ :=
    (RicciFlow.Geometry.Comparison.curvatureVolumeChartRadius_bounds hn hv hη').1
  set D := twoSplitConeChartDistanceConstant C.length with hDdef
  have hD0 : 0 < D := by
    have := C.length_pos
    rw [hDdef, twoSplitConeChartDistanceConstant]
    linarith
  refine ⟨s, min 1 (s * r₀ / D), hs, lt_min one_pos (by positivity), fun l hl hll₀ => ?_⟩
  have hl1 : l ≤ 1 := hll₀.trans (min_le_left _ _)
  have hlD : D * l ≤ s * r₀ := by
    have h := hll₀.trans (min_le_right _ _)
    rw [le_div_iff₀ hD0] at h
    linarith
  obtain ⟨q, hq, hev⟩ := hsv l hl hl1
  filter_upwards [hev, hD X y t C φ hφ α l hl hl1 q hq] with i hi hdist
  obtain ⟨hRm, hvol⟩ := hi
  obtain ⟨Φ, htgt, hΦ⟩ := exists_scaled_normal_chart_of_curvature_volume
    ((X (C.subsequence (φ i))).data.S.base.metric (t (C.subsequence (φ i))))
    (C.chart (φ i) (q i)) hs hv hη' hη'1 hRm hvol
  refine ⟨Φ, fun p hp => ?_, hΦ⟩
  rw [htgt]
  exact (hdist p hp).trans_le (ENNReal.ofReal_le_ofReal hlD)

/-! ## Assembly -/

/-- **Rescaled annulus charts over the vertex charts.** -/
theorem nSplitConeAnnulusChartsGen_of_vertexChart (k : ℕ)
    (hV : NSplitConeVertexChartStatementGen.{u} E k) :
    NSplitConeAnnulusChartsStatementGen.{u} E k := by
  intro hdim A X δ y hrows t ht C φ hφ α ρ hρ hray η hη
  set η' : ℝ := min (η / 100) (1 / 10) with hη'def
  have hη' : 0 < η' := lt_min (by positivity) (by norm_num)
  have hη'1 : η' ≤ 1 / 10 := min_le_right _ _
  have hη'η : η' ≤ η / 100 := min_le_left _ _
  obtain ⟨σ, l₀, hσ, hl₀, hVl⟩ :=
    hV hdim A X δ y hrows t ht C φ hφ α ρ hρ hray η' hη' (by linarith)
  set l : ℝ := min l₀ 1 with hldef
  have hl : 0 < l := lt_min hl₀ one_pos
  have hl1 : l ≤ 1 := min_le_right _ _
  have hll₀ : l ≤ l₀ := min_le_left _ _
  set ℓ := C.length with hℓdef
  set S := nSplitConeScale α l with hSdef
  set Box := nSplitConeChartBox k ℓ with hBoxdef
  have hBox : IsCompact Box :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  set K := S '' Box with hKdef
  have hK : IsCompact K := hBox.image (nSplitConeScale_contDiff α l).continuous
  have hKpos : K ⊆ {p | 0 < p.2.1} := by
    rintro _ ⟨p, hp, rfl⟩
    have hr : 1 / 4 ≤ p.2.1 := hp.2.1.1
    change 0 < l * p.2.1 + 0
    have := mul_pos hl (lt_of_lt_of_le (by norm_num) hr)
    linarith
  have hev1 := hVl l hl hll₀
  have hev2 := hφ.tendsto_atTop.eventually (C.exhausts K hK hKpos)
  have hev3 := hφ.tendsto_atTop.eventually
    (C.metric_converges K hK hKpos (l ^ 2 * (η / 4)) (by positivity))
  obtain ⟨i, ⟨Φ, hΦT, hΦd⟩, hdom, hmet⟩ := (hev1.and (hev2.and hev3)).exists
  let e₁ : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 2)) :=
    ((stdOrthonormalBasis ℝ E).reindex (finCongr hdim)).repr
  let e₂ : NSplitConeTarget k ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 2)) :=
    ((stdOrthonormalBasis ℝ (NSplitConeTarget k)).reindex
      (finCongr (finrank_nSplitConeTarget k))).repr
  let e : E ≃ₗᵢ[ℝ] NSplitConeTarget k := e₁.trans e₂.symm
  let Aop : E →L[ℝ] NSplitConeTarget k :=
    (σ / l) • (e.toLinearIsometry.toContinuousLinearMap)
  have hAop : ∀ z : E, ‖Aop z‖ = σ / l * ‖z‖ := by
    intro z
    simp only [Aop, FunLike.coe_smul, Pi.smul_apply, norm_smul,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.norm_map, Real.norm_eq_abs, abs_of_pos (div_pos hσ hl)]
  set Ψ : NSplitConeModel k → NSplitConeTarget k :=
    fun p => Aop (Φ.symm (C.chart (φ i) (S p))) with hΨdef
  -- periodicity
  have hper : ∀ p : NSplitConeModel k, Ψ (p.1 + ℓ, p.2) = Ψ p := by
    intro p
    exact congrArg (fun x => Aop (Φ.symm x)) (C.periodic (φ i) (S p))
  have hperZ : ∀ (z : ℤ) (p : NSplitConeModel k), Ψ (p.1 + z * ℓ, p.2) = Ψ p := by
    intro z p
    have hP : Function.Periodic (fun θ => Ψ (θ, p.2)) ℓ := fun θ => hper (θ, p.2)
    exact hP.int_mul z p.1
  -- the open box and smoothness on it
  set U₀ : Set (NSplitConeModel k) :=
    Ioo (-1) (ℓ + 1) ×ˢ Ioo (1 / 4) 4 ×ˢ Metric.ball 0 1 with hU₀def
  have hU₀ : IsOpen U₀ :=
    isOpen_Ioo.prod (isOpen_Ioo.prod Metric.isOpen_ball)
  have hU₀Box : U₀ ⊆ Box := by
    rintro p ⟨h1, h2, h3⟩
    exact ⟨Ioo_subset_Icc_self h1, Ioo_subset_Icc_self h2, Metric.ball_subset_closedBall h3⟩
  have hT : ∀ p ∈ Box, C.chart (φ i) (S p) ∈ Φ.symm.source := fun p hp => by
    simpa using hΦT p hp
  have hcK : ContMDiffOn 𝓘(ℝ, NSplitConeModel k) 𝓘(ℝ, E) ∞ (Φ.symm ∘ C.chart (φ i)) K :=
    Φ.symm.contMDiffOn.comp ((C.smooth (φ i)).mono hdom) (by
      rintro _ ⟨p, hp, rfl⟩
      exact hT p hp)
  have hFBox : ContDiffOn ℝ ∞ ((Φ.symm ∘ C.chart (φ i)) ∘ S) Box :=
    (contMDiffOn_iff_contDiffOn.mp hcK).comp (nSplitConeScale_contDiff α l).contDiffOn
      (fun p hp => ⟨p, hp, rfl⟩)
  have hΨeq : Ψ = Aop ∘ ((Φ.symm ∘ C.chart (φ i)) ∘ S) := rfl
  have hΨU₀ : ∀ p ∈ U₀, ContDiffAt ℝ 1 Ψ p := fun p hp => by
    rw [hΨeq]
    exact (Aop.contDiff.contDiffAt.comp p
      ((hFBox.mono hU₀Box).contDiffAt (hU₀.mem_nhds hp))).of_le (by norm_num)
  -- the derivative on the open box
  have hderiv : ∀ p ∈ U₀, ∀ v : NSplitConeModel k,
      fderiv ℝ Ψ p v = Aop (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm (C.chart (φ i) (S p))
        (mfderiv 𝓘(ℝ, NSplitConeModel k) 𝓘(ℝ, E) (C.chart (φ i)) (S p)
          (nSplitConeScaleDeriv k l v))) := by
    intro p hp v
    have hSK : S p ∈ K := ⟨p, hU₀Box hp, rfl⟩
    have hcd : MDifferentiableAt 𝓘(ℝ, NSplitConeModel k) 𝓘(ℝ, E) (C.chart (φ i)) (S p) :=
      ((C.smooth (φ i)).mdifferentiableOn (by simp) (S p) (hdom hSK)).mdifferentiableAt
        ((C.openDomain_open (φ i)).mem_nhds (hdom hSK))
    have hsd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm (C.chart (φ i) (S p)) :=
      Φ.symm.mdifferentiableAt (by simp) (hT p (hU₀Box hp))
    have h1 := hsd.hasMFDerivAt.comp (S p) hcd.hasMFDerivAt
    rw [hasMFDerivAt_iff_hasFDerivAt] at h1
    have h2 := (Aop.hasFDerivAt.comp p (h1.comp p (nSplitConeScale_hasFDerivAt α l p)))
    rw [hΨeq, h2.fderiv]
    rfl
  -- the periodic open neighbourhood
  have hℓ := C.length_pos
  let T : ℤ → NSplitConeModel k → NSplitConeModel k := fun z p => (p.1 + z * ℓ, p.2)
  have hTc : ∀ z, ContDiff ℝ 1 (T z) := fun z =>
    (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  have hfund : ∀ p ∈ nSplitConeUnitAnnulus k,
      T (-toIcoDiv hℓ 0 p.1) p ∈ U₀ := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := hp
    have hmod := toIcoMod_mem_Ico hℓ 0 p.1
    have heq : p.1 + ((-toIcoDiv hℓ 0 p.1 : ℤ) : ℝ) * ℓ = toIcoMod hℓ 0 p.1 := by
      rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
      push_cast
      ring
    refine ⟨?_, ?_, ?_⟩
    · change p.1 + ((-toIcoDiv hℓ 0 p.1 : ℤ) : ℝ) * ℓ ∈ Ioo (-1) (ℓ + 1)
      rw [heq]
      exact ⟨by linarith [hmod.1], by linarith [hmod.2]⟩
    · change p.2.1 ∈ Ioo (1 / 4) 4
      exact ⟨by linarith, by linarith⟩
    · change p.2.2 ∈ Metric.ball 0 1
      exact mem_ball_zero_iff.mpr (lt_of_le_of_lt h3 (by norm_num))
  refine ⟨Ψ, hper, ⋃ z : ℤ, T z ⁻¹' U₀,
    isOpen_iUnion fun z => hU₀.preimage (hTc z).continuous,
    fun p hp => mem_iUnion.mpr ⟨_, hfund p hp⟩, ?_, ?_⟩
  · intro p hp
    obtain ⟨z, hz⟩ := mem_iUnion.mp hp
    have hfun : Ψ = Ψ ∘ T z := funext fun x => (hperZ z x).symm
    have h := (hΨU₀ (T z p) hz).comp p (hTc z).contDiffAt
    rw [← hfun] at h
    exact h.contDiffWithinAt
  · intro p hp v
    set z : ℤ := -toIcoDiv hℓ 0 p.1 with hzdef
    set a : NSplitConeModel k := ((z : ℝ) * ℓ, 0) with hadef
    have hpa : p + a = T z p := Prod.ext rfl (add_zero p.2)
    have hΨa : (fun x => Ψ (x + a)) = Ψ := by
      funext x
      have : x + a = T z x := Prod.ext rfl (add_zero x.2)
      rw [this]
      exact hperZ z x
    have hfd : fderiv ℝ Ψ p = fderiv ℝ Ψ (p + a) := by
      conv_lhs => rw [← hΨa]
      exact fderiv_comp_add_right a
    have hp' : p + a ∈ U₀ := by rw [hpa]; exact hfund p hp
    have hp2 : (p + a).2 = p.2 := by rw [hpa]
    have hQ : nSplitConeQuadratic p v = nSplitConeQuadratic (p + a) v := by
      simp only [nSplitConeQuadratic, hp2]
    obtain ⟨hr1, hr2, -⟩ := hp
    rw [hfd, hderiv (p + a) hp' v, hQ]
    set x := C.chart (φ i) (S (p + a)) with hxdef
    have hx : x ∈ Φ.target := hΦT (p + a) (hU₀Box hp')
    set w : E := mfderiv 𝓘(ℝ, NSplitConeModel k) 𝓘(ℝ, E) (C.chart (φ i)) (S (p + a))
      (nSplitConeScaleDeriv k l v) with hwdef
    set z' : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm x w with hz'def
    erw [hAop z']
    have hinv := PartialDiffeomorph.mfderiv_apply_mfderiv_symm Φ hx w
    have hzs : Φ.symm x ∈ Φ.source := Φ.toPartialEquiv.map_target hx
    have hx' : Φ (Φ.symm x) = x := Φ.toPartialEquiv.right_inv hx
    obtain ⟨hlo, hhi⟩ := hΦd _ hzs z'
    rw [hinv, hx'] at hlo hhi
    have hm := hmet (S (p + a)) ⟨p + a, hU₀Box hp', rfl⟩ (nSplitConeScaleDeriv k l v)
    rw [nSplitConeQuadratic_scale] at hm
    have hLv := norm_nSplitConeScaleDeriv_le hl.le hl1 v
    have hN : l ^ 2 * (η / 4) * ‖nSplitConeScaleDeriv k l v‖ ^ 2 ≤
        l ^ 2 * (η / 4) * ‖v‖ ^ 2 := by
      gcongr
    have hr0 : 0 ≤ (p + a).2.1 := by rw [hp2]; linarith
    have hr2' : (p + a).2.1 ≤ 2 := by rw [hp2]; exact hr2
    rw [mul_pow]
    exact twoSplitCone_distortion_arith hη hη'.le hη'1 hη'η hσ hl (sq_nonneg _)
      (nSplitConeQuadratic_nonneg _ _) (nSplitConeQuadratic_le_seven hr0 hr2' v) hlo hhi
      (hm.trans hN)

/-- **Rescaled annulus charts** (`NSplitConeAnnulusChartsStatementGen`). -/
theorem nSplitConeAnnulusChartsGen (k : ℕ) : NSplitConeAnnulusChartsStatementGen.{u} E k :=
  nSplitConeAnnulusChartsGen_of_vertexChart k
    (nSplitConeVertexChartGen_of_children k (nSplitConeRayNoncollapseGen k)
      (nSplitConeChartDistanceGen k))

/-- **Floor chords, dimension `n`** (`NSplitConeFloorChordsStatementGen`). -/
theorem nSplitConeFloorChordsGen (n : ℕ) : NSplitConeFloorChordsStatementGen.{u} E n :=
  nSplitConeFloorChordsGen_of_charts n (nSplitConeAnnulusChartsGen (n - 2))

end RicciFlow.Bamler.Structure
