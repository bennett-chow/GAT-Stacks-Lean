/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastSliceHessianDecayGenProof

/-! # The Gram matrix at the past slice, in dimension `n` (child A2c)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7128–7135), with `Prop_properties_splitting_map`. Job J87.

This file proves child A2c of `CentredPastLinearCoordinatesGenSplit.lean`,
`CentredPastSliceGramStatementGen E n`, for every `n`: `centredPastSliceGramGen`. It ports the
`n = 4` chain

* `centredSplittingChartL2Decay_of_children'` (`CentredChartJetComparisonPrime.lean:108`),
  Gram half: here `CentredSplittingChartGramL2DecayStatementGen`, proved by
  `centredSplittingChartGramL2DecayGen` over the proved Gen children
  `centredChartKernelFloorGen` and `centredChartJetComparisonGen'`, with the row estimates
  `row_conjugate_estimatesGen` and the chart ellipticity `eventually_chart_ellipticGen` of
  `CentredPastSliceHessianDecayGenProof.lean` (J77);
* `centredPastSliceGramL2Decay_of_splittingL2` (`CentredFlatCoreSplittingL2.lean:528`) and
  `centredPastSliceGram_of_children` (`CentredFlatCoreGramPoleProof.lean:208`), merged: the
  uniform decay of the slice Gram error on `{-1/16} × B̄(0, 0)` (`eventually_spatialGram_leGen`)
  is read off directly at the centre `0`, without passing through the slice `L²` norm or A2a.

The jet bounds come from `centredForwardJointJetBoundsGen` (J59) on the two-sided window given
by `forwardFlatChartsGen`. `WorkingAssumptionStatement E 2` is not used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.ChartKernelTransfer RicciFlow.Analysis.Heat.ParabolicInterior
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace RicciFlow.Analysis

/-- **Uniform decay of a spatial Gram entry from space-time `L²` decay** (joint `C²` bounds),
on `ℝ × ℝⁿ`. Port of `eventually_spatialGram_le` (`E4 ↦ ℝⁿ`). -/
theorem eventually_spatialGram_leGen {n : ℕ} {u v : ℕ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {O Q W K S : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {ρ₀ C : ℝ} (c : ℝ) (hO : IsOpen O) (hWO : W ⊆ O) (hWQ : W ⊆ Q) (hWm : MeasurableSet W)
    (hWS : W ⊆ S) (hρ₀ : 0 < ρ₀) (hKW : ∀ x ∈ K, ball x ρ₀ ⊆ W)
    (hu : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (u i) O) (hv : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (v i) O)
    (hb : ∀ᶠ i in atTop, ∀ q ∈ Q,
      ‖iteratedFDeriv ℝ 1 (u i) q‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 (u i) q‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 1 (v i) q‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 (v i) q‖ ≤ C)
    (hL2 : Tendsto (fun i => ∫⁻ q in S, ENNReal.ofReal ((inner ℝ
      (gradient (fun x => u i (q.1, x)) q.2) (gradient (fun x => v i (q.1, x)) q.2) - c) ^ 2))
      atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in atTop, ∀ q ∈ K,
      |inner ℝ (spatialGradient (u i) q) (spatialGradient (v i) q) - c| ≤ ε := by
  have : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin n))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hat : ∀ᶠ i in atTop, ∀ q ∈ W, ContDiffAt ℝ 2 (u i) q ∧ ContDiffAt ℝ 2 (v i) q := by
    filter_upwards [hu, hv] with i hui hvi q hq
    exact ⟨(hui.contDiffAt (hO.mem_nhds (hWO hq))).of_le (by simp),
      (hvi.contDiffAt (hO.mem_nhds (hWO hq))).of_le (by simp)⟩
  have key := eventually_norm_le_of_lintegral_sq_thick volume (L := C * C + C * C) hρ₀ hKW
    (f := fun i q => inner ℝ (spatialGradient (u i) q) (spatialGradient (v i) q) - c) ?_ ?_ ?_ hε
  · filter_upwards [key] with i hi q hq
    simpa only [Real.norm_eq_abs] using hi q hq
  · filter_upwards [hat] with i hi q hq
    exact (spatialGram_fderiv_le c (hi q hq).1 (hi q hq).2).1
  · filter_upwards [hat, hb] with i hi hbi q hq
    obtain ⟨b1u, b2u, b1v, b2v⟩ := hbi q (hWQ hq)
    have hC : 0 ≤ C := (norm_nonneg _).trans b1u
    refine (spatialGram_fderiv_le c (hi q hq).1 (hi q hq).2).2.trans ?_
    exact add_le_add (mul_le_mul b1u b2v (norm_nonneg _) hC)
      (mul_le_mul b2u b1v (norm_nonneg _) hC)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL2
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hat] with i hi
    calc ∫⁻ q in W, ENNReal.ofReal
          (‖inner ℝ (spatialGradient (u i) q) (spatialGradient (v i) q) - c‖ ^ 2)
        = ∫⁻ q in W, ENNReal.ofReal ((inner ℝ (gradient (fun x => u i (q.1, x)) q.2)
            (gradient (fun x => v i (q.1, x)) q.2) - c) ^ 2) := by
          refine setLIntegral_congr_fun hWm fun q hq => ?_
          rw [gradient_slice_eq ((hi q hq).1.differentiableAt (by norm_num)),
            gradient_slice_eq ((hi q hq).2.differentiableAt (by norm_num)),
            Real.norm_eq_abs, sq_abs]
      _ ≤ _ := lintegral_mono_set hWS

end RicciFlow.Analysis

universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

open RicciFlow.Analysis

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The space-time chart `L²` decay of the Gram errors (Gen) -/

variable (E) in
/-- **Space-time chart `L²` decay of the splitting Gram errors, in dimension `n`** (Gram half
of `CentredSplittingChartL2DecayStatement`, `Prop_properties_splitting_map`, TeX lines
7128–7135). Rows `CentredSplitRowsGen n Φ` (any floor pack), centred charts from `ℝⁿ` with flat
convergence on `[-1/8, 1/8]`. For every `η > 0`, radius `R` and `j, k`, with
`Yᵢ(σ, x) = Bᵢ (yᵢ - yᵢ(pᵢ, sᵢ))(sᵢ + σ, χᵢ x)`, the Lebesgue integral over
`[-1/8, -η] × B(0, R)` of `(⟪∇ₓ Yⱼ, ∇ₓ Yₖ⟫ - δⱼₖ)²` tends to `0`. Proved below
(`centredSplittingChartGramL2DecayGen`). -/
def CentredSplittingChartGramL2DecayStatementGen (n : ℕ)
    (Φ : FiberFloorPack.{u} E (n - 2)) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ),
  CentredSplitRowsGen n Φ A X y s p B δ D →
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X (φ i)).data.M),
  CentredChartsRegularGen (fun i => X (φ i)) n (fun i => p (φ i)) U χ →
  FlatWindowConvergesGen (fun i => X (φ i)) n (fun i => s (φ i)) χ (-1 / 8) (1 / 8) →
    ∀ (η R : ℝ), 0 < η → ∀ j k : Fin (n - 2),
      Tendsto (fun i => ∫⁻ q in Icc (-1 / 8 : ℝ) (-η) ×ˢ
          ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ENNReal.ofReal ((inner ℝ
          (gradient (fun x => forwardChartCoordGen B y s p φ χ i j (q.1, x)) q.2)
          (gradient (fun x => forwardChartCoordGen B y s p φ χ i k (q.1, x)) q.2) -
            (if j = k then 1 else 0)) ^ 2))
        atTop (𝓝 0)

/-- **`CentredSplittingChartGramL2DecayStatementGen`, proved** (every `n`, every floor pack).
The Gram half of the proof of `centredSplittingChartL2Decay_of_children'`, over the proved Gen
kernel floor `centredChartKernelFloorGen` and jet comparison `centredChartJetComparisonGen'`:
the chart transfer bounds the chart integral at each time by the conjugate integral of
`2 (G - δ)² + 2 εᵢ² (8 + 4 (Gⱼⱼ - 1)² + 4 (Gₖₖ - 1)²)`, which the row Gram estimates bound by
`2 bᵢ + 2 εᵢ² (8 + 8 bᵢ)`. -/
theorem centredSplittingChartGramL2DecayGen (n : ℕ) (Φ : FiberFloorPack.{u} E (n - 2)) :
    CentredSplittingChartGramL2DecayStatementGen.{u} E n Φ := by
  intro hdim hn A X y s p B δ D hrows φ hφ U χ hch hflat η R hη j k
  have hδ0 := hrows.tol_pos
  have hδ := hrows.tol_tendsto
  have hδ1 := hrows.tol_le
  have hreg := hrows.regular
  have hks := hrows.kernel_start
  have hXt := hrows.pole_after
  have hsplit := hrows.split
  set η' : ℝ := min η (1 / 16) with hη'def
  have hη' : 0 < η' := lt_min hη (by norm_num)
  have hη'1 : η' ≤ 1 / 16 := min_le_right _ _
  set W : Set ℝ := Icc (-1 / 8 : ℝ) (-η') with hWdef
  have hWsub : Icc (-1 / 8 : ℝ) (-η) ×ˢ ball (0 : EuclideanSpace ℝ (Fin n)) R ⊆
      W ×ˢ ball (0 : EuclideanSpace ℝ (Fin n)) R :=
    prod_mono (Icc_subset_Icc le_rfl (neg_le_neg (min_le_left _ _))) Subset.rfl
  have hvolW : volume W ≤ ENNReal.ofReal (1 / 8) := by
    rw [hWdef, Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  -- the two children
  obtain ⟨c₀, hc₀, hfl⟩ := centredChartKernelFloorGen n hdim hn A X s p δ hδ0 hδ hδ1 hreg hks
    hXt hrows.entropy_lower hrows.centre_radius φ hφ U χ hch hflat η' R hη'
  have hreg1 : ∀ i, Icc (s (φ i) - 1) (s (φ i) + 1) ⊆ (X (φ i)).domain.regular := by
    intro i
    have hs := splittingStart_le_sub_hundred (T := s (φ i)) (hδ0 (φ i)) (hδ1 (φ i))
    exact (Icc_subset_Icc (by linarith) (by linarith)).trans (hreg (φ i))
  obtain ⟨_C, -, ε, -, hεt, hjt⟩ := centredChartJetComparisonGen' n hdim (fun i => X (φ i))
    (fun i => s (φ i)) (fun i => p (φ i)) U χ hreg1 hch hflat R
  have hell := eventually_chart_ellipticGen hflat R
  have hδφ : Tendsto (fun i => δ (φ i)) atTop (𝓝 0) := hδ.comp hφ.tendsto_atTop
  have hsmall : ∀ᶠ i in atTop, 2 * δ (φ i) ≤ η' ^ 2 / 32 := by
    filter_upwards [hδφ.eventually (eventually_le_nhds (by positivity : (0 : ℝ) < η' ^ 2 / 64))]
      with i hi
    linarith
  -- the chart transfer
  set Cst : ℝ≥0∞ := chartAreaConst E (1 / 2) * (ENNReal.ofReal c₀)⁻¹ with hCstdef
  have hCst : Cst ≠ ⊤ := ENNReal.mul_ne_top (chartAreaConst_ne_top (by norm_num))
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc₀).ne')
  have htr : ∀ᶠ i in atTop, ∀ σ ∈ W, ∀ f : (X (φ i)).data.M → ℝ≥0∞,
      ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, f (χ i x) ≤ Cst * ∫⁻ y, f y
        ∂conjugateKernelMeasure (X (φ i)).data.S.base.metric (X (φ i)).kernel (s (φ i))
          (p (φ i)) (s (φ i) + σ) := by
    filter_upwards [hch.2.1 _ (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R), hell,
      hfl] with i hKU hel hfli σ hσ f
    have hK : IsCompact (χ i '' closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
      (isCompact_closedBall _ _).image_of_continuousOn ((hch.2.2 i).1.continuousOn.mono hKU)
    have hlt : s (φ i) + σ < s (φ i) := by linarith [hσ.2]
    rw [conjugateKernelMeasure_of_lt _ _ hlt]
    calc ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, f (χ i x)
        ≤ ∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin n)) R, f (χ i x) :=
          lintegral_mono_set ball_subset_closedBall
      _ ≤ chartAreaConst E (1 / 2) * ∫⁻ y in χ i '' closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
            f y ∂riemannianVolumeMeasure 𝓘(ℝ, E) (X (φ i)).data.M
              ((X (φ i)).data.S.base.metric (s (φ i) + σ)) :=
          setLIntegral_comp_le_chartAreaConst hdim (by norm_num) _ (χ i) (hch.1 i).1
            (isCompact_closedBall _ _) hKU ((hch.2.2 i).1.of_le (by exact_mod_cast le_top))
            ((hch.2.2 i).2.1.mono hKU)
            (fun x hx v => hel σ ⟨hσ.1, by linarith [hσ.2]⟩ x hx v) f
      _ ≤ chartAreaConst E (1 / 2) * ((ENNReal.ofReal c₀)⁻¹ * ∫⁻ y, f y
            ∂(sliceVolume (X (φ i)).data.S.base.metric (s (φ i) + σ)).withDensity
              fun y => ENNReal.ofReal
                ((X (φ i)).kernel (p (φ i)) (s (φ i)) y (s (φ i) + σ))) := by
          gcongr
          exact setLIntegral_le_inv_mul_withDensity _ hK hc₀
            (by rintro _ ⟨x, hx, rfl⟩; exact hfli σ hσ x hx) f
      _ = _ := by rw [hCstdef, mul_assoc]
  -- the Gram tolerance
  set b : ℕ → ℝ := fun i => Real.sqrt (9 * (2 * δ (φ i)) / η') * (3 : ℝ) ^ η'⁻¹ with hbdef
  have hb : Tendsto b atTop (𝓝 0) := by
    have h := ((((hδφ.const_mul 2).const_mul 9).div_const η').sqrt).mul_const
      ((3 : ℝ) ^ η'⁻¹)
    simpa using h
  -- the Gram bound
  have hGram : ∀ᶠ i in atTop,
      ∫⁻ q in W ×ˢ ball (0 : EuclideanSpace ℝ (Fin n)) R, ENNReal.ofReal ((inner ℝ
        (gradient (fun x => forwardChartCoordGen B y s p φ χ i j (q.1, x)) q.2)
        (gradient (fun x => forwardChartCoordGen B y s p φ χ i k (q.1, x)) q.2) -
          (if j = k then 1 else 0)) ^ 2) ≤
      Cst * ENNReal.ofReal (2 * b i + 2 * ε i ^ 2 * (8 + 8 * b i)) * ENNReal.ofReal (1 / 8) := by
    filter_upwards [hsmall, htr, hjt] with i hi htri hjti
    obtain ⟨-, hs⟩ := row_conjugate_estimatesGen (X (φ i)) (p (φ i))
      (centredCoordsGen B y s p φ i) (hδ0 _) hη' hη'1 hi (hreg _) (hks _)
      (hXt _) (hsplit _)
    set Tt := s (φ i) with hTt
    set g := (X (φ i)).data.S.base.metric with hg
    set Yc := centredCoordsGen B y s p φ i with hYc
    have hpt : ∀ σ ∈ W, ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, ENNReal.ofReal ((inner ℝ
        (gradient (fun x => Yc j (Tt + σ) (χ i x)) x)
        (gradient (fun x => Yc k (Tt + σ) (χ i x)) x) - (if j = k then 1 else 0)) ^ 2) ≤
        Cst * ENNReal.ofReal (2 * b i + 2 * ε i ^ 2 * (8 + 8 * b i)) := by
      intro σ hσ
      have hsW : Tt + σ ∈ Icc (Tt - 1 / 8) (Tt - η') := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
      obtain ⟨hprob, hsm, -, hgc, hgb⟩ := hs _ hsW
      set t := Tt + σ with htdef
      let G : Fin (n - 2) → Fin (n - 2) → (X (φ i)).data.M → ℝ := fun a c x =>
        (g t).inner x (gradientFun (g t) (Yc a t) x) (gradientFun (g t) (Yc c t) x)
      have hjj : ∫ x, (G j j x - 1) ^ 2
          ∂conjugateKernelMeasure g (X (φ i)).kernel Tt (p (φ i)) t ≤ b i := by
        simpa only [eq_self_iff_true, ite_true] using hgb j j
      have hkk : ∫ x, (G k k x - 1) ^ 2
          ∂conjugateKernelMeasure g (X (φ i)).kernel Tt (p (φ i)) t ≤ b i := by
        simpa only [eq_self_iff_true, ite_true] using hgb k k
      calc ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, ENNReal.ofReal ((inner ℝ
            (gradient (fun x => Yc j t (χ i x)) x)
            (gradient (fun x => Yc k t (χ i x)) x) - (if j = k then 1 else 0)) ^ 2)
          ≤ ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, ENNReal.ofReal
              (2 * (G j k (χ i x) - if j = k then 1 else 0) ^ 2 + 2 * ε i ^ 2 *
                (8 + 4 * (G j j (χ i x) - 1) ^ 2 + 4 * (G k k (χ i x) - 1) ^ 2)) :=
            setLIntegral_mono' measurableSet_ball fun x hx => ENNReal.ofReal_le_ofReal
              (gram_sq_le_of_abs_le
                (hjti σ ⟨hσ.1, by linarith [hσ.2]⟩ x hx _ _ (hsm j) (hsm k)).2)
        _ ≤ Cst * ∫⁻ y, ENNReal.ofReal
              (2 * (G j k y - if j = k then 1 else 0) ^ 2 + 2 * ε i ^ 2 *
                (8 + 4 * (G j j y - 1) ^ 2 + 4 * (G k k y - 1) ^ 2))
              ∂conjugateKernelMeasure g (X (φ i)).kernel Tt (p (φ i)) t :=
            htri σ hσ fun y => ENNReal.ofReal
              (2 * (G j k y - if j = k then 1 else 0) ^ 2 + 2 * ε i ^ 2 *
                (8 + 4 * (G j j y - 1) ^ 2 + 4 * (G k k y - 1) ^ 2))
        _ ≤ _ := mul_le_mul_right (lintegral_gram_sq_le _ ((hgc j k).sub continuous_const)
              ((hgc j j).sub continuous_const) ((hgc k k).sub continuous_const) (hgb j k) hjj
              hkk) _
    calc ∫⁻ q in W ×ˢ ball (0 : EuclideanSpace ℝ (Fin n)) R, ENNReal.ofReal ((inner ℝ
          (gradient (fun x => forwardChartCoordGen B y s p φ χ i j (q.1, x)) q.2)
          (gradient (fun x => forwardChartCoordGen B y s p φ χ i k (q.1, x)) q.2) -
            (if j = k then 1 else 0)) ^ 2)
        ≤ ∫⁻ σ in W, ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, ENNReal.ofReal ((inner ℝ
            (gradient (fun x => Yc j (Tt + σ) (χ i x)) x)
            (gradient (fun x => Yc k (Tt + σ) (χ i x)) x) - (if j = k then 1 else 0)) ^ 2) :=
          setLIntegral_prod_le_iter W (ball (0 : EuclideanSpace ℝ (Fin n)) R) _
      _ ≤ ∫⁻ _ in W, Cst * ENNReal.ofReal (2 * b i + 2 * ε i ^ 2 * (8 + 8 * b i)) :=
          setLIntegral_mono' measurableSet_Icc hpt
      _ = Cst * ENNReal.ofReal (2 * b i + 2 * ε i ^ 2 * (8 + 8 * b i)) * volume W :=
          setLIntegral_const _ _
      _ ≤ _ := mul_le_mul_right hvolW _
  -- the limit
  have hr3 : Tendsto (fun i => ENNReal.ofReal (2 * b i + 2 * ε i ^ 2 * (8 + 8 * b i))) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun i => 2 * b i) atTop (𝓝 (2 * 0)) := hb.const_mul 2
    have h2 : Tendsto (fun i => 8 + 8 * b i) atTop (𝓝 (8 + 8 * 0)) :=
      (hb.const_mul 8).const_add 8
    have h3 : Tendsto (fun i => 2 * ε i ^ 2) atTop (𝓝 (2 * 0 ^ 2)) := (hεt.pow 2).const_mul 2
    have h4 : Tendsto (fun i => 2 * b i + 2 * ε i ^ 2 * (8 + 8 * b i)) atTop
        (𝓝 (2 * 0 + 2 * 0 ^ 2 * (8 + 8 * 0))) := h1.add (h3.mul h2)
    have h := ENNReal.tendsto_ofReal h4
    simpa using h
  have hU2 : Tendsto (fun i => Cst * ENNReal.ofReal (2 * b i + 2 * ε i ^ 2 * (8 + 8 * b i)) *
      ENNReal.ofReal (1 / 8)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun i => Cst * ENNReal.ofReal (2 * b i + 2 * ε i ^ 2 * (8 + 8 * b i)))
        atTop (𝓝 (Cst * 0)) := ENNReal.Tendsto.const_mul hr3 (Or.inr hCst)
    have h : Tendsto (fun i => Cst * ENNReal.ofReal (2 * b i + 2 * ε i ^ 2 * (8 + 8 * b i)) *
        ENNReal.ofReal (1 / 8)) atTop (𝓝 (Cst * 0 * ENNReal.ofReal (1 / 8))) :=
      ENNReal.Tendsto.mul_const h2 (Or.inr ENNReal.ofReal_ne_top)
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU2
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hGram] with i hi
  exact (lintegral_mono_set hWsub).trans hi

/-! ## The past slice: the Gram matrix at the centre -/

/-- **Child A2c (Gen) over the space-time Gram `L²` decay.** `forwardFlatChartsGen` gives the
two-sided window; the `L²` child on `[-1/8, -1/32] × B(0, 1)` and the first and second joint
derivative bounds of `centredForwardJointJetBoundsGen` give uniform decay of the spatial Gram
error on `{-1/16} × B̄(0, 0)` (`eventually_spatialGram_leGen`); at `(-1/16, 0)` the spatial
gradients are the Euclidean gradients of the past chart coordinates at `0`. Port of
`centredPastSliceGramL2Decay_of_splittingL2` and `centredPastSliceGram_of_children`. -/
theorem centredPastSliceGramGen_of_gramL2 (n : ℕ)
    (hL2 : CentredSplittingChartGramL2DecayStatementGen.{u} E n (fiberFloorGen (n - 2))) :
    CentredPastSliceGramStatementGen.{u} E n := by
  intro hdim hn _hWA A X y s p B δ D hrows φ hφ U χ hreg hflat j k
  have hT : ∀ i, splittingStart (s i) (δ i) 1 ≤ s i - 100 :=
    fun i => splittingStart_le_sub_hundred (hrows.tol_pos i) (hrows.tol_le i)
  have hreg3 : ∀ i, Icc (s (φ i) - 3) (s (φ i) + 3) ⊆ (X (φ i)).domain.regular :=
    fun i t ht => hrows.regular (φ i) ⟨by linarith [hT (φ i), ht.1], by linarith [ht.2]⟩
  have hflat2 := (forwardFlatChartsGen n hdim hn (fun i => X (φ i)) (fun i => s (φ i))
    (fun i => p (φ i)) U χ hreg3 hreg hflat).1
  have hJJ := centredForwardJointJetBoundsGen n (fiberFloorGen (n - 2)) hdim A X y s p B δ D
    hrows φ hφ U χ hreg hflat2
  have hC' := hL2 hdim hn A X y s p B δ D hrows φ hφ U χ hreg hflat2
  have hR0 : (0 : ℝ) ≤ ((0 : ℕ) : ℝ) := by simp
  obtain ⟨hsj, hbj⟩ := hJJ 0 j
  obtain ⟨hsk, hbk⟩ := hJJ 0 k
  obtain ⟨C1j, hC1j⟩ := hbj 1
  obtain ⟨C2j, hC2j⟩ := hbj 2
  obtain ⟨C1k, hC1k⟩ := hbk 1
  obtain ⟨C2k, hC2k⟩ := hbk 2
  set C := max (max C1j C2j) (max C1k C2k) with hCdef
  have hb : ∀ᶠ i in atTop, ∀ q ∈ Icc (-1 / 10 : ℝ) (1 / 10) ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin n)) ((0 : ℕ) + 1),
      ‖iteratedFDeriv ℝ 1 (forwardChartCoordGen B y s p φ χ i j) q‖ ≤ C ∧
      ‖iteratedFDeriv ℝ 2 (forwardChartCoordGen B y s p φ χ i j) q‖ ≤ C ∧
      ‖iteratedFDeriv ℝ 1 (forwardChartCoordGen B y s p φ χ i k) q‖ ≤ C ∧
      ‖iteratedFDeriv ℝ 2 (forwardChartCoordGen B y s p φ χ i k) q‖ ≤ C := by
    filter_upwards [hC1j, hC2j, hC1k, hC2k] with i a b c d q hq
    exact ⟨(a q hq).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (b q hq).trans ((le_max_right _ _).trans (le_max_left _ _)),
      (c q hq).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (d q hq).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hU := eventually_spatialGram_leGen (if j = k then 1 else 0)
    (u := fun i => forwardChartCoordGen B y s p φ χ i j)
    (v := fun i => forwardChartCoordGen B y s p φ χ i k)
    (isOpen_Ioo.prod isOpen_ball) (pastWindow_subset_smoothGen 0) (pastWindow_subset_boundGen 0)
    (measurableSet_Ioo.prod measurableSet_ball) (pastWindow_subset_childGen 0)
    (by norm_num) (pastSlice_ball_subsetGen hR0) hsj hsk hb
    (hC' (1 / 32) ((0 : ℕ) + 1) (by norm_num) j k) (half_pos hε)
  filter_upwards [hU, hsj, hsk] with i hi hsji hski
  have hxO : ((-1 / 16 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) ∈ Ioo (-1 / 9 : ℝ) (1 / 9) ×ˢ
      ball (0 : EuclideanSpace ℝ (Fin n)) ((0 : ℕ) + 2) := by
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    rw [mem_ball_zero_iff, norm_zero]
    norm_num
  have hDj := (hsji.contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds hxO)).differentiableAt
    (by simp)
  have hDk := (hski.contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds hxO)).differentiableAt
    (by simp)
  rw [pastChartCoordGen_eq_forward, pastChartCoordGen_eq_forward, gradient_slice_eq hDj,
    gradient_slice_eq hDk, Real.dist_eq]
  have h0 : ((-1 / 16 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) ∈
      ({-1 / 16} : Set ℝ) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin n)) 0 :=
    ⟨rfl, mem_closedBall_self le_rfl⟩
  exact (hi _ h0).trans_lt (half_lt_self hε)

/-- **Child A2c (Gen), proved for every `n`: the Gram matrix at the centre.** -/
theorem centredPastSliceGramGen (n : ℕ) : CentredPastSliceGramStatementGen.{u} E n :=
  centredPastSliceGramGen_of_gramL2 n
    (centredSplittingChartGramL2DecayGen n (fiberFloorGen (n - 2)))

end RicciFlow.Bamler.Structure
