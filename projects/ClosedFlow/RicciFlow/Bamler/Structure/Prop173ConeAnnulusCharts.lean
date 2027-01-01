/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173ConeFloorChords
import RicciFlow.Geometry.Comparison.CurvatureVolumeChart
import RicciFlow.Geometry.Curvature.Metric.NormScaling
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MetricCompleteness
import DifferentialGeometry.Geometry.Metric.Completeness.ConnectedComponent
import RicciFlow.Bamler.Structure.PotentialSublevelEntropy
import RicciFlow.Bamler.Entropy.NashDoubling
import RicciFlow.Bamler.Volume.Noncollapse
import RicciFlow.Geometry.Curvature.Metric.NormConversion
import RicciFlow.Geometry.Metric.ExplicitPathLength

/-! # Rescaled annulus charts for the cone-link test in Proposition 17.3

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Prop_eps_reg_codim_4_weaker` (~7332), and
the project notes, "Small annuli on the selected fibers".

The frozen `TwoSplitConeAnnulusChartsStatement` is reduced here to one Ricci flow child,
`TwoSplitConeVertexChartStatement`: at the cone scale `λ` around the point `(α, β)` of the
vertex line, a late row carries a partial diffeomorphism `Φ` from a Euclidean domain whose
target contains the chart image of the rescaled annulus box and whose derivative is
`σ (1 ± η')`-conformal for the row metric (rescaled normal coordinates at a ray point).

Proved here: the rescaling `S_λ (θ, r, u) = (θ, λ r, (α, β) + λ u)`, the periodic open
neighbourhood of the annulus, and the derivative estimate for
`Ψ = (σ / λ) e (Φ⁻¹ (chart (S_λ p)))` with a linear isometry `e : E ≃ ℝ⁴`.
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

/-- The cone rescaling `(θ, r, u) ↦ (θ, λ r, (α, β) + λ u)` about the vertex point `(α, β)`. -/
def twoSplitConeScale (α β l : ℝ) (p : TwoSplitConeModel) : TwoSplitConeModel :=
  (p.1, l • p.2 + (0, α, β))

/-- The compact box `θ ∈ [-1, ℓ + 1]`, `1/4 ≤ r ≤ 4`, `|u₁|, |u₂| ≤ 1` around one period of
the unit annulus. -/
def twoSplitConeChartBox (ℓ : ℝ) : Set TwoSplitConeModel :=
  Icc (-1) (ℓ + 1) ×ˢ Icc (1 / 4) 4 ×ˢ Icc (-1) 1 ×ˢ Icc (-1) 1

/-- The derivative `(v_θ, v_r, v_u) ↦ (v_θ, λ v_r, λ v_u)` of the rescaling. -/
def twoSplitConeScaleDeriv (l : ℝ) : TwoSplitConeModel →L[ℝ] TwoSplitConeModel :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).prod (l • ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))

theorem twoSplitConeScale_hasFDerivAt (α β l : ℝ) (p : TwoSplitConeModel) :
    HasFDerivAt (twoSplitConeScale α β l) (twoSplitConeScaleDeriv l) p := by
  have h := ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt (x := p)).prodMk
    (((l • ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt (x := p)).add_const
      ((0 : ℝ), α, β))
  exact h

theorem twoSplitConeScale_contDiff (α β l : ℝ) : ContDiff ℝ ∞ (twoSplitConeScale α β l) := by
  unfold twoSplitConeScale
  fun_prop

theorem twoSplitConeQuadratic_scale (α β l : ℝ) (p v : TwoSplitConeModel) :
    twoSplitConeQuadratic (twoSplitConeScale α β l p) (twoSplitConeScaleDeriv l v) =
      l ^ 2 * twoSplitConeQuadratic p v := by
  simp only [twoSplitConeQuadratic, twoSplitConeScale, twoSplitConeScaleDeriv,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', FunLike.coe_smul,
    ContinuousLinearMap.coe_snd', Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    smul_eq_mul]
  ring

theorem norm_twoSplitConeScaleDeriv_le {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (v : TwoSplitConeModel) : ‖twoSplitConeScaleDeriv l v‖ ≤ ‖v‖ := by
  have h : twoSplitConeScaleDeriv l v = (v.1, l • v.2) := rfl
  rw [h, Prod.norm_def, Prod.norm_def (x := v), norm_smul, Real.norm_of_nonneg hl0]
  exact max_le_max le_rfl (mul_le_of_le_one_left (norm_nonneg _) hl1)

theorem twoSplitConeQuadratic_nonneg (p v : TwoSplitConeModel) :
    0 ≤ twoSplitConeQuadratic p v := by
  unfold twoSplitConeQuadratic
  positivity

theorem twoSplitConeQuadratic_le_seven {p : TwoSplitConeModel} (h0 : 0 ≤ p.2.1)
    (h2 : p.2.1 ≤ 2) (v : TwoSplitConeModel) :
    twoSplitConeQuadratic p v ≤ 7 * ‖v‖ ^ 2 := by
  have hθ : |v.1| ≤ ‖v‖ := by
    rw [← Real.norm_eq_abs]; exact norm_fst_le v
  have hr : |v.2.1| ≤ ‖v‖ := by
    rw [← Real.norm_eq_abs]; exact (norm_fst_le v.2).trans (norm_snd_le v)
  have h1 : |v.2.2.1| ≤ ‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le v.2.2).trans ((norm_snd_le v.2).trans (norm_snd_le v))
  have h3 : |v.2.2.2| ≤ ‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_snd_le v.2.2).trans ((norm_snd_le v.2).trans (norm_snd_le v))
  have sθ : v.1 ^ 2 ≤ ‖v‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hθ 2
  have sr : v.2.1 ^ 2 ≤ ‖v‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hr 2
  have s1 : v.2.2.1 ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have s3 : v.2.2.2 ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  have hp : p.2.1 ^ 2 ≤ 4 := by nlinarith
  have : p.2.1 ^ 2 * v.1 ^ 2 ≤ 4 * ‖v‖ ^ 2 :=
    mul_le_mul hp sθ (sq_nonneg _) (by norm_num)
  unfold twoSplitConeQuadratic
  linarith

omit [FiniteDimensional ℝ E] in
/-- The derivative of a partial diffeomorphism inverts that of its inverse. -/
theorem PartialDiffeomorph.mfderiv_apply_mfderiv_symm {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E M ∞) {x : M} (hx : x ∈ Φ.target) (w : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (Φ.symm x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm x w) = w := by
  have hs : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm x := Φ.symm.mdifferentiableAt (by simp) hx
  have hz : Φ.symm x ∈ Φ.source := Φ.toPartialEquiv.map_target hx
  have hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (Φ.symm x) := Φ.mdifferentiableAt (by simp) hz
  have hev : (Φ ∘ Φ.symm) =ᶠ[𝓝 x] id := by
    filter_upwards [Φ.open_target.mem_nhds hx] with x' hx'
    exact Φ.toPartialEquiv.right_inv hx'
  have h1 := mfderiv_comp x hf hs
  rw [hev.mfderiv_eq, mfderiv_id] at h1
  exact (DFunLike.congr_fun h1 w).symm

/-- The distortion arithmetic: conformal chart bounds and metric closeness give the
quadratic distortion of the rescaled map. -/
theorem twoSplitCone_distortion_arith {η η' σ l G B Q N : ℝ} (hη : 0 < η)
    (hη'0 : 0 ≤ η') (hη'1 : η' ≤ 1 / 10) (hη'η : η' ≤ η / 100) (hσ : 0 < σ) (hl : 0 < l)
    (hB : 0 ≤ B) (hQ0 : 0 ≤ Q) (hQN : Q ≤ 7 * N)
    (hlo : σ ^ 2 * (1 - η') ^ 2 * B ≤ G) (hhi : G ≤ σ ^ 2 * (1 + η') ^ 2 * B)
    (hG : |G - l ^ 2 * Q| ≤ l ^ 2 * (η / 4) * N) :
    |(σ / l) ^ 2 * B - Q| ≤ η * N := by
  set D := (σ / l) ^ 2 * B with hDdef
  have hD0 : 0 ≤ D := by positivity
  have hl2 : 0 < l ^ 2 := by positivity
  have hGl : G = l ^ 2 * (G / l ^ 2) := by field_simp
  have hσD : σ ^ 2 * B = l ^ 2 * D := by rw [hDdef]; field_simp
  set G' := G / l ^ 2 with hG'
  have hlo' : (1 - η') ^ 2 * D ≤ G' := by
    rw [hGl, show σ ^ 2 * (1 - η') ^ 2 * B = (1 - η') ^ 2 * (σ ^ 2 * B) by ring, hσD] at hlo
    nlinarith
  have hhi' : G' ≤ (1 + η') ^ 2 * D := by
    rw [hGl, show σ ^ 2 * (1 + η') ^ 2 * B = (1 + η') ^ 2 * (σ ^ 2 * B) by ring, hσD] at hhi
    nlinarith
  have hG2 : |G' - Q| ≤ (η / 4) * N := by
    rw [hGl, show l ^ 2 * G' - l ^ 2 * Q = l ^ 2 * (G' - Q) by ring, abs_mul,
      abs_of_pos hl2, mul_assoc] at hG
    exact le_of_mul_le_mul_left hG hl2
  have hN : 0 ≤ N := by linarith
  obtain ⟨hG2a, hG2b⟩ := abs_le.mp hG2
  have hηQ : η' * Q ≤ η' * (7 * N) := mul_le_mul_of_nonneg_left hQN hη'0
  have hηN : η' * N ≤ η / 100 * N := mul_le_mul_of_nonneg_right hη'η hN
  have hηηN : η' * (η * N) ≤ 1 / 10 * (η * N) :=
    mul_le_mul_of_nonneg_right hη'1 (by positivity)
  rw [abs_le]
  constructor
  · by_cases hc : Q - η * N ≤ 0
    · linarith
    · push Not at hc
      have h1 : (1 + η') ^ 2 ≤ 1 + 3 * η' := by nlinarith
      have hk : (1 + η') ^ 2 * (Q - η * N) ≤ (1 + 3 * η') * (Q - η * N) :=
        mul_le_mul_of_nonneg_right h1 hc.le
      have hk2 : (1 + 3 * η') * (Q - η * N) ≤ G' := by nlinarith
      have hk3 : (1 + η') ^ 2 * (Q - η * N) ≤ (1 + η') ^ 2 * D := by linarith
      have := le_of_mul_le_mul_left hk3 (by positivity)
      linarith
  · have h1 : 1 - 2 * η' ≤ (1 - η') ^ 2 := by nlinarith
    have h2 : (1 - 2 * η') * D ≤ Q + (η / 4) * N := by
      have := mul_le_mul_of_nonneg_right h1 hD0
      linarith
    by_contra hc
    push Not at hc
    have h3 : (1 - 2 * η') * (Q + η * N) < (1 - 2 * η') * D :=
      mul_lt_mul_of_pos_left (by linarith) (by linarith)
    nlinarith

/-! ## Normal charts at a physical scale -/

/-- **Normal charts at scale `s`.** If `|Rm| ≤ s⁻²` on the ball of radius `s` about `x` and
this ball has volume at least `v sⁿ`, then a normal chart of `g` about `x` covers the ball of
radius `s r(n, v, η)` and has derivative `s (1 ± η)`-conformal. This is
`exists_normal_chart_of_unit_curvature_volume` for the rescaled metric `s⁻² g`. -/
theorem exists_scaled_normal_chart_of_curvature_volume [NeZero (Module.finrank ℝ E)]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M) {s v η : ℝ} (hs : 0 < s) (hv : 0 < v)
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hRm : ∀ y ∈ riemannianBallOf g x s,
      Real.sqrt (Tensor0SBundle.normSq0S g y 4 (metricRm04At g y)) ≤ s⁻¹ ^ 2)
    (hvol : ENNReal.ofReal (v * s ^ Module.finrank ℝ E) ≤
      riemannianVolumeMeasure 𝓘(ℝ, E) M g (riemannianBallOf g x s)) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E M ∞,
      Φ.target = riemannianBallOf g x
        (s * RicciFlow.Geometry.Comparison.curvatureVolumeChartRadius
          (Module.finrank ℝ E) v η hη) ∧
      ∀ z ∈ Φ.source, ∀ w : E,
        s ^ 2 * (1 - η) ^ 2 * ‖w‖ ^ 2 ≤
          g.inner (Φ z) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z w) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z w) ∧
        g.inner (Φ z) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z w) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z w) ≤
          s ^ 2 * (1 + η) ^ 2 * ‖w‖ ^ 2 := by
  set c : ℝ := s⁻¹ ^ 2 with hcdef
  have hc : 0 < c := by positivity
  have hsc : Real.sqrt c = s⁻¹ := by
    rw [hcdef, Real.sqrt_sq (inv_nonneg.mpr hs.le)]
  set G := scaleMetric c hc g with hGdef
  have hball : ∀ r : ℝ, riemannianBallOf G x r = riemannianBallOf g x (s * r) := by
    intro r
    have h := riemannianBallOf_scaleMetric c hc g x (s * r)
    rw [hsc, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul] at h
    exact h
  have hRmG : ∀ y ∈ riemannianBallOf G x 1,
      Real.sqrt (Tensor0SBundle.normSq0S G y 4 (metricRm04At G y)) ≤ 1 := by
    intro y hy
    rw [hball, mul_one] at hy
    rw [hGdef, RicciFlow.Geometry.Curvature.rmNorm_scaleMetric]
    have h := hRm y hy
    rw [hcdef]
    calc (s⁻¹ ^ 2)⁻¹ * Real.sqrt (Tensor0SBundle.normSq0S g y 4 (metricRm04At g y))
        ≤ (s⁻¹ ^ 2)⁻¹ * s⁻¹ ^ 2 := by gcongr
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hvolG : ENNReal.ofReal v ≤
      riemannianVolumeMeasure 𝓘(ℝ, E) M G (riemannianBallOf G x 1) := by
    rw [hball, mul_one, hGdef, volume_scale_apply, hsc]
    calc ENNReal.ofReal v = ENNReal.ofReal s⁻¹ ^ Module.finrank ℝ E *
          ENNReal.ofReal (v * s ^ Module.finrank ℝ E) := by
          rw [← ENNReal.ofReal_pow (inv_nonneg.mpr hs.le),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [inv_pow]
          field_simp
      _ ≤ _ := by gcongr
  obtain ⟨Φ, hsrc, htgt, -, hd⟩ :=
    RicciFlow.Geometry.Comparison.exists_normal_chart_of_unit_curvature_volume G
      (DifferentialGeometry.Geometry.RiemannianMetricComplete.to_canonical G
        (DifferentialGeometry.Geometry.riemannianMetricComplete_of_compact G)) x hv hη hη1
      hRmG hvolG
  refine ⟨Φ, by rw [htgt, hball], fun z hz w => ?_⟩
  rw [hsrc] at hz
  obtain ⟨h1, h2⟩ := hd z hz w
  rw [hGdef, scaleMetric_inner] at h1 h2
  have hsc2 : s ^ 2 * c = 1 := by rw [hcdef, inv_pow]; field_simp
  constructor
  · have := mul_le_mul_of_nonneg_left h1 (sq_nonneg s)
    rw [← mul_assoc (s ^ 2) c, hsc2, one_mul] at this
    linarith
  · have := mul_le_mul_of_nonneg_left h2 (sq_nonneg s)
    rw [← mul_assoc (s ^ 2) c, hsc2, one_mul] at this
    linarith

/-! ## The child -/

/-- **Child (rescaled normal charts at the vertex line; Ricci flow input).** Bamler III,
proof of `Prop_eps_reg_codim_4_weaker` (`RF-30-arxiv-2.tex` ~7332), and
the project notes, "Small annuli on the selected fibers".
Under the hypotheses of `TwoSplitConeAnnulusChartsStatement`, for every `η' ∈ (0, 1]` there
are a physical scale `σ > 0` and a cone scale `λ₀ > 0` such that for every `λ ∈ (0, λ₀]`, for
late rows, a partial diffeomorphism `Φ` from `E` into the row manifold has derivative
`σ (1 ± η')`-conformal for the row metric at the row time, and its target contains the chart
image of the rescaled box `S_λ (twoSplitConeChartBox ℓ)`. (Proof: take chart points `q i` of
curvature radius `≥ ρ` converging to `(0, λ, α, β)`; their potentials are bounded, so the
entropy bound of the rows and `volume_ball_ge_entropy_of_scalar_le_on` give a volume lower
bound at scale `ρ`, and `exists_normal_chart_of_unit_curvature_volume` for `ρ⁻² g` gives
`Φ` with `σ = ρ` and target the `g`-ball of radius `ρ r(v, η')` about `chart (q i)`; the
pulled back metrics converge to the cone metric, so for late rows the chart image of the
box lies within row distance `2 λ (ℓ + 8) ≤ ρ r(v, η')` of `chart (q i)`.) -/
def TwoSplitConeVertexChartStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ),
  NormalizedTwoSplitRows A X δ y →
  ∀ t : ℕ → ℝ, (∀ i, t i ∈ Icc (-2 : ℝ) (-1)) →
  ∀ C : TwoSplitConeLinkCharts X y t,
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ (α β ρ : ℝ), 0 < ρ →
  (∀ p : TwoSplitConeModel, 0 < p.2.1 → p.2.1 ≤ 1 → p.2.2 = (α, β) →
    ∃ q : ℕ → TwoSplitConeModel, Tendsto q atTop (𝓝 p) ∧ ∀ᶠ i in atTop,
      ENNReal.ofReal ρ ≤ curvatureRadius (X (C.subsequence (φ i))).data.S
        (C.chart (φ i) (q i)) (t (C.subsequence (φ i)))) →
  ∀ η' : ℝ, 0 < η' → η' ≤ 1 → ∃ σ l₀ : ℝ, 0 < σ ∧ 0 < l₀ ∧
    ∀ l : ℝ, 0 < l → l ≤ l₀ → ∀ᶠ i in atTop,
      ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E (X (C.subsequence (φ i))).data.M ∞,
        (∀ p ∈ twoSplitConeChartBox C.length,
          C.chart (φ i) (twoSplitConeScale α β l p) ∈ Φ.target) ∧
        ∀ z ∈ Φ.source, ∀ w : E,
          σ ^ 2 * (1 - η') ^ 2 * ‖w‖ ^ 2 ≤
            ((X (C.subsequence (φ i))).data.S.base.metric (t (C.subsequence (φ i)))).inner
              (Φ z) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z w) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z w) ∧
          ((X (C.subsequence (φ i))).data.S.base.metric (t (C.subsequence (φ i)))).inner
              (Φ z) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z w) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z w) ≤
            σ ^ 2 * (1 + η') ^ 2 * ‖w‖ ^ 2

/-! ## The children of the vertex charts -/

/-- The cone distance constant `5 ℓ + 20` of the rescaled box. -/
def twoSplitConeChartDistanceConstant (ℓ : ℝ) : ℝ := 5 * ℓ + 20

/-- **Child (noncollapsed curvature control at ray points; Ricci flow input).** Bamler III,
proof of `Prop_eps_reg_codim_4_weaker` (`RF-30-arxiv-2.tex` ~7332). Under the hypotheses of
`TwoSplitConeAnnulusChartsStatement` there are `s, v > 0` such that every ray point
`(0, λ, α, β)`, `0 < λ ≤ 1`, is the limit of chart points `q i` at which, for late rows,
`|Rm| ≤ s⁻²` on the row ball of radius `s` at the row time and this ball has volume at least
`v s⁴`. (Proof: the floor gives chart points of curvature radius `≥ ρ` converging to the ray
point; take `s = min (ρ / 2) (1 / 10)`. Their potentials converge to
`W∞ + (λ² + α² + β²) / (4 τ∞)`, which is bounded uniformly in `λ ≤ 1`, so
`ClosedUnitRicciSource.entropy_lower_on_potential_sublevel` bounds the pointed Nash entropy
at scale `1 / 10` below, monotonicity in the scale bounds it at scale `(s / 4)²`, and
`volume_ball_ge_entropy_of_scalar_le_on` with `|R| ≤ 16 |Rm| ≤ (s / 4)⁻²` gives the volume of
the ball of radius `s / 4`; as in `sliceChartGramPointNoncollapse`.) -/
def TwoSplitConeRayNoncollapseStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ),
  NormalizedTwoSplitRows A X δ y →
  ∀ t : ℕ → ℝ, (∀ i, t i ∈ Icc (-2 : ℝ) (-1)) →
  ∀ C : TwoSplitConeLinkCharts X y t,
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ (α β ρ : ℝ), 0 < ρ →
  (∀ p : TwoSplitConeModel, 0 < p.2.1 → p.2.1 ≤ 1 → p.2.2 = (α, β) →
    ∃ q : ℕ → TwoSplitConeModel, Tendsto q atTop (𝓝 p) ∧ ∀ᶠ i in atTop,
      ENNReal.ofReal ρ ≤ curvatureRadius (X (C.subsequence (φ i))).data.S
        (C.chart (φ i) (q i)) (t (C.subsequence (φ i)))) →
  ∃ s v : ℝ, 0 < s ∧ 0 < v ∧ ∀ l : ℝ, 0 < l → l ≤ 1 →
    ∃ q : ℕ → TwoSplitConeModel, Tendsto q atTop (𝓝 ((0 : ℝ), l, α, β)) ∧ ∀ᶠ i in atTop,
      (∀ z ∈ riemannianBallOf
          ((X (C.subsequence (φ i))).data.S.base.metric (t (C.subsequence (φ i))))
          (C.chart (φ i) (q i)) s,
        Real.sqrt (Tensor0SBundle.normSq0S
          ((X (C.subsequence (φ i))).data.S.base.metric (t (C.subsequence (φ i)))) z 4
          (metricRm04At
            ((X (C.subsequence (φ i))).data.S.base.metric (t (C.subsequence (φ i)))) z)) ≤
          s⁻¹ ^ 2) ∧
      ENNReal.ofReal (v * s ^ 4) ≤ riemannianVolumeMeasure 𝓘(ℝ, E) _
        ((X (C.subsequence (φ i))).data.S.base.metric (t (C.subsequence (φ i))))
        (riemannianBallOf
          ((X (C.subsequence (φ i))).data.S.base.metric (t (C.subsequence (φ i))))
          (C.chart (φ i) (q i)) s)

/-- **Noncollapsed curvature control at ray points.** -/
theorem twoSplitConeRayNoncollapse : TwoSplitConeRayNoncollapseStatement.{u} E := by
  intro hdim A X δ y hrows t ht C φ hφ α β ρ hρ hray
  have hτ := C.age_pos
  set F : ℝ := C.entropy + (1 + α ^ 2 + β ^ 2) / (4 * C.age) + 1 with hFdef
  set B := potentialSublevelEntropyBudget A F with hBdef
  set s : ℝ := min (ρ / 2) (1 / 10) with hsdef
  have hs : 0 < s := lt_min (by positivity) (by norm_num)
  have hsρ : s < ρ := (min_le_left _ _).trans_lt (by linarith)
  have hs10 : s ≤ 1 / 10 := min_le_right _ _
  set c₀ := RicciFlow.Bamler.Volume.noncollapseVolumeConstant 4 with hc₀def
  have hc₀ : 0 < c₀ := RicciFlow.Bamler.Volume.noncollapseVolumeConstant_pos 4
  refine ⟨s, c₀ * Real.exp (-B) / 4 ^ 4, hs, by positivity, fun l hl hl1 => ?_⟩
  set p : TwoSplitConeModel := ((0 : ℝ), l, α, β) with hpdef
  obtain ⟨q, hq, hev⟩ := hray p hl hl1 rfl
  refine ⟨q, hq, ?_⟩
  -- the potential bound at the chart points
  set K : Set TwoSplitConeModel := Metric.closedBall p (l / 2) with hKdef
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
  have hpot := hφ.tendsto_atTop.eventually (C.potential_converges K hK hKsub (1 / 2) (by norm_num))
  have hqK : ∀ᶠ i in atTop, q i ∈ K := hq.eventually
    (Metric.closedBall_mem_nhds p (by positivity))
  have hcont : Continuous (twoSplitConePotential C.entropy C.age) := by
    unfold twoSplitConePotential
    fun_prop
  have hmod : ∀ᶠ i in atTop, twoSplitConePotential C.entropy C.age (q i) <
      twoSplitConePotential C.entropy C.age p + 1 / 2 :=
    ((hcont.tendsto p).comp hq).eventually (gt_mem_nhds (by linarith))
  have hpF : twoSplitConePotential C.entropy C.age p + 1 / 2 + 1 / 2 ≤ F := by
    have hnum : p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2 ≤ 1 + α ^ 2 + β ^ 2 := by
      change l ^ 2 + α ^ 2 + β ^ 2 ≤ 1 + α ^ 2 + β ^ 2
      nlinarith
    have : (p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2) / (4 * C.age) ≤
        (1 + α ^ 2 + β ^ 2) / (4 * C.age) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    simp only [twoSplitConePotential, hFdef]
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
  have hN1 := (X j).entropy_lower_on_potential_sublevel hdim A F htime hδ ha hJ
    (hrows.entropy j) (hrows.static j) (ht j) x hy
  -- the flow window
  set S := (X j).data.S with hSdef
  set a := (X j).kernelStart with hadef
  have hn : 0 < Module.finrank ℝ E := by omega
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
  set r : ℝ := s / 4 with hrdef
  have hr : 0 < r := by positivity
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
  · have hn4 : ((Module.finrank ℝ E : ℕ) : ℝ) ^ 2 = 16 := by rw [hdim]; norm_num
    have hscalar : ∀ z ∈ riemannianBallOf (S.family.metric (t j)) x r,
        metricScalarAt (S.family.metric (t j)) z ≤ r⁻¹ ^ 2 := by
      intro z hz
      have hzs : riemannianEDistOf (S.base.metric (t j)) x z < ENNReal.ofReal s :=
        lt_of_lt_of_le hz (ENNReal.ofReal_le_ofReal (by linarith))
      have hc := hcurv z hzs
      calc metricScalarAt (S.family.metric (t j)) z
          ≤ |metricScalarAt (S.family.metric (t j)) z| := le_abs_self _
        _ ≤ ((Module.finrank ℝ E : ℕ) : ℝ) ^ 2 * curvDerivNorm 0 (S.base.metric (t j)) z :=
          RicciFlow.Geometry.Curvature.abs_scalar_le_curvDerivNorm _ _
        _ ≤ 16 * s⁻¹ ^ 2 := by rw [hn4]; gcongr
        _ = r⁻¹ ^ 2 := by rw [hrdef]; field_simp; norm_num
    have hv := RicciFlow.Bamler.Volume.volume_ball_ge_entropy_of_scalar_le S hS (X j).isKernel
      hg hflow hcarrier hr (by linarith [(ht j).1]) htb hn x hscalar
    rw [hdim] at hv
    have : IsFiniteMeasure (riemannianVolumeMeasure 𝓘(ℝ, E) (X j).data.M (S.base.metric (t j))) :=
      riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (S.base.metric (t j))
    apply ENNReal.ofReal_le_of_le_toReal
    have hmono : (sliceVolume S.family.metric (t j)).real
        (riemannianBallOf (S.family.metric (t j)) x r) ≤
        (riemannianVolumeMeasure 𝓘(ℝ, E) (X j).data.M (S.base.metric (t j))
          (riemannianBallOf (S.base.metric (t j)) x s)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono (riemannianBallOf_mono _ _ (by linarith)))
    refine le_trans ?_ (hv.trans hmono)
    have hexp : Real.exp (-B) ≤
        Real.exp (pointedNashEntropy S.family.metric (X j).kernel (t j - r ^ 2) (t j) x) :=
      Real.exp_le_exp.mpr hNr
    calc c₀ * Real.exp (-B) / 4 ^ 4 * s ^ 4 = c₀ * Real.exp (-B) * r ^ 4 := by
          rw [hrdef]; ring
      _ ≤ _ := by gcongr

/-- **Child (row distances across the rescaled box).** For cone charts `C`, a cone scale
`0 < λ ≤ 1` and chart points `q i` converging to `(0, λ, α, β)`, for late rows every chart
point `chart (S_λ p)`, `p` in the box, lies within row distance `(5 ℓ + 20) λ` of
`chart (q i)`. (Proof: the coordinate segment from `q i` to `S_λ p` stays in a compact box
of `{r > 0}` where `r ≤ 5 λ`; its flat cone speed is at most `λ (4.1 ℓ + 8.8)`, and for late
rows the pulled back row metric is within `ε` of the cone metric there
(`metric_converges`, `exhausts`), so `riemannianEDistOf_le_riemannianPathELength` bounds
the distance.) -/
def TwoSplitConeChartDistanceStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ)
    (t : ℕ → ℝ) (C : TwoSplitConeLinkCharts X y t) (φ : ℕ → ℕ), StrictMono φ →
  ∀ (α β l : ℝ), 0 < l → l ≤ 1 →
  ∀ q : ℕ → TwoSplitConeModel, Tendsto q atTop (𝓝 ((0 : ℝ), l, α, β)) →
  ∀ᶠ i in atTop, ∀ p ∈ twoSplitConeChartBox C.length,
    riemannianEDistOf ((X (C.subsequence (φ i))).data.S.base.metric (t (C.subsequence (φ i))))
        (C.chart (φ i) (q i)) (C.chart (φ i) (twoSplitConeScale α β l p)) <
      ENNReal.ofReal (twoSplitConeChartDistanceConstant C.length * l)

theorem twoSplitConeQuadratic_le_of_bounds {x w : TwoSplitConeModel} {l L : ℝ}
    (hx0 : 0 ≤ x.2.1) (hx : x.2.1 ≤ 5 * l) (hθ : |w.1| ≤ L) (hr : |w.2.1| ≤ 4 * l)
    (h1 : |w.2.2.1| ≤ 2 * l) (h2 : |w.2.2.2| ≤ 2 * l) :
    twoSplitConeQuadratic x w ≤ l ^ 2 * (24 + 25 * L ^ 2) := by
  have sq : ∀ {a b : ℝ}, |a| ≤ b → a ^ 2 ≤ b ^ 2 := fun {a b} h => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have sθ := sq hθ
  have sr := sq hr
  have s1 := sq h1
  have s2 := sq h2
  have sx : x.2.1 ^ 2 ≤ (5 * l) ^ 2 := pow_le_pow_left₀ hx0 hx 2
  have hm : x.2.1 ^ 2 * w.1 ^ 2 ≤ (5 * l) ^ 2 * L ^ 2 :=
    mul_le_mul sx sθ (sq_nonneg _) (sq_nonneg _)
  unfold twoSplitConeQuadratic
  nlinarith

theorem norm_le_of_component_bounds {w : TwoSplitConeModel} {l L : ℝ} (hL : 0 ≤ L)
    (hl1 : l ≤ 1) (hθ : |w.1| ≤ L) (hr : |w.2.1| ≤ 4 * l)
    (h1 : |w.2.2.1| ≤ 2 * l) (h2 : |w.2.2.2| ≤ 2 * l) : ‖w‖ ≤ L + 4 := by
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **Row distances across the rescaled box.** -/
theorem twoSplitConeChartDistance : TwoSplitConeChartDistanceStatement.{u} E := by
  intro X y t C φ hφ α β l hl hl1 q hq
  set ℓ := C.length with hℓdef
  have hℓ : 0 < ℓ := C.length_pos
  set K' : Set TwoSplitConeModel := Icc (-2) (ℓ + 2) ×ˢ Icc (l / 8) (5 * l) ×ˢ
    Icc (α - 2 * l) (α + 2 * l) ×ˢ Icc (β - 2 * l) (β + 2 * l) with hK'def
  have hK' : IsCompact K' :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hK'c : Convex ℝ K' :=
    (convex_Icc _ _).prod ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _)))
  have hK'pos : K' ⊆ {p | 0 < p.2.1} := fun p hp => by
    have := hp.2.1.1
    change 0 < p.2.1
    have : 0 < l / 8 := by positivity
    linarith
  set ε : ℝ := l ^ 2 / (ℓ + 6) ^ 2 with hεdef
  have hε : 0 < ε := by positivity
  have hev1 := hφ.tendsto_atTop.eventually (C.exhausts K' hK' hK'pos)
  have hev2 := hφ.tendsto_atTop.eventually (C.metric_converges K' hK' hK'pos ε hε)
  have hev3 := hq.eventually (Metric.ball_mem_nhds ((0 : ℝ), l, α, β)
    (by positivity : (0 : ℝ) < l / 10))
  filter_upwards [hev1, hev2, hev3] with i hdom hmet hqi p hp
  set c := C.chart (φ i) with hcdef
  set g := (X (C.subsequence (φ i))).data.S.base.metric (t (C.subsequence (φ i))) with hgdef
  set b := twoSplitConeScale α β l p with hbdef
  set a := q i with hadef
  -- component bounds
  have hda : dist a ((0 : ℝ), l, α, β) < l / 10 := hqi
  rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff] at hda
  obtain ⟨ha0, ha1, ha2, ha3⟩ := hda
  rw [Real.dist_eq] at ha0 ha1 ha2 ha3
  obtain ⟨ha0a, ha0b⟩ := abs_lt.mp ha0
  obtain ⟨ha1a, ha1b⟩ := abs_lt.mp ha1
  obtain ⟨ha2a, ha2b⟩ := abs_lt.mp ha2
  obtain ⟨ha3a, ha3b⟩ := abs_lt.mp ha3
  obtain ⟨⟨hp0a, hp0b⟩, ⟨hp1a, hp1b⟩, ⟨hp2a, hp2b⟩, ⟨hp3a, hp3b⟩⟩ := hp
  have hb0 : b.1 = p.1 := rfl
  have hb1 : b.2.1 = l * p.2.1 := by simp [hbdef, twoSplitConeScale]
  have hb2 : b.2.2.1 = l * p.2.2.1 + α := by simp [hbdef, twoSplitConeScale]
  have hb3 : b.2.2.2 = l * p.2.2.2 + β := by simp [hbdef, twoSplitConeScale]
  have hl10 : l / 10 ≤ 1 / 10 := by linarith
  have haK : a ∈ K' := by
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩⟩
  have m1a : l * (1 / 4) ≤ l * p.2.1 := mul_le_mul_of_nonneg_left hp1a hl.le
  have m1b : l * p.2.1 ≤ l * 4 := mul_le_mul_of_nonneg_left hp1b hl.le
  have m2a : l * (-1) ≤ l * p.2.2.1 := mul_le_mul_of_nonneg_left hp2a hl.le
  have m2b : l * p.2.2.1 ≤ l * 1 := mul_le_mul_of_nonneg_left hp2b hl.le
  have m3a : l * (-1) ≤ l * p.2.2.2 := mul_le_mul_of_nonneg_left hp3a hl.le
  have m3b : l * p.2.2.2 ≤ l * 1 := mul_le_mul_of_nonneg_left hp3b hl.le
  have hbK : b ∈ K' := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [hb0]; linarith
    · rw [hb0]; linarith
    · rw [hb1]; linarith
    · rw [hb1]; linarith
    · rw [hb2]; linarith
    · rw [hb2]; linarith
    · rw [hb3]; linarith
    · rw [hb3]; linarith
  obtain ⟨w, hwdef⟩ : ∃ w : TwoSplitConeModel, w = b - a := ⟨_, rfl⟩
  have hw0 : |w.1| ≤ ℓ + 2 := by
    rw [abs_le]; simp only [hwdef, Prod.fst_sub]; rw [hb0]
    constructor <;> linarith
  have hw1 : |w.2.1| ≤ 4 * l := by
    rw [abs_le]; simp only [hwdef, Prod.snd_sub, Prod.fst_sub]; rw [hb1]
    constructor <;> linarith
  have hw2 : |w.2.2.1| ≤ 2 * l := by
    rw [abs_le]; simp only [hwdef, Prod.snd_sub, Prod.fst_sub]; rw [hb2]
    constructor <;> linarith
  have hw3 : |w.2.2.2| ≤ 2 * l := by
    rw [abs_le]; simp only [hwdef, Prod.snd_sub]; rw [hb3]
    constructor <;> linarith
  have hwn : ‖w‖ ≤ ℓ + 6 := by
    have := norm_le_of_component_bounds (by linarith) hl1 hw0 hw1 hw2 hw3
    linarith
  -- the segment
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ → TwoSplitConeModel, γ = fun τ => a + τ • w := ⟨_, rfl⟩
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
    have hcd : MDifferentiableAt 𝓘(ℝ, TwoSplitConeModel) 𝓘(ℝ, E) c (γ τ) :=
      ((C.smooth (φ i)).mdifferentiableOn (by simp) (γ τ) (hdom hτK)).mdifferentiableAt
        ((C.openDomain_open (φ i)).mem_nhds (hdom hτK))
    have hder : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (c ∘ γ) τ 1 =
        mfderiv 𝓘(ℝ, TwoSplitConeModel) 𝓘(ℝ, E) c (γ τ) w := by
      rw [(hcd.hasMFDerivAt.comp τ (hγd τ).hasMFDerivAt).mfderiv]
      change mfderiv 𝓘(ℝ, TwoSplitConeModel) 𝓘(ℝ, E) c (γ τ)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight w 1) = _
      rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul]
    rw [hder]
    change ENNReal.ofReal (Real.sqrt (g.inner (c (γ τ))
      (mfderiv 𝓘(ℝ, TwoSplitConeModel) 𝓘(ℝ, E) c (γ τ) w)
      (mfderiv 𝓘(ℝ, TwoSplitConeModel) 𝓘(ℝ, E) c (γ τ) w))) ≤ ENNReal.ofReal L
    have hm := hmet (γ τ) hτK w
    have hQ : twoSplitConeQuadratic (γ τ) w ≤ l ^ 2 * (24 + 25 * (ℓ + 2) ^ 2) :=
      twoSplitConeQuadratic_le_of_bounds (by linarith [hτK.2.1.1, (by positivity : 0 < l / 8)])
        hτK.2.1.2 hw0 hw1 hw2 hw3
    have hε2 : ε * ‖w‖ ^ 2 ≤ l ^ 2 := by
      rw [hεdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : ‖w‖ ^ 2 ≤ (ℓ + 6) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hwn 2
      exact mul_le_mul_of_nonneg_left this (sq_nonneg l)
    have hk : 24 + 25 * (ℓ + 2) ^ 2 + 1 ≤ (5 * ℓ + 15) ^ 2 := by nlinarith only [hℓ]
    have h2 : ε * ‖w‖ ^ 2 + twoSplitConeQuadratic (γ τ) w ≤ L ^ 2 := by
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
        rw [ENNReal.ofReal_lt_ofReal_iff (by unfold twoSplitConeChartDistanceConstant; positivity),
          hLdef, twoSplitConeChartDistanceConstant]
        nlinarith

/-- **The vertex charts over the ray noncollapsing and the box distances.** -/
theorem twoSplitConeVertexChart_of_children
    (hN : TwoSplitConeRayNoncollapseStatement.{u} E)
    (hD : TwoSplitConeChartDistanceStatement.{u} E) :
    TwoSplitConeVertexChartStatement.{u} E := by
  intro hdim A X δ y hrows t ht C φ hφ α β ρ hρ hray η' hη' hη'1
  obtain ⟨s, v, hs, hv, hsv⟩ := hN hdim A X δ y hrows t ht C φ hφ α β ρ hρ hray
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
  filter_upwards [hev, hD X y t C φ hφ α β l hl hl1 q hq] with i hi hdist
  obtain ⟨hRm, hvol⟩ := hi
  obtain ⟨Φ, htgt, hΦ⟩ := exists_scaled_normal_chart_of_curvature_volume
    ((X (C.subsequence (φ i))).data.S.base.metric (t (C.subsequence (φ i))))
    (C.chart (φ i) (q i)) hs hv hη' hη'1 hRm (by rwa [hdim])
  refine ⟨Φ, fun p hp => ?_, hΦ⟩
  rw [htgt]
  exact (hdist p hp).trans_le (ENNReal.ofReal_le_ofReal hlD)

/-! ## Assembly -/

/-- **Rescaled annulus charts over the vertex charts.** -/
theorem twoSplitConeAnnulusCharts_of_vertexChart
    (hV : TwoSplitConeVertexChartStatement.{u} E) :
    TwoSplitConeAnnulusChartsStatement.{u} E := by
  intro hdim A X δ y hrows t ht C φ hφ α β ρ hρ hray η hη
  set η' : ℝ := min (η / 100) (1 / 10) with hη'def
  have hη' : 0 < η' := lt_min (by positivity) (by norm_num)
  have hη'1 : η' ≤ 1 / 10 := min_le_right _ _
  have hη'η : η' ≤ η / 100 := min_le_left _ _
  obtain ⟨σ, l₀, hσ, hl₀, hVl⟩ :=
    hV hdim A X δ y hrows t ht C φ hφ α β ρ hρ hray η' hη' (by linarith)
  set l : ℝ := min l₀ 1 with hldef
  have hl : 0 < l := lt_min hl₀ one_pos
  have hl1 : l ≤ 1 := min_le_right _ _
  have hll₀ : l ≤ l₀ := min_le_left _ _
  set ℓ := C.length with hℓdef
  set S := twoSplitConeScale α β l with hSdef
  set Box := twoSplitConeChartBox ℓ with hBoxdef
  have hBox : IsCompact Box :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  set K := S '' Box with hKdef
  have hK : IsCompact K := hBox.image (twoSplitConeScale_contDiff α β l).continuous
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
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    ((stdOrthonormalBasis ℝ E).reindex (finCongr hdim)).repr
  let Aop : E →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (σ / l) • (e.toLinearIsometry.toContinuousLinearMap)
  have hAop : ∀ z : E, ‖Aop z‖ = σ / l * ‖z‖ := by
    intro z
    simp only [Aop, FunLike.coe_smul, Pi.smul_apply, norm_smul,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.norm_map, Real.norm_eq_abs, abs_of_pos (div_pos hσ hl)]
  set Ψ : TwoSplitConeModel → EuclideanSpace ℝ (Fin 4) :=
    fun p => Aop (Φ.symm (C.chart (φ i) (S p))) with hΨdef
  -- periodicity
  have hper : ∀ p : TwoSplitConeModel, Ψ (p.1 + ℓ, p.2) = Ψ p := by
    intro p
    exact congrArg (fun x => Aop (Φ.symm x)) (C.periodic (φ i) (S p))
  have hperZ : ∀ (k : ℤ) (p : TwoSplitConeModel), Ψ (p.1 + k * ℓ, p.2) = Ψ p := by
    intro k p
    have hP : Function.Periodic (fun θ => Ψ (θ, p.2)) ℓ := fun θ => hper (θ, p.2)
    exact hP.int_mul k p.1
  -- the open box and smoothness on it
  set U₀ : Set TwoSplitConeModel :=
    Ioo (-1) (ℓ + 1) ×ˢ Ioo (1 / 4) 4 ×ˢ Ioo (-1) 1 ×ˢ Ioo (-1) 1 with hU₀def
  have hU₀ : IsOpen U₀ :=
    isOpen_Ioo.prod (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo))
  have hU₀Box : U₀ ⊆ Box := by
    rintro p ⟨h1, h2, h3, h4⟩
    exact ⟨Ioo_subset_Icc_self h1, Ioo_subset_Icc_self h2, Ioo_subset_Icc_self h3,
      Ioo_subset_Icc_self h4⟩
  have hT : ∀ p ∈ Box, C.chart (φ i) (S p) ∈ Φ.symm.source := fun p hp => by
    simpa using hΦT p hp
  have hcK : ContMDiffOn 𝓘(ℝ, TwoSplitConeModel) 𝓘(ℝ, E) ∞ (Φ.symm ∘ C.chart (φ i)) K :=
    Φ.symm.contMDiffOn.comp ((C.smooth (φ i)).mono hdom) (by
      rintro _ ⟨p, hp, rfl⟩
      exact hT p hp)
  have hFBox : ContDiffOn ℝ ∞ ((Φ.symm ∘ C.chart (φ i)) ∘ S) Box :=
    (contMDiffOn_iff_contDiffOn.mp hcK).comp (twoSplitConeScale_contDiff α β l).contDiffOn
      (fun p hp => ⟨p, hp, rfl⟩)
  have hΨeq : Ψ = Aop ∘ ((Φ.symm ∘ C.chart (φ i)) ∘ S) := rfl
  have hΨU₀ : ∀ p ∈ U₀, ContDiffAt ℝ 1 Ψ p := fun p hp => by
    rw [hΨeq]
    exact (Aop.contDiff.contDiffAt.comp p
      ((hFBox.mono hU₀Box).contDiffAt (hU₀.mem_nhds hp))).of_le (by norm_num)
  -- the derivative on the open box
  have hderiv : ∀ p ∈ U₀, ∀ v : TwoSplitConeModel,
      fderiv ℝ Ψ p v = Aop (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm (C.chart (φ i) (S p))
        (mfderiv 𝓘(ℝ, TwoSplitConeModel) 𝓘(ℝ, E) (C.chart (φ i)) (S p)
          (twoSplitConeScaleDeriv l v))) := by
    intro p hp v
    have hSK : S p ∈ K := ⟨p, hU₀Box hp, rfl⟩
    have hcd : MDifferentiableAt 𝓘(ℝ, TwoSplitConeModel) 𝓘(ℝ, E) (C.chart (φ i)) (S p) :=
      ((C.smooth (φ i)).mdifferentiableOn (by simp) (S p) (hdom hSK)).mdifferentiableAt
        ((C.openDomain_open (φ i)).mem_nhds (hdom hSK))
    have hsd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm (C.chart (φ i) (S p)) :=
      Φ.symm.mdifferentiableAt (by simp) (hT p (hU₀Box hp))
    have h1 := hsd.hasMFDerivAt.comp (S p) hcd.hasMFDerivAt
    rw [hasMFDerivAt_iff_hasFDerivAt] at h1
    have h2 := (Aop.hasFDerivAt.comp p (h1.comp p (twoSplitConeScale_hasFDerivAt α β l p)))
    rw [hΨeq, h2.fderiv]
    rfl
  -- the periodic open neighbourhood
  have hℓ := C.length_pos
  let T : ℤ → TwoSplitConeModel → TwoSplitConeModel := fun k p => (p.1 + k * ℓ, p.2)
  have hTc : ∀ k, ContDiff ℝ 1 (T k) := fun k =>
    (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  have hfund : ∀ p ∈ twoSplitConeUnitAnnulus,
      T (-toIcoDiv hℓ 0 p.1) p ∈ U₀ := by
    intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := hp
    have hmod := toIcoMod_mem_Ico hℓ 0 p.1
    have heq : p.1 + ((-toIcoDiv hℓ 0 p.1 : ℤ) : ℝ) * ℓ = toIcoMod hℓ 0 p.1 := by
      rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
      push_cast
      ring
    obtain ⟨h3a, h3b⟩ := abs_le.mp h3
    obtain ⟨h4a, h4b⟩ := abs_le.mp h4
    refine ⟨?_, ?_, ?_, ?_⟩
    · change p.1 + ((-toIcoDiv hℓ 0 p.1 : ℤ) : ℝ) * ℓ ∈ Ioo (-1) (ℓ + 1)
      rw [heq]
      exact ⟨by linarith [hmod.1], by linarith [hmod.2]⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  refine ⟨Ψ, hper, ⋃ k : ℤ, T k ⁻¹' U₀,
    isOpen_iUnion fun k => hU₀.preimage (hTc k).continuous,
    fun p hp => mem_iUnion.mpr ⟨_, hfund p hp⟩, ?_, ?_⟩
  · intro p hp
    obtain ⟨k, hk⟩ := mem_iUnion.mp hp
    have hfun : Ψ = Ψ ∘ T k := funext fun x => (hperZ k x).symm
    have h := (hΨU₀ (T k p) hk).comp p (hTc k).contDiffAt
    rw [← hfun] at h
    exact h.contDiffWithinAt
  · intro p hp v
    set k : ℤ := -toIcoDiv hℓ 0 p.1 with hkdef
    set a : TwoSplitConeModel := ((k : ℝ) * ℓ, 0) with hadef
    have hpa : p + a = T k p := Prod.ext rfl (add_zero p.2)
    have hΨa : (fun x => Ψ (x + a)) = Ψ := by
      funext x
      have : x + a = T k x := Prod.ext rfl (add_zero x.2)
      rw [this]
      exact hperZ k x
    have hfd : fderiv ℝ Ψ p = fderiv ℝ Ψ (p + a) := by
      conv_lhs => rw [← hΨa]
      exact fderiv_comp_add_right a
    have hp' : p + a ∈ U₀ := by rw [hpa]; exact hfund p hp
    have hp2 : (p + a).2 = p.2 := by rw [hpa]
    have hQ : twoSplitConeQuadratic p v = twoSplitConeQuadratic (p + a) v := by
      simp only [twoSplitConeQuadratic, hp2]
    obtain ⟨hr1, hr2, -, -⟩ := hp
    rw [hfd, hderiv (p + a) hp' v, hQ]
    set x := C.chart (φ i) (S (p + a)) with hxdef
    have hx : x ∈ Φ.target := hΦT (p + a) (hU₀Box hp')
    set w : E := mfderiv 𝓘(ℝ, TwoSplitConeModel) 𝓘(ℝ, E) (C.chart (φ i)) (S (p + a))
      (twoSplitConeScaleDeriv l v) with hwdef
    set z : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm x w with hzdef
    erw [hAop z]
    have hinv := PartialDiffeomorph.mfderiv_apply_mfderiv_symm Φ hx w
    have hzs : Φ.symm x ∈ Φ.source := Φ.toPartialEquiv.map_target hx
    have hx' : Φ (Φ.symm x) = x := Φ.toPartialEquiv.right_inv hx
    obtain ⟨hlo, hhi⟩ := hΦd _ hzs z
    rw [hinv, hx'] at hlo hhi
    have hm := hmet (S (p + a)) ⟨p + a, hU₀Box hp', rfl⟩ (twoSplitConeScaleDeriv l v)
    rw [twoSplitConeQuadratic_scale] at hm
    have hLv := norm_twoSplitConeScaleDeriv_le hl.le hl1 v
    have hN : l ^ 2 * (η / 4) * ‖twoSplitConeScaleDeriv l v‖ ^ 2 ≤ l ^ 2 * (η / 4) * ‖v‖ ^ 2 := by
      gcongr
    have hr0 : 0 ≤ (p + a).2.1 := by rw [hp2]; linarith
    have hr2' : (p + a).2.1 ≤ 2 := by rw [hp2]; exact hr2
    rw [mul_pow]
    exact twoSplitCone_distortion_arith hη hη'.le hη'1 hη'η hσ hl (sq_nonneg _)
      (twoSplitConeQuadratic_nonneg _ _) (twoSplitConeQuadratic_le_seven hr0 hr2' v) hlo hhi
      (hm.trans hN)

/-- **Rescaled annulus charts over the ray noncollapsing and the box distances.** -/
theorem twoSplitConeAnnulusCharts_of_children
    (hN : TwoSplitConeRayNoncollapseStatement.{u} E)
    (hD : TwoSplitConeChartDistanceStatement.{u} E) :
    TwoSplitConeAnnulusChartsStatement.{u} E :=
  twoSplitConeAnnulusCharts_of_vertexChart (twoSplitConeVertexChart_of_children hN hD)

/-- **Rescaled annulus charts** (`TwoSplitConeAnnulusChartsStatement`). -/
theorem twoSplitConeAnnulusCharts : TwoSplitConeAnnulusChartsStatement.{u} E :=
  twoSplitConeAnnulusCharts_of_children twoSplitConeRayNoncollapse twoSplitConeChartDistance

end RicciFlow.Bamler.Structure
