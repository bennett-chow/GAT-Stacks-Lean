/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.FixedRadiusGram
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalVolumeRatio
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability
import RicciFlow.CheegerNaber2015.Laplacian.MeasureTheory.ConditionalAverage

/-!
# Original prefix Gram convergence on all fixed balls

For the prefix from Claim 2 of the transformation theorem, the original
coordinates split on one reference ball. Improving splittings of invertible
row changes on larger balls yield the Gram hypothesis of the last-coordinate
correction, including on observation balls smaller than the reference radius.
-/

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal ProbabilityTheory Topology Matrix

namespace DifferentialGeometry
open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- The original gradient Gram entries of an improving normalized prefix tend
to the identity in mean on each fixed positive-radius ball. A uniform local
Ricci lower bound supplies every required reference-volume comparison. Only
the existence of radius-dependent normalizations is used. -/
theorem tendsto_original_prefix_gram_of_improving_normalizations
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle I (M i))]
    [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (o : ∀ i, M i) {k : ℕ} (u : ∀ i, Fin k → M i → ℝ) {s : ℝ} (hs : 0 < s)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (href : ∀ᶠ i in atTop, IsComponentSplittingOnBall (g i) (u i) (o i) s (δ i))
    (hnorm : ∀ R : ℝ, s ≤ R → ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, ∃ A : Matrix (Fin k) (Fin k) ℝ, IsUnit A.det ∧
        IsComponentSplittingOnBall (g i) (fun a y => ∑ j, A a j * u i j y) (o i) R (ε i))
    (hRic : ∀ R : ℝ, s ≤ R → ∃ q : ℝ, 0 ≤ q ∧ ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) R)
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (r : ℝ) (hr : 0 < r) (a b : Fin k) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
      |(g i).inner x (gradFun (g i) (u i a) x) (gradFun (g i) (u i b) x) -
        if a = b then 1 else 0|
      ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) r]) atTop (𝓝 0) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  let R := max s r
  have hsR : s ≤ R := le_max_left _ _
  have hrR : r ≤ R := le_max_right _ _
  let B := fun i => riemannianBallOf (g i) (o i)
  let vol := fun i => riemannianVolumeMeasure I (M i) (g i)
  obtain ⟨q, hq, hcurv⟩ := hRic R hsR
  let V := hyperbolicRadialVolume q (Module.finrank ℝ E - 1)
  have hVt {t : ℝ} (ht : 0 < t) : 0 < V t := hyperbolicRadialVolume_pos hq ht
  have hratio {t : ℝ} (ht : 0 < t) (htR : t ≤ R) : ∀ᶠ i in atTop,
      vol i (B i R) ≤ ENNReal.ofReal (V R / V t) * vol i (B i t) := by
    filter_upwards [hcurv] with i hi
    exact riemannianBallOf_volume_le_hyperbolic_ratio (g i) (hg i) (o i) hq ht htR hi
  obtain ⟨ε, hε, hex⟩ := hnorm R hsR
  let P := fun i (A : Matrix (Fin k) (Fin k) ℝ) => IsUnit A.det ∧
    IsComponentSplittingOnBall (g i) (fun a y => ∑ j, A a j * u i j y) (o i) R (ε i)
  let A := fun i => Classical.epsilon (P i)
  have hA : ∀ᶠ i in atTop, P i (A i) := hex.mono fun _ hi => Classical.epsilon_spec hi
  let w := fun i a (y : M i) => ∑ j, A i a j * u i j y
  let C := fun i => (A i)⁻¹
  have hCu : ∀ᶠ i in atTop, (fun a y => ∑ j, C i a j * w i j y) = u i := by
    filter_upwards [hA] with i hi
    funext a y
    change ((A i)⁻¹ *ᵥ (A i *ᵥ fun j => u i j y)) a = _
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hi.1, Matrix.one_mulVec]
  have hvol := hratio hs hsR
  have hobs := tendsto_gradientGram_entry_of_reference_splittings M g o w C
    hsR hδ hε (div_pos (hVt (hs.trans_le hsR)) (hVt hs)).le (by
      filter_upwards [hA, hCu, href, hvol] with i hi hc hf hv
      exact ⟨hi.2, hc.symm ▸ hf, hv⟩) a b
  let F := fun i (x : M i) => ENNReal.ofReal
    |(g i).inner x (gradFun (g i) (u i a) x) (gradFun (g i) (u i b) x) -
      if a = b then 1 else 0|
  have hRlim : Tendsto (fun i => ∫⁻ x, F i x ∂(vol i)[|B i R]) atTop (𝓝 0) := by
    apply hobs.congr'
    filter_upwards [hCu] with i hi
    have ha := congrFun hi a
    have hb := congrFun hi b
    simp only [F, vol, B, gradientGram, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply,
      ← ofReal_norm, Real.norm_eq_abs]
    rw [ha, hb]
  have hbound := ENNReal.Tendsto.const_mul hRlim
    (Or.inr (ENNReal.ofReal_ne_top : ENNReal.ofReal (V R / V r) ≠ ⊤))
  rw [mul_zero] at hbound
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [hratio hr hrR] with i hmass
  obtain ⟨h0, hfin⟩ := riemannianBall_volume_ne_zero_ne_top (g i) (hg i) (o i) hr
  exact ProbabilityTheory.lintegral_cond_le_of_mass_le (riemannianBallOf_mono _ _ hrR) h0 hfin
    (riemannianBall_volume_ne_zero_ne_top (g i) (hg i) (o i) (hr.trans_le hrR)).2 hmass _ le_rfl

end DifferentialGeometry
