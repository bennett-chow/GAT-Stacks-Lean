/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.PointedMeasuredHarmonicGeometry
import CheegerColdingNaber.MeasureTheory.PointwiseQuadraticEnergy
import CheegerColdingNaber.Geometry.RicciLimit.HarmonicGramMinimalSlope
import CheegerColdingNaber.Analysis.Sobolev.MinimalPointwiseSlope
import CheegerColdingNaber.Analysis.Sobolev.RelaxedCoordinateEnergy
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import CheegerColdingNaber.Geometry.RicciLimit.PointedMeasuredHarmonicGram
import CheegerColdingNaber.Geometry.RicciLimit.LocalMeasuredGeometry
import CheegerColdingNaber.Geometry.Comparison.RicciBoundLimit

/-! One original harmonic limit with exact relaxed energy on its coordinate span.
The same subsequence, embeddings and normalized measure serve every direction. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal BigOperators
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature
  Integral.Measure Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- The original B8 harmonic Gram data construct one pointed measured limit
with full geometric measure control and unit intrinsic upper-slope energy for
each unit coordinate combination. On one full-measure set, every coordinate
combination has squared upper slope equal to the squared Euclidean coefficient norm.
Every L2 coordinate combination also has the constant Euclidean coefficient norm
as its minimal relaxed slope, and that squared norm as its relaxed energy. -/
theorem exists_pointed_measured_harmonic_gram_limit_with_relaxed_energy
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    (κ : ℕ → ℝ) (hκ : ∀ i, 0 ≤ κ i) (hκzero : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 8)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-κ i) / 16))
    {k : ℕ} (u : ∀ i, Fin k → M i → ℝ)
    (hu : ∀ i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u i j) (riemannianBallOf (g i) (o i) 8))
    (hharm : ∀ i j x, x ∈ riemannianBallOf (g i) (o i) 8 →
      laplacian (LeviCivita (g i)) (g i) (u i j) x = 0)
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) 1 → Z)
    (he : ∀ i x y, edist (e i x) (e i y) = riemannianEDistOf (g i) (x : M i) (y : M i))
    (S : TopologicalSpace.NonemptyCompacts Z)
    (hHaus : Tendsto (fun i => Metric.hausdorffDist (range (e i)) (S : Set Z))
      atTop (𝓝 0)) :
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
    let νs := fun i => (riemannianBallProbability (g i) (hg i) (o i) 1
      (by norm_num)).map (e i)
    (∀ i j l, IntegrableOn (fun x =>
      ((g i).inner x (gradFun (g i) (u i j) x) (gradFun (g i) (u i l) x) -
        if j = l then 1 else 0) ^ 2) (riemannianBallOf (g i) (o i) 8)
      (riemannianVolumeMeasure I (M i) (g i))) →
    (∀ i j l, (∫ x in riemannianBallOf (g i) (o i) 8,
      ((g i).inner x (gradFun (g i) (u i j) x) (gradFun (g i) (u i l) x) -
        if j = l then 1 else 0) ^ 2 ∂riemannianVolumeMeasure I (M i) (g i)) ≤
      (κ i) ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
        (riemannianBallOf (g i) (o i) 8)) →
    ∃ O ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : Fin k → Z → ℝ,
      ∃ ν : ProbabilityMeasure Z, Tendsto (νs ∘ φ) atTop (𝓝 ν) ∧
      (ν : Measure Z) (S : Set Z) = 1 ∧
      (ν : Measure Z).support = (S : Set Z) ∧
      (ν : Measure Z) (Metric.ball O 1) = 1 ∧
      IsUnifLocDoublingMeasure ((ν : Measure Z).comap (Subtype.val : S → Z)) ∧
      (∀ z ∈ S, ∀ r s : ℝ, 0 < r → r ≤ s → dist z O + s < 1 →
        (ν : Measure Z) (Metric.closedBall z s) ≤
          ENNReal.ofReal ((s / r) ^ Module.finrank ℝ E) *
            (ν : Measure Z) (Metric.closedBall z r)) ∧
      Tendsto (fun i => e (φ i) ⟨o (φ i), by
        change riemannianEDistOf (g (φ i)) (o (φ i)) (o (φ i)) ≤ ENNReal.ofReal 1
        rw [riemannianEDistOf_self]
        exact bot_le⟩) atTop (𝓝 O) ∧
      (∀ j, F j O = 0) ∧
      (∀ j, LipschitzWith 1 (F j)) ∧
      LipschitzOnWith 1 (fun x => WithLp.toLp 2 (fun j => F j x)) (S : Set Z) ∧
      (∀ c : Fin k → ℝ, (∑ j, c j ^ 2) = 1 →
        LipschitzOnWith 1 (fun x => ∑ j, c j * F j x) (S : Set Z) ∧
        ∀ K : ℝ≥0, LipschitzOnWith K (fun x => ∑ j, c j * F j x) (S : Set Z) →
          1 ≤ (K : ℝ)) ∧
      (∀ c : Fin k → ℝ, (∑ j, c j ^ 2) = 1 →
        (∫ z : S, (Metric.pointwiseLipschitz
          ((fun x => ∑ j, c j * F j x) ∘ (Subtype.val : S → Z)) z).toReal ^ 2
            ∂((ν : Measure Z).comap Subtype.val)) = 1 ∧
        ∀ᵐ z ∂((ν : Measure Z).comap (Subtype.val : S → Z)),
          Metric.pointwiseLipschitz
            ((fun x => ∑ j, c j * F j x) ∘ (Subtype.val : S → Z)) z = 1) ∧
      (∀ᵐ z ∂((ν : Measure Z).comap (Subtype.val : S → Z)), ∀ c : Fin k → ℝ,
        (Metric.pointwiseLipschitz
          ((fun x => ∑ j, c j * F j x) ∘ (Subtype.val : S → Z)) z).toReal ^ 2 =
            ∑ j, c j ^ 2) ∧
      (∀ c : Fin k → ℝ,
        ∀ f : Lp ℝ 2 ((ν : Measure Z).comap (Subtype.val : S → Z)),
        (f =ᵐ[(ν : Measure Z).comap (Subtype.val : S → Z)]
          ((fun x => ∑ j, c j * F j x) ∘ (Subtype.val : S → Z))) →
        IsMinimalRelaxedSlope ((ν : Measure Z).comap (Subtype.val : S → Z)) f
          ((memLp_const (Real.sqrt (∑ j, c j ^ 2))).toLp
            (fun _ : S => Real.sqrt (∑ j, c j ^ 2))) ∧
        relaxedSlopeEnergy ((ν : Measure Z).comap (Subtype.val : S → Z)) f =
          ENNReal.ofReal (∑ j, c j ^ 2) ∧
        ∀ gmin : Lp ℝ 2 ((ν : Measure Z).comap (Subtype.val : S → Z)),
          IsMinimalRelaxedSlope ((ν : Measure Z).comap (Subtype.val : S → Z)) f gmin →
          ∀ A : Set S, (∫ x in A, gmin x ^ 2
            ∂((ν : Measure Z).comap (Subtype.val : S → Z))) =
              (∑ j, c j ^ 2) * ((ν : Measure Z).comap (Subtype.val : S → Z)).real A) ∧
      ∀ j, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
        ∀ x : riemannianClosedBallOf (g (φ i)) (o (φ i)) 1,
          |u (φ i) j x - u (φ i) j (o (φ i)) - F j (e (φ i) x)| < ε := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  dsimp only
  intro hGi hG
  obtain ⟨O, hO, φ, hφ, F, ν, hν, hνS, hsupp, hmass, hdouble, hcomp,
    hpoint, hzero, hF, hvec, hdir, happ⟩ :=
    exists_pointed_measured_harmonic_gram_limit_with_geometry
      M g hg o hn κ hκ hκzero hRic u hu hharm e he S hHaus hGi hG
  have hunit := unit_minimal_slope_of_harmonic_gram_limit
    (fun i => M (φ i)) (fun i => g (φ i)) (fun i => hg (φ i)) (fun i => o (φ i)) hn
    (fun i => κ (φ i)) (fun i => hκ (φ i)) (hκzero.comp hφ.tendsto_atTop)
    (fun i => hRic (φ i)) (fun i => u (φ i)) (fun i => hu (φ i)) (fun i => hharm (φ i))
    (fun i => e (φ i)) (fun i => he (φ i)) hF S (hHaus.comp hφ.tendsto_atTop) happ
    ν hνS O hpoint hν (fun i => hGi (φ i)) (fun i => hG (φ i))
  have hFI (j : Fin k) : LipschitzWith 1 (F j ∘ (Subtype.val : S → Z)) := by
    intro x y
    exact hF j x y
  let μ := (ν : Measure Z).comap (Subtype.val : S → Z)
  have hemb : MeasurableEmbedding (Subtype.val : S → Z) :=
    MeasurableEmbedding.subtype_coe S.isCompact.measurableSet
  let : IsProbabilityMeasure μ := hemb.isProbabilityMeasure_comap (by
    rw [show range (Subtype.val : S → Z) = (S : Set Z) from Subtype.range_coe]
    exact (mem_ae_iff_prob_eq_one S.isCompact.measurableSet).mpr hνS)
  have hmem (j : Fin k) : MemLp (F j ∘ (Subtype.val : S → Z)) 2 μ :=
    ContinuousMap.memLp μ ℝ (⟨_, (hFI j).continuous⟩ : C(S, ℝ))
  let U (j : Fin k) : Lp ℝ 2 μ := (hmem j).toLp _
  have hclass (c : Fin k → ℝ) : (∑ j, c j • U j) =ᵐ[μ]
      ((fun x => ∑ j, c j * F j x) ∘ (Subtype.val : S → Z)) := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j => c j • U j),
      ae_all_iff.mpr (fun j => Lp.coeFn_smul (c j) (U j)),
      ae_all_iff.mpr (fun j => (hmem j).coeFn_toLp)] with x h1 h2 h3
    rw [h1]
    change (∑ j, (c j • U j) x) = ∑ j, c j * F j x
    apply Finset.sum_congr rfl
    intro j _
    rw [h2 j]
    change c j * U j x = c j * F j x
    rw [show U j x = F j x from h3 j]
  have hminUnit (c : Fin k → ℝ) (hc : (∑ j, c j ^ 2) = 1) :
      IsMinimalRelaxedSlope μ (∑ j, c j • U j)
        ((memLp_const (1 : ℝ)).toLp (fun _ : S => (1 : ℝ))) :=
    (hunit c hc).2 _ (hclass c)
  have hupper (c : Fin k → ℝ) (hc : (∑ j, c j ^ 2) = 1) :
      (∫ z : S, (Metric.pointwiseLipschitz
        ((fun x => ∑ j, c j * F j x) ∘ (Subtype.val : S → Z)) z).toReal ^ 2 ∂μ) = 1 ∧
      ∀ᵐ z ∂μ, Metric.pointwiseLipschitz
        ((fun x => ∑ j, c j * F j x) ∘ (Subtype.val : S → Z)) z = 1 := by
    have hFc : LipschitzWith 1
        ((fun x => ∑ j, c j * F j x) ∘ (Subtype.val : S → Z)) := by
      intro x y
      exact (hunit c hc).1 x.property y.property
    have hae := hFc.ae_pointwiseLipschitz_eq_one_of_minimal _ (hclass c) (hminUnit c hc)
    refine ⟨?_, hae⟩
    calc
      _ = ∫ _ : S, (1 : ℝ) ∂μ := integral_congr_ae (hae.mono fun x hx => by
        dsimp only
        rw [hx, ENNReal.toReal_one, one_pow])
      _ = 1 := by simp
  have hquadratic := LipschitzWith.ae_all_pointwiseLipschitz_sq_eq_sum hFI μ
    (fun c hc => (hupper c hc).2)
  refine ⟨O, hO, φ, hφ, F, ν, hν, hνS, hsupp, hmass, hdouble, hcomp,
    hpoint, hzero, hF, hvec, hdir, hupper, hquadratic, ?_, happ⟩
  intro c f hf
  have heq : f = ∑ j, c j • U j := Lp.ext (hf.trans (hclass c).symm)
  rw [heq]
  refine ⟨isMinimalRelaxedSlope_sum_of_unit U hminUnit c, ?_, ?_⟩
  · simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
      relaxedSlopeEnergy_sum_of_unit U hminUnit c
  · intro gmin hgmin A
    exact hgmin.integral_sq_eq_of_unit U hminUnit c A
end DifferentialGeometry
