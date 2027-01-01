/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.IntrinsicAdaptivePatchEnergySequence
import CheegerColdingNaber.MeasureTheory.InteriorMassExhaustion
import CheegerColdingNaber.Geometry.RicciLimit.GeometricPointwiseEnergy
import CheegerColdingNaber.Geometry.RicciLimit.GeometricSampledEnergy
import CheegerColdingNaber.MeasureTheory.PointwiseLipschitzEnergy
import CheegerColdingNaber.Geometry.RicciLimit.LocalMeasuredGeometry
import CheegerColdingNaber.MeasureTheory.AmbientSampledEnergyCover
import CheegerColdingNaber.Geometry.Comparison.RicciMeasuredSupport
import CheegerColdingNaber.Geometry.Comparison.RicciBallInterior
import CheegerColdingNaber.Geometry.Comparison.RicciBallLimitDoubling
import CheegerColdingNaber.MeasureTheory.CompactMeasureTransport

/-! Lipschitz upper-energy recovery on the original varying manifolds.
The energy bound uses the actual intrinsic pointwise upper slope on the same
normalized limit measure. No recovery sequence or minimal gradient is assumed. -/

universe v
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory NNReal
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry BonnetMyers _root_.Metric Filter _root_.Topology Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Every tolerance admits actual competitors eventually on the original source
manifolds, with Lipschitz constant at most A plus the tolerance, uniform
realization error below it, and normalized energy bounded by the intrinsic
pointwise upper-slope energy plus the same tolerance. -/
theorem eventually_exists_local_ricci_pointwise_energy_recovery
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {R : ℝ} (hR : 0 < R)
    (hRic : ∀ q : ℝ, 0 < q → ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (3 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {Z : Type v} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) R → Z)
    (he : ∀ i x y, edist (e i x) (e i y) =
      riemannianEDistOf (g i) (x : M i) (y : M i))
    (L : TopologicalSpace.NonemptyCompacts Z)
    (hL : Tendsto (fun i => hausdorffDist (range (e i)) (L : Set Z)) atTop (𝓝 0))
    (ν : ProbabilityMeasure Z) (hνL : (ν : Measure Z) (L : Set Z) = 1) (p : Z)
    (F : Z → ℝ) {A : ℝ≥0} (hF : LipschitzWith A F) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) R hR).map (e i))
      atTop (𝓝 ν) →
    Tendsto (fun i => e i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]; exact bot_le⟩) atTop (𝓝 p) →
    ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, ∃ u : M i → ℝ,
      (∀ x y, edist (u x) (u y) ≤ ENNReal.ofReal ((A : ℝ) + η) *
        riemannianEDistOf (g i) x y) ∧
      (∀ x : riemannianClosedBallOf (g i) (o i) R, |u x - F (e i x)| < η) ∧
      (∫ x in riemannianBallOf (g i) (o i) R, Geometry.Operator.normGradSqFun (g i) u x
        ∂riemannianVolumeMeasure I (M i) (g i)) /
        (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) R) ≤
      (∫ x : L, (pointwiseLipschitz (F ∘ (Subtype.val : L → Z)) x).toReal ^ 2
        ∂((ν : Measure Z).comap Subtype.val)) + η := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hν hp η hη
  let σ := fun x : L => (pointwiseLipschitz (F ∘ (Subtype.val : L → Z)) x).toReal
  let μ := (ν : Measure Z).comap (Subtype.val : L → Z)
  let E₀ := ∫ x, σ x ^ 2 ∂μ
  have hFI : LipschitzWith A (F ∘ (Subtype.val : L → Z)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact hF.dist_le_mul (x : Z) (y : Z)
  have hA : 0 ≤ (A : ℝ) := A.coe_nonneg
  have hAone : 0 < (A : ℝ) + 1 := by positivity
  let ε := η / (16 * ((A : ℝ) + 1) ^ 2)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨_, hball, _, _⟩ := local_measured_riemannianBall_geometry
    M g hg o hR hRic e he L hL ν hνL p hν hp
  obtain ⟨t, _, ht, hcollar⟩ := exists_smaller_closedBall_compl_real_lt
    (ν : Measure Z) p hR hε hball
  let G : Set L := (Subtype.val : L → Z) ⁻¹' closedBall p t
  have hG : MeasurableSet G := measurable_subtype_coe measurableSet_closedBall
  let δ : ℝ := min 1 (η / (64 * ((A : ℝ) + 1)))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδone : δ ≤ 1 := min_le_left _ _
  have hδbound : δ * (64 * ((A : ℝ) + 1)) ≤ η :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hδerror : 2 * A * δ + δ ^ 2 ≤ η / 32 := by
    nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδone)]
  obtain ⟨β, hβ, hcover⟩ := exists_pointwise_energy_cover_of_local_ricci_limit
    M g hg o hR hRic e he L hL ν hνL p F hFI hδ hG ht hε
    (fun x hx => hx) hν hp
  let θ : ℝ := min 1 η
  have hθ : 0 < θ := lt_min (by norm_num) hη
  have hθone : θ ≤ 1 := min_le_left _ _
  have hθη : θ ≤ η := min_le_right _ _
  let c : ℝ≥0 := ⟨β / 4, (by positivity)⟩
  have hc : 0 < c := by change 0 < β / 4; positivity
  have hcR : (0 : ℝ) < c := hc
  let ξ : ℝ≥0 := ⟨c * θ / (8 * ((A : ℝ) + 1)), (by positivity)⟩
  have hξ : 0 < ξ := by change 0 < (c : ℝ) * θ / (8 * ((A : ℝ) + 1)); positivity
  have hξeq : (ξ : ℝ) * (8 * ((A : ℝ) + 1)) = c * θ := by
    change ((c : ℝ) * θ / (8 * ((A : ℝ) + 1))) * (8 * ((A : ℝ) + 1)) = c * θ
    field_simp
  let C : ℝ≥0 := A + 4 * A * ξ / c
  have hCeq : (C : ℝ) = A + 4 * A * ξ / c := by
    simp only [C, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat]
  have hCθ : (C : ℝ) ≤ A + θ := by
    rw [hCeq]
    have hh : 4 * (A : ℝ) * ξ / c ≤ θ := by
      apply (div_le_iff₀ hcR).mpr
      nlinarith [ξ.coe_nonneg, mul_nonneg hA ξ.coe_nonneg]
    linarith
  have hCone : (C : ℝ) ≤ A + 1 := by linarith
  have hCη : (C : ℝ) ≤ A + η := by linarith
  let χ : ℝ≥0 := ⟨δ, hδ.le⟩
  have hχ : 0 < χ := hδ
  let ψ : ℝ := η / (8 * (6 / β) ^ Module.finrank ℝ E)
  have hψ : 0 < ψ := by dsimp only [ψ]; positivity
  have hψeq : ψ * (6 / β) ^ Module.finrank ℝ E = η / 8 := by
    dsimp only [ψ]
    field_simp
  let Rmax : ℝ := η / (8 * ((A : ℝ) + 1) * ((ξ : ℝ) + 1))
  have hRmax : 0 < Rmax := by dsimp only [Rmax]; positivity
  have hRmaxeq : Rmax * (8 * ((A : ℝ) + 1) * ((ξ : ℝ) + 1)) = η := by
    dsimp only [Rmax]
    field_simp
  have happrox : 4 * (A : ℝ) * ξ * Rmax < η := by
    have hh : 4 * (A : ℝ) * ξ < 8 * ((A : ℝ) + 1) * ((ξ : ℝ) + 1) := by
      nlinarith [ξ.coe_nonneg, mul_nonneg hA ξ.coe_nonneg]
    have hb := mul_lt_mul_of_pos_right hh hRmax
    nlinarith
  let r : ℕ → ℝ≥0 := fun n => 1 / ((n : ℝ≥0) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp only [r]; positivity
  have hrzero : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 0) := by
    simpa only [r, NNReal.coe_div, NNReal.coe_one, NNReal.coe_add, NNReal.coe_natCast] using
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨m, hm, J, hJ, z, s, Rj, hz, hs, hcoarse, hgap, hmass, hcost⟩ :=
    hcover ξ χ hξ hχ ψ Rmax hψ hRmax r hr hrzero
  let : Fintype J := hJ
  let a (j : J) : ℝ≥0 := ⟨Rj j, (hs j).2.1.le.trans (hs j).2.2.1.le⟩
  let K (j : J) : ℝ≥0 := ⟨min (A : ℝ) (σ (z j) + δ + χ),
    le_min hA (by dsimp only [σ]; positivity)⟩
  have hsep (j k : J) (hjk : j ≠ k) (x : Z) (hx : x ∈ closedBall (z j : Z) (s j))
      (y : Z) (hy : y ∈ closedBall (z k : Z) (s k)) :
      (c : ℝ) * ((a j : ℝ) + a k) ≤ dist x y := by
    calc
      (c : ℝ) * ((a j : ℝ) + a k) ≤ (β / 4) * (2 * (r m : ℝ)) := by
        apply mul_le_mul_of_nonneg_left ?_ hcR.le
        change Rj j + Rj k ≤ 2 * (r m : ℝ)
        linarith [(hs j).2.2.2.1, (hs k).2.2.2.1]
      _ = β * (r m : ℝ) / 2 := by ring
      _ ≤ min (s j) (s k) := le_min (hs j).1.le (hs k).1.le
      _ ≤ dist x y := hgap j k hjk x hx y hy
  let U := ⋃ j, ball (z j : Z) (s j)
  have hGimage : (Subtype.val : L → Z) '' G = closedBall p t ∩ (L : Set Z) := by
    calc
      _ = (Subtype.val : L → Z) '' ((Subtype.val : L → Z) ⁻¹' closedBall p t) := rfl
      _ = closedBall p t ∩ range (Subtype.val : L → Z) := image_preimage_eq_inter_range
      _ = _ := by rw [Subtype.range_coe]
  have hLnull : (ν : Measure Z) (L : Set Z)ᶜ = 0 := by
    rw [measure_compl L.isCompact.measurableSet (measure_ne_top _ _),
      measure_univ, hνL, tsub_self]
  have hGcompl : (ν : Measure Z).real ((Subtype.val : L → Z) '' G)ᶜ =
      (ν : Measure Z).real (closedBall p t)ᶜ := by
    rw [hGimage, measureReal_compl (measurableSet_closedBall.inter L.isCompact.measurableSet),
      measureReal_compl measurableSet_closedBall]
    congr 1
    rw [Measure.real, Measure.real, measure_inter_conull hLnull]
  have hmassR : (ν : Measure Z).real (Subtype.val '' G \ U) < ε := by
    have hh := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hmass
    change ((ν : Measure Z) (Subtype.val '' G \ U)).toReal < ε
    simpa only [ENNReal.toReal_ofReal hε.le] using! hh
  have hU : (ν : Measure Z).real Uᶜ < 2 * ε := by
    have hsub : Uᶜ ⊆ ((Subtype.val : L → Z) '' G)ᶜ ∪ (Subtype.val '' G \ U) := by
      intro x hx
      by_cases h : x ∈ (Subtype.val : L → Z) '' G
      · exact Or.inr ⟨h, hx⟩
      · exact Or.inl h
    have hh := (measureReal_mono (μ := (ν : Measure Z)) hsub).trans
      (measureReal_union_le _ _)
    rw [hGcompl] at hh
    linarith
  have hmassBudget : (C : ℝ) ^ 2 * (ν : Measure Z).real Uᶜ ≤ η / 8 := by
    have hCsq : (C : ℝ) ^ 2 ≤ ((A : ℝ) + 1) ^ 2 := by nlinarith [C.coe_nonneg]
    have hh := mul_le_mul hCsq hU.le (measureReal_nonneg) (sq_nonneg _)
    have heq : ((A : ℝ) + 1) ^ 2 * (2 * ε) = η / 8 := by
      dsimp only [ε]
      field_simp
      norm_num
    exact hh.trans_eq heq
  have hcostBudget : (∑ j, (K j : ℝ) ^ 2 * (ν : Measure Z).real (ball (z j : Z) (s j))) +
      (C : ℝ) ^ 2 * (ν : Measure Z).real Uᶜ ≤ E₀ + η / 2 := by
    change (∑ j, (K j : ℝ) ^ 2 * (ν : Measure Z).real (ball (z j : Z) (s j))) ≤
      E₀ + ((2 * A * δ + δ ^ 2) + ψ * (6 / β) ^ Module.finrank ℝ E +
        (2 * A * δ + δ ^ 2)) at hcost
    rw [hψeq] at hcost
    linarith
  have hsource := eventually_exists_intrinsic_adaptive_patch_energy
    M g hg o hR e he L hL hF hc hξ (fun j => (z j : Z)) s Rj a K
    (fun j => (hs j).2.1.trans (hs j).2.2.1)
    (fun j => (hs j).2.2.2.1) (fun j => by
      change min (A : ℝ) (σ (z j) + δ + χ) ≤ A
      exact min_le_left _ _)
    (fun j => (hs j).2.2.1) hcoarse hsep ν (fun j => (hs j).2.2.2.2) hν (η / 4)
    (by positivity)
  filter_upwards [hsource] with i hi
  obtain ⟨u, hu, happ, henergy⟩ := hi
  refine ⟨u, ?_, ?_, ?_⟩
  · intro x y
    apply (hu x y).trans
    apply mul_le_mul ?_ le_rfl (by positivity) (by positivity)
    change (C : ℝ≥0∞) ≤ ENNReal.ofReal ((A : ℝ) + η)
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hCη
  · intro x
    exact (happ x).trans_lt ((mul_le_mul_of_nonneg_left hm.le
      (by positivity : 0 ≤ 4 * (A : ℝ) * ξ)).trans_lt happrox)
  · change _ ≤ E₀ + η
    change _ ≤ (∑ j, (K j : ℝ) ^ 2 * (ν : Measure Z).real (ball (z j : Z) (s j))) +
      (C : ℝ) ^ 2 * (ν : Measure Z).real Uᶜ + η / 4 at henergy
    linarith
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
