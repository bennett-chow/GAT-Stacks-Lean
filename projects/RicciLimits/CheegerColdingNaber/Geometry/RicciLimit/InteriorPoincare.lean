/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.Poincare
import CheegerColdingNaber.Geometry.Comparison.RicciInteriorBallLimit
import CheegerColdingNaber.Geometry.RicciLimit.InteriorBallHausdorff
import CheegerColdingNaber.Topology.MetricSpace.HausdorffSelection
import CheegerColdingNaber.MeasureTheory.PointwiseEnergyRestriction

/-! Local Poincare at every interior center in the original measured realization. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory NNReal BoundedContinuousFunction
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Geometry.Operator Integral.Measure BonnetMyers _root_.Metric
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Every strictly interior center and scale satisfies the normalized local
Poincare inequality for the original intrinsic upper-slope energy and measure. -/
private theorem integral_cond_variance_le_interior_pointwise_energy_of_local_ricci_limit
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) {R : ℝ} (hR : 0 < R)
    (hRic : ∀ a : ℝ, 0 < a → ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (3 * R))
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(a ^ 2))))
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) R → Z)
    (he : ∀ i x y, edist (e i x) (e i y) =
      riemannianEDistOf (g i) (x : M i) (y : M i))
    (L : TopologicalSpace.NonemptyCompacts Z)
    (hL : Tendsto (fun i => hausdorffDist (range (e i)) (L : Set Z)) atTop (𝓝 0))
    (ν : ProbabilityMeasure Z) (p : Z) (z : L) {r : ℝ} (hr : 0 < r)
    (hmargin : dist (z : Z) p + 3 * r < R)
    (F : Z → ℝ) {A : ℝ≥0} (hF : LipschitzWith A F) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) R hR).map (e i))
      atTop (𝓝 ν) →
    Tendsto (fun i => e i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]; exact bot_le⟩) atTop (𝓝 p) →
    (∫ x, (F x - ∫ y, F y ∂(ν : Measure Z)[|ball (z : Z) r]) ^ 2
      ∂(ν : Measure Z)[|ball (z : Z) r]) ≤
      (8 * r ^ 2 * (2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        (3 : ℝ) ^ Module.finrank ℝ E) *
      (∫ x : L, (pointwiseLipschitz (F ∘ (Subtype.val : L → Z)) x).toReal ^ 2
        ∂((ν : Measure Z).comap Subtype.val)[|ball z (3 * r)]) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace I (M i)
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  dsimp only
  intro hν hp
  let X (i : ℕ) : Type _ := riemannianClosedBallOf (g i) (o i) R
  let : ∀ i, CompactSpace (X i) := fun i =>
    isCompact_iff_compactSpace.mp ((hg i).closedEBall_isCompact (o i) R)
  let oi (i : ℕ) : X i := ⟨o i, by
    change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
    rw [riemannianEDistOf_self]; exact bot_le⟩
  have hed (i : ℕ) (x y : M i) : edist x y = riemannianEDistOf (g i) x y := rfl
  have hei (i : ℕ) : Isometry (e i) := fun x y => (he i x y).trans (hed i x y).symm
  obtain ⟨a, ha, haR⟩ := exists_between (show dist (z : Z) p < R - 3 * r by linarith)
  have ha0 : 0 ≤ a := dist_nonneg.trans ha.le
  have hsum : a + 3 * r < R := by linarith
  obtain ⟨x, hxa, hx⟩ := exists_source_tendsto_with_distance_bound
    X e hei oi hL hp z.property ha
  have hxab (i : ℕ) : (x i : M i) ∈ riemannianClosedBallOf (g i) (o i) a := by
    change riemannianEDistOf (g i) (o i) (x i : M i) ≤ ENNReal.ofReal a
    rw [← hed, edist_dist, dist_comm]
    exact ENNReal.ofReal_le_ofReal (hxa i)
  let hsub (i : ℕ) := riemannianClosedBallOf_subset_of_add_radius_le (g i)
    ha0 (by positivity : 0 ≤ 3 * r) hsum.le (hxab i)
  let es (i : ℕ) := e i ∘ Set.inclusion (hsub i)
  have hes (i : ℕ) (v w : riemannianClosedBallOf (g i) (x i : M i) (3 * r)) :
      edist (es i v) (es i w) = riemannianEDistOf (g i) (v : M i) (w : M i) := he i _ _
  let T : TopologicalSpace.NonemptyCompacts Z :=
    ⟨⟨(L : Set Z) ∩ closedBall (z : Z) (3 * r),
      L.isCompact.inter_right isClosed_closedBall⟩,
      ⟨z, z.property, mem_closedBall_self (by positivity)⟩⟩
  have hTHaus := tendsto_hausdorff_riemannian_inner_closedBall
    M g hg o ha0 (by positivity : 0 ≤ 3 * r) hsum.le e he x hxab L hL (z : Z) hx
  let : Nonempty Z := ⟨p⟩
  let νT := (ν.toFiniteMeasure.restrict (ball (z : Z) (3 * r))).normalize
  obtain ⟨_, hpos, hweak⟩ := local_ricci_interior_ball_limit
    M g hg o (by norm_num : 0 ≤ (1 : ℝ)) ha0 (by positivity : 0 < 3 * r)
    hsum x hxab (hRic 1 zero_lt_one) e he L hL ν p (z : Z) hν hp hx
  have hpos' : ν.toFiniteMeasure (ball (z : Z) (3 * r)) ≠ 0 := by
    intro hz
    apply hpos
    simpa only [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
      ENNReal.coe_zero] using congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) hz
  have hνT : (νT : Measure Z) = (ν : Measure Z)[|ball (z : Z) (3 * r)] :=
    FiniteMeasure.toMeasure_normalize_restrict_eq_cond _ _ hpos'
  have hsupp := support_eq_of_riemannianBall_realization_of_eventually_local_ricci
    M g hg o (by norm_num : 0 ≤ (1 : ℝ)) hR (hRic 1 zero_lt_one) e he L ν hL hν
  have haeL : ∀ᵐ w ∂(ν : Measure Z), w ∈ (L : Set Z) := by
    rw [ae_iff, ← hsupp]
    exact (ν : Measure Z).measure_compl_support
  have haeT : ∀ᵐ w ∂(νT : Measure Z), w ∈ (T : Set Z) := by
    rw [hνT]
    have hh : ∀ᵐ w ∂(ν : Measure Z)[|ball (z : Z) (3 * r)], w ∈ (L : Set Z) :=
      Measure.ae_smul_measure (ae_restrict_of_ae haeL) _
    filter_upwards [hh, ProbabilityTheory.ae_cond_mem (μ := (ν : Measure Z))
      (s := ball (z : Z) (3 * r)) measurableSet_ball] with w hw hb
    exact ⟨hw, (show dist w (z : Z) < 3 * r from hb).le⟩
  have hνTT : (νT : Measure Z) (T : Set Z) = 1 := by
    have hh := congrArg (fun μ : Measure Z => μ univ)
      (Measure.restrict_eq_self_of_ae_mem haeT)
    simpa only [Measure.restrict_apply MeasurableSet.univ, univ_inter, measure_univ] using hh
  have hRicT (q : ℝ) (hq : 0 < q) : ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (x i : M i) (3 * (3 * r)))
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))) := by
    filter_upwards [hRic q hq] with i hi
    apply ricciBoundedBelowOn_mono _ hi
    intro y hy
    change riemannianEDistOf (g i) (o i) y < ENNReal.ofReal (3 * R)
    calc
      riemannianEDistOf (g i) (o i) y ≤
          riemannianEDistOf (g i) (o i) (x i : M i) +
            riemannianEDistOf (g i) (x i : M i) y := riemannianEDistOf_triangle _ _ _ _
      _ ≤ ENNReal.ofReal a + riemannianEDistOf (g i) (x i : M i) y :=
        add_le_add (hxab i) le_rfl
      _ < ENNReal.ofReal a + ENNReal.ofReal (3 * (3 * r)) :=
        ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hy
      _ = ENNReal.ofReal (a + 3 * (3 * r)) :=
        (ENNReal.ofReal_add ha0 (by positivity)).symm
      _ ≤ ENNReal.ofReal (3 * R) := ENNReal.ofReal_le_ofReal (by linarith)
  have hPI := integral_cond_variance_le_euclidean_pointwise_energy_of_local_ricci_limit
    M g hg (fun i => (x i : M i)) hn hr hRicT es hes T hTHaus νT hνTT (z : Z) F hF
    hweak hx
  have hcond : (νT : Measure Z)[|ball (z : Z) r] = (ν : Measure Z)[|ball (z : Z) r] := by
    rw [hνT, ProbabilityTheory.cond_cond_eq_cond_inter measurableSet_ball measurableSet_ball,
      inter_eq_right.mpr (ball_subset_ball (by linarith : r ≤ 3 * r))]
  rw [hcond, hνT] at hPI
  have hFI : LipschitzWith A (F ∘ (Subtype.val : L → Z)) :=
    fun x y => hF (x : Z) (y : Z)
  have hE := integral_pointwise_energy_closedBall_restriction_le
    (ν : Measure Z) L.isCompact.measurableSet haeL z (3 * r) F hFI
  exact hPI.trans (mul_le_mul_of_nonneg_left hE (by positivity))

/-- Every strictly interior center and scale satisfies the normalized local
Poincare inequality for functions defined on the actual limit itself, using
its original intrinsic upper-slope energy and conditional measure. -/
theorem integral_cond_variance_le_intrinsic_pointwise_energy_of_local_ricci_limit
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) {R : ℝ} (hR : 0 < R)
    (hRic : ∀ a : ℝ, 0 < a → ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (3 * R))
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(a ^ 2))))
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) R → Z)
    (he : ∀ i x y, edist (e i x) (e i y) =
      riemannianEDistOf (g i) (x : M i) (y : M i))
    (L : TopologicalSpace.NonemptyCompacts Z)
    (hL : Tendsto (fun i => hausdorffDist (range (e i)) (L : Set Z)) atTop (𝓝 0))
    (ν : ProbabilityMeasure Z) (p : Z) (z : L) {r : ℝ} (hr : 0 < r)
    (hmargin : dist (z : Z) p + 3 * r < R)
    (F : L → ℝ) {A : ℝ≥0} (hF : LipschitzWith A F) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) R hR).map (e i))
      atTop (𝓝 ν) →
    Tendsto (fun i => e i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]; exact bot_le⟩) atTop (𝓝 p) →
    (∫ x : L, (F x - ∫ y : L, F y
      ∂((ν : Measure Z).comap Subtype.val)[|ball z r]) ^ 2
      ∂((ν : Measure Z).comap Subtype.val)[|ball z r]) ≤
      (8 * r ^ 2 * (2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        (3 : ℝ) ^ Module.finrank ℝ E) *
      (∫ x : L, (pointwiseLipschitz F x).toReal ^ 2
        ∂((ν : Measure Z).comap Subtype.val)[|ball z (3 * r)]) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hν hp
  let F₀ : Z → ℝ := Function.extend (Subtype.val : L → Z) F (fun _ => 0)
  have hF₀ (x : L) : F₀ x = F x := Subtype.val_injective.extend_apply _ _ x
  have hlocal : LipschitzOnWith A F₀ (L : Set Z) := by
    intro x hx y hy
    have hh := hF ⟨x, hx⟩ ⟨y, hy⟩
    simpa only [← hF₀ ⟨x, hx⟩, ← hF₀ ⟨y, hy⟩, Subtype.edist_eq] using hh
  obtain ⟨G, hG, hFG⟩ := hlocal.extend_real
  have hGF : G ∘ (Subtype.val : L → Z) = F := by
    funext x
    exact (hFG x.property).symm.trans (hF₀ x)
  have hPI := integral_cond_variance_le_interior_pointwise_energy_of_local_ricci_limit
    M g hg o hn hR hRic e he L hL ν p z hr hmargin G hG hν hp
  have hsupp := support_eq_of_riemannianBall_realization_of_eventually_local_ricci
    M g hg o (by norm_num : 0 ≤ (1 : ℝ)) hR (hRic 1 zero_lt_one) e he L ν hL hν
  have haeL : ∀ᵐ w ∂(ν : Measure Z), w ∈ (L : Set Z) := by
    rw [ae_iff, ← hsupp]
    exact (ν : Measure Z).measure_compl_support
  have hmap : (((ν : Measure Z).comap (Subtype.val : L → Z))[|ball z r]).map
      Subtype.val = (ν : Measure Z)[|ball (z : Z) r] := by
    have hh := ProbabilityTheory.map_cond_preimage
      ((ν : Measure Z).comap (Subtype.val : L → Z))
      (f := (Subtype.val : L → Z)) measurable_subtype_coe
      (A := ball (z : Z) r) measurableSet_ball
    have hpush : ((ν : Measure Z).comap (Subtype.val : L → Z)).map
        (Subtype.val : L → Z) = (ν : Measure Z) := by
      have hemb : MeasurableEmbedding (Subtype.val : L → Z) :=
        MeasurableEmbedding.subtype_coe L.isCompact.measurableSet
      have hh' := hemb.map_comap (ν : Measure Z)
      rw [Subtype.range_coe] at hh'
      exact hh'.trans (Measure.restrict_eq_self_of_ae_mem haeL)
    rw [hpush] at hh
    have hball : (Subtype.val : L → Z) ⁻¹' ball (z : Z) r = ball z r := rfl
    rwa [hball] at hh
  have hmean : (∫ y, G y ∂(ν : Measure Z)[|ball (z : Z) r]) =
      ∫ y : L, F y ∂((ν : Measure Z).comap Subtype.val)[|ball z r] := by
    rw [← hmap, integral_map measurable_subtype_coe.aemeasurable
      hG.continuous.measurable.aestronglyMeasurable]
    exact congrArg (fun f : L → ℝ => ∫ y, f y
      ∂((ν : Measure Z).comap Subtype.val)[|ball z r]) hGF
  let m := ∫ y : L, F y ∂((ν : Measure Z).comap Subtype.val)[|ball z r]
  have hm : AEStronglyMeasurable (fun x : Z => (G x - m) ^ 2)
      ((((ν : Measure Z).comap (Subtype.val : L → Z))[|ball z r]).map Subtype.val) :=
    ((hG.continuous.sub (continuous_const (y := m))).pow 2).measurable.aestronglyMeasurable
  rw [hmean, ← hmap, integral_map measurable_subtype_coe.aemeasurable hm] at hPI
  have hval (x : L) : G (x : Z) = F x := congrFun hGF x
  simpa only [hGF, hval] using hPI
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
