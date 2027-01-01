/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.OpenApproximation
import CheegerColdingNaber.MeasureTheory.ShadowPushforward
import Mathlib.Order.Filter.ENNReal
import CheegerColdingNaber.Geometry.Comparison.ModelCurvatureLimit
import CheegerColdingNaber.Geometry.Comparison.NormalizedDirectional

/-! Directional comparison for the original normalized measured Ricci limits.
The same source maps and measures survive the smooth-to-limit passage. Open
endpoints are exhausted from within; inner-radius approximation removes every
radial boundary issue without assuming null spheres. Source: Cheeger--Colding I,
Appendix A.2, p.473, and Proposition 1.35, pp.419--420. -/

noncomputable section
open Set Metric Filter TopologicalSpace MeasureTheory
open scoped Topology ENNReal

private theorem shadow_comparison_limit
    (X : ℕ → Type*) [∀ n, PseudoMetricSpace (X n)] [∀ n, MeasurableSpace (X n)]
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : ∀ n, FiniteMeasure (X n)) (f : ∀ n, X n → Y)
    (hf : ∀ n, AEMeasurable (f n) (ν n : Measure (X n)))
    {μ : FiniteMeasure Y} (hμ : Tendsto (fun n => (ν n).map (f n)) atTop (𝓝 μ))
    (p : ∀ n, X n) (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hdis : ∀ n, ∀ u v : X n, |dist (f n u) (f n v) - dist u v| ≤ δ n)
    (K : NonemptyCompacts Y) {p₀ : Y} (hp : Tendsto (fun n => f n (p n)) atTop (𝓝 p₀))
    {U : Set Y} (hU : IsOpen U) (hUK : U ⊆ K)
    (a b : ℝ) (A B : ℝ≥0∞) (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (hcomp : ∀ᶠ n in atTop,
      (ν n : Measure (X n)) (interior (f n ⁻¹' U)) * A ≤ B *
        (ν n : Measure (X n)) {x | a < dist (p n) x ∧ dist (p n) x ≤ b ∧
          ∃ z ∈ interior (f n ⁻¹' U), dist (p n) x + dist x z = dist (p n) z}) :
    (μ : Measure Y) U * A ≤ B *
      (μ : Measure Y) {x | a ≤ dist p₀ x ∧ dist p₀ x ≤ b ∧
        ∃ z ∈ K, dist p₀ x + dist x z = dist p₀ z} := by
  have hlow := FiniteMeasure.le_liminf_measure_interior_preimage X ν f hf hμ hδ
    (fun n x y => by have hh := (abs_le.mp (hdis n x y)).2; linarith) hU
  have hupp := FiniteMeasure.limsup_measure_source_radialShadow_le X ν f hf hμ p δ hδ hdis
    (K := fun _ => K) tendsto_const_nhds hp
    (a := fun _ => a) (b := fun _ => b) tendsto_const_nhds tendsto_const_nhds
    (B := fun n => {x | a < dist (p n) x ∧ dist (p n) x ≤ b ∧
      ∃ z ∈ interior (f n ⁻¹' U), dist (p n) x + dist x z = dist (p n) z})
    (by
      intro n x hx
      obtain ⟨ha, hb, z, hz, heq⟩ := hx
      exact ⟨ha.le, hb, z, hUK ((interior_subset : interior (f n ⁻¹' U) ⊆ f n ⁻¹' U) hz), heq⟩)
  calc
    _ ≤ (atTop.liminf (fun n => (ν n : Measure (X n)) (interior (f n ⁻¹' U)))) * A :=
      mul_le_mul' hlow le_rfl
    _ = atTop.liminf (fun n => (ν n : Measure (X n)) (interior (f n ⁻¹' U)) * A) :=
      by rw [ENNReal.liminf_mul_const_of_ne_top hA, mul_comm]
    _ ≤ atTop.limsup (fun n => B * (ν n : Measure (X n))
        {x | a < dist (p n) x ∧ dist (p n) x ≤ b ∧
          ∃ z ∈ interior (f n ⁻¹' U), dist (p n) x + dist x z = dist (p n) z}) :=
      liminf_le_limsup_of_frequently_le hcomp.frequently
    _ = B * atTop.limsup (fun n => (ν n : Measure (X n))
        {x | a < dist (p n) x ∧ dist (p n) x ≤ b ∧
          ∃ z ∈ interior (f n ⁻¹' U), dist (p n) x + dist x z = dist (p n) z}) :=
      ENNReal.limsup_const_mul_of_ne_top hB
    _ ≤ _ := mul_le_mul' le_rfl hupp

private theorem open_shadow_comparison
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y]
    (μ : Measure Y) (p : Y) {U : Set Y} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (a b : ℝ) (A B : ℝ≥0∞)
    (hcomp : ∀ V : Set Y, IsOpen V → V ⊆ U → ∀ K : NonemptyCompacts Y, V ⊆ K →
      μ V * A ≤ B * μ {x | a ≤ dist p x ∧ dist p x ≤ b ∧
        ∃ z ∈ K, dist p x + dist x z = dist p z}) :
    μ U * A ≤ B * μ {x | a ≤ dist p x ∧ dist p x ≤ b ∧
      ∃ z ∈ U, dist p x + dist x z = dist p z} := by
  let V : Ioi (0 : ℝ) → Set Y := fun r => (cthickening r Uᶜ)ᶜ
  have hV : Antitone V := fun _ _ h => compl_subset_compl.mpr (cthickening_mono h _)
  have hUnion : (⋃ r, V r) = U := by
    simp only [V, ← compl_iInter, iInter_subtype, mem_Ioi]
    rw [← closure_eq_iInter_cthickening, hU.isClosed_compl.closure_eq, compl_compl]
  have hsub (r : Ioi (0 : ℝ)) : closure (V r) ⊆ U := by
    have h1 : closure (V r) ⊆ (thickening r Uᶜ)ᶜ :=
      closure_minimal (compl_subset_compl.mpr (thickening_subset_cthickening _ _))
        isOpen_thickening.isClosed_compl
    exact h1.trans (by simpa only [compl_compl] using
      compl_subset_compl.mpr (self_subset_thickening r.property Uᶜ))
  conv_lhs => rw [← hUnion, hV.measure_iUnion, ENNReal.iSup_mul]
  apply iSup_le
  intro r
  by_cases hne : (V r).Nonempty
  · have hc : IsCompact (closure (V r)) :=
      (hUb.subset (subset_closure.trans (hsub r))).isCompact_closure
    let K : NonemptyCompacts Y := ⟨⟨closure (V r), hc⟩, hne.closure⟩
    have hcmp := hcomp (V r) isClosed_cthickening.isOpen_compl
      (subset_closure.trans (hsub r)) K subset_closure
    refine hcmp.trans (mul_le_mul' le_rfl (measure_mono ?_))
    rintro x ⟨ha, hb, z, hz, heq⟩
    exact ⟨ha, hb, z, hsub r hz, heq⟩
  · rw [not_nonempty_iff_eq_empty.mp hne, measure_empty, zero_mul]
    exact bot_le

open Bundle Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ProbabilityTheory
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

private theorem euclidean_annulus_comparison
    (n : ℕ) (hn : 0 < n) {a b c d : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (A B : ℝ≥0∞) (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (hcomp : ∀ q : ℝ, 0 < q →
      A * ENNReal.ofReal (hyperbolicRadialVolume q (n - 1) b -
        hyperbolicRadialVolume q (n - 1) a) ≤
      ENNReal.ofReal (hyperbolicRadialVolume q (n - 1) d -
        hyperbolicRadialVolume q (n - 1) c) * B) :
    A * ENNReal.ofReal (b ^ n - a ^ n) ≤ ENNReal.ofReal (d ^ n - c ^ n) * B := by
  let q := fun k : ℕ => 1 / ((k : ℝ) + 1)
  have hqpos (k : ℕ) : 0 < q k := by dsimp [q]; positivity
  have hqlim : Tendsto q atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hV (r : ℝ) (hr : 0 ≤ r) := tendsto_hyperbolicRadialVolume_zero (n - 1) r hr q
    (Eventually.of_forall fun k => (hqpos k).le) hqlim
  have hi := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((hV b (ha.trans hab)).sub (hV a ha))
  have ho := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((hV d (((ha.trans hab).trans hbc).trans hcd)).sub (hV c ((ha.trans hab).trans hbc)))
  have hh := le_of_tendsto_of_tendsto (ENNReal.Tendsto.const_mul hi (Or.inr hA))
    (ENNReal.Tendsto.mul_const ho (Or.inr hB)) (Eventually.of_forall fun k => hcomp (q k) (hqpos k))
  have hnat : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hnat
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [hyperbolicRadialVolume_zero, hnat, hcast, ← sub_div] at hh
  rw [ENNReal.ofReal_div_of_pos hnreal, ENNReal.ofReal_div_of_pos hnreal] at hh
  have hh' := mul_le_mul' hh (le_refl (ENNReal.ofReal (n : ℝ)))
  rw [mul_assoc A, ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hnreal).ne' ENNReal.ofReal_ne_top,
    mul_right_comm _ B, ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hnreal).ne'
      ENNReal.ofReal_ne_top] at hh'
  exact hh'

private theorem buffered_directional_limit
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    {q R a b c d η : ℝ} (hq : 0 ≤ q) (hR : 0 < R) (ha : 0 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c - η) (hcd : c ≤ d) (hη : 0 < η)
    (hRic : ∀ᶠ i in atTop, RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (F : ∀ i, riemannianClosedBallOf (g i) (o i) R → Y)
    (P : ∀ i, riemannianClosedBallOf (g i) (o i) R) (O p : Y)
    (hbase : ∀ i, F i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]; exact bot_le⟩ = O)
    (hp : Tendsto (fun i => F i (P i)) atTop (𝓝 p))
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hdis : ∀ i x y, |dist (F i x) (F i y) -
      (riemannianEDistOf (g i) (x : M i) (y : M i)).toReal| ≤ δ i)
    (hmargin : dist p O + d + 2 * η < R)
    (K : NonemptyCompacts Y) {U : Set Y} (hU : IsOpen U) (hUK : U ⊆ K)
    (hUann : ∀ z ∈ U, c < dist p z ∧ dist p z ≤ d)
    (μ : FiniteMeasure Y) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    let ν := fun i =>
      (riemannianVolumeMeasure I (M i) (g i) (riemannianBallOf (g i) (o i) R) /
        riemannianVolumeMeasure I (M i) (g i) (riemannianBallOf (g i) (o i) 1)).toNNReal •
          (riemannianBallProbability (g i) (hg i) (o i) R hR).toFiniteMeasure
    (∀ i, Measurable (F i)) →
    Tendsto (fun i => (ν i).map (F i)) atTop (𝓝 μ) →
    (μ : Measure Y) U *
      ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) b -
        hyperbolicRadialVolume q (Module.finrank ℝ E - 1) a) ≤
      ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (d + η) -
        hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (c - η)) *
        (μ : Measure Y) {x | a ≤ dist p x ∧ dist p x ≤ b ∧
          ∃ z ∈ K, dist p x + dist x z = dist p z} := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hF hμ
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace I (M i)
  let : ∀ i, T3Space (M i) := fun _ => inferInstance
  let : ∀ i, RiemannianBundle (fun x : M i => TangentSpace I x) :=
    fun i => ⟨(g i).toRiemannianMetric⟩
  let : ∀ i, IsContinuousRiemannianBundle E (fun x : M i => TangentSpace I x) :=
    fun i => ⟨⟨(g i).inner, (g i).contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : ∀ i, MetricSpace (M i) := fun i => HopfRinow.riemMetricSpace (I := I) (M := M i)
  have hed (i : ℕ) (x y : M i) : edist x y = riemannianEDistOf (g i) x y :=
    IsRiemannianManifold.out (I := I) x y
  have hd (i : ℕ) (x y : M i) : dist x y = (riemannianEDistOf (g i) x y).toReal := by
    rw [dist_edist, hed]
  let X : ℕ → Type _ := fun i => riemannianClosedBallOf (g i) (o i) R
  let ν := fun i =>
    (riemannianVolumeMeasure I (M i) (g i) (riemannianBallOf (g i) (o i) R) /
      riemannianVolumeMeasure I (M i) (g i) (riemannianBallOf (g i) (o i) 1)).toNNReal •
        (riemannianBallProbability (g i) (hg i) (o i) R hR).toFiniteMeasure
  have hdist (i : ℕ) (x y : X i) : |dist (F i x) (F i y) - dist x y| ≤ δ i := by
    change |dist (F i x) (F i y) - dist (x : M i) (y : M i)| ≤ δ i
    rw [hd]
    exact hdis i x y
  apply shadow_comparison_limit X ν F (fun i => (hF i).aemeasurable) hμ P δ hδ hdist
    K hp hU hUK a b _ _ ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have heδ : ∀ᶠ i in atTop, δ i < η / 2 := hδ.eventually (Iio_mem_nhds (by linarith))
  have hep : ∀ᶠ i in atTop, dist (F i (P i)) p < η / 2 :=
    (tendsto_iff_dist_tendsto_zero.mp hp).eventually (Iio_mem_nhds (by linarith))
  filter_upwards [heδ, hep, hRic] with i hiδ hip hiRic
  let oi : X i := ⟨o i, by
    change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
    rw [riemannianEDistOf_self]; exact bot_le⟩
  have hpo : dist (o i) (P i : M i) ≤ dist p O + η := by
    have h1 := (abs_le.mp (hdist i (P i) oi)).1
    have h2 := dist_triangle (F i (P i)) p O
    rw [show F i oi = O from hbase i] at h1
    change -(δ i) ≤ dist (F i (P i)) O - dist (P i : M i) (o i) at h1
    rw [dist_comm (o i)]
    linarith
  have hc0 : 0 ≤ c - η := ha.trans (hab.trans hbc)
  have hd0 : 0 ≤ d + η := by linarith
  have hloc : riemannianEDistOf (g i) (o i) (P i) + ENNReal.ofReal (d + η) <
      ENNReal.ofReal R := by
    rw [← hed, edist_dist, ← ENNReal.ofReal_add dist_nonneg hd0,
      ENNReal.ofReal_lt_ofReal_iff hR]
    linarith
  have hsource : ∀ z ∈ interior (F i ⁻¹' U),
      ENNReal.ofReal (c - η) < riemannianEDistOf (g i) (P i) z ∧
      riemannianEDistOf (g i) (P i) z ≤ ENNReal.ofReal (d + η) := by
    intro z hz
    have hzU : F i z ∈ U :=
      (interior_subset : interior (F i ⁻¹' U) ⊆ F i ⁻¹' U) hz
    have hzann := hUann _ hzU
    have h1 := abs_le.mp (hdist i (P i) z)
    have h2 := dist_triangle p (F i (P i)) (F i z)
    have h3 := dist_triangle (F i (P i)) p (F i z)
    rw [dist_comm p (F i (P i))] at h2
    rw [← hed, edist_dist]
    constructor
    · apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc0).mpr
      change c - η < dist (P i) z
      linarith
    · apply ENNReal.ofReal_le_ofReal
      change dist (P i) z ≤ d + η
      linarith
  have hh := unit_normalized_volume_open_set_le_radial_shadow (g i) (hg i) hn
    (o i) (P i) hq ha hab hbc (by linarith : c - η ≤ d + η)
    (by linarith : d + η < d + η + 1) hR hloc
    (ricciBoundedBelowOn_of_global hiRic) (interior (F i ⁻¹' U)) isOpen_interior hsource
  change (ν i : Measure (X i)) _ * _ ≤ _ * (ν i : Measure (X i)) _ at hh
  have hshadow : {x : X i | ENNReal.ofReal a < riemannianEDistOf (g i) (P i) x ∧
      riemannianEDistOf (g i) (P i) x ≤ ENNReal.ofReal b ∧
      ∃ z ∈ interior (F i ⁻¹' U), riemannianEDistOf (g i) (P i) x +
        riemannianEDistOf (g i) x z = riemannianEDistOf (g i) (P i) z} =
      {x : X i | a < dist (P i) x ∧ dist (P i) x ≤ b ∧
        ∃ z ∈ interior (F i ⁻¹' U), dist (P i) x + dist x z = dist (P i) z} := by
    ext x
    simp only [← hed, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha, ENNReal.ofReal_le_ofReal_iff (ha.trans hab),
      ENNReal.ofReal_eq_ofReal_iff (add_nonneg dist_nonneg dist_nonneg) dist_nonneg]
    rfl
  rw [hshadow] at hh
  exact hh
private theorem unit_normalized_measured_limit_open_set_le_closed_shadow
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    {q R a b c d : ℝ} (hq : 0 ≤ q) (hR : 0 < R) (ha : 0 ≤ a)
    (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d)
    (hRic : ∀ᶠ i in atTop, RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (F : ∀ i, riemannianClosedBallOf (g i) (o i) R → Y)
    (P : ∀ i, riemannianClosedBallOf (g i) (o i) R) (O p : Y)
    (hbase : ∀ i, F i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]; exact bot_le⟩ = O)
    (hp : Tendsto (fun i => F i (P i)) atTop (𝓝 p))
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hdis : ∀ i x y, |dist (F i x) (F i y) -
      (riemannianEDistOf (g i) (x : M i) (y : M i)).toReal| ≤ δ i)
    (hmargin : dist p O + d < R)
    (K : NonemptyCompacts Y) {U : Set Y} (hU : IsOpen U) (hUK : U ⊆ K)
    (hUann : ∀ z ∈ U, c < dist p z ∧ dist p z ≤ d)
    (μ : FiniteMeasure Y) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    let ν := fun i =>
      (riemannianVolumeMeasure I (M i) (g i) (riemannianBallOf (g i) (o i) R) /
        riemannianVolumeMeasure I (M i) (g i) (riemannianBallOf (g i) (o i) 1)).toNNReal •
          (riemannianBallProbability (g i) (hg i) (o i) R hR).toFiniteMeasure
    (∀ i, Measurable (F i)) →
    Tendsto (fun i => (ν i).map (F i)) atTop (𝓝 μ) →
    (μ : Measure Y) U *
      ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) b -
        hyperbolicRadialVolume q (Module.finrank ℝ E - 1) a) ≤
      ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) d -
        hyperbolicRadialVolume q (Module.finrank ℝ E - 1) c) *
        (μ : Measure Y) {x | a ≤ dist p x ∧ dist p x ≤ b ∧
          ∃ z ∈ K, dist p x + dist x z = dist p z} := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hF hμ
  let ε := fun k : ℕ => 1 / ((k : ℝ) + 1)
  have hεpos (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  let V := hyperbolicRadialVolume q (Module.finrank ℝ E - 1)
  have hVc (t : ℝ) : ContinuousAt V t :=
    ((hyperbolicSn_continuous q).pow (Module.finrank ℝ E - 1)).integral_hasStrictDerivAt
      0 t |>.hasDerivAt.continuousAt
  have hplus : Tendsto (fun k => d + ε k) atTop (𝓝 d) := by
    simpa only [add_zero] using tendsto_const_nhds.add hεlim
  have hminus : Tendsto (fun k => c - ε k) atTop (𝓝 c) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hεlim
  have hfac : Tendsto (fun k => ENNReal.ofReal (V (d + ε k) - V (c - ε k)))
      atTop (𝓝 (ENNReal.ofReal (V d - V c))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((hVc d).tendsto.comp hplus).sub ((hVc c).tendsto.comp hminus))
  apply ge_of_tendsto (ENNReal.Tendsto.mul_const hfac
    (Or.inr (measure_ne_top (μ : Measure Y) _)))
  have he₁ : ∀ᶠ k in atTop, ε k < c - b := hεlim.eventually (Iio_mem_nhds (by linarith))
  have he₂ : ∀ᶠ k in atTop, ε k < (R - (dist p O + d)) / 2 :=
    hεlim.eventually (Iio_mem_nhds (by linarith))
  filter_upwards [he₁, he₂] with k hk₁ hk₂
  exact buffered_directional_limit M g hg o hn hq hR ha hab (by linarith)
    hcd (hεpos k) hRic F P O p hbase hp δ hδ hdis (by linarith) K hU hUK hUann μ hF hμ

/-- The exact unit-normalized finite measured limit satisfies directional comparison
through its original maps and converging source centers, including touching annuli. -/
theorem unit_normalized_measured_limit_open_set_le_radial_shadow
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    {q R a b c d : ℝ} (hq : 0 ≤ q) (hR : 0 < R) (ha : 0 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hRic : ∀ᶠ i in atTop, RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (F : ∀ i, riemannianClosedBallOf (g i) (o i) R → Y)
    (P : ∀ i, riemannianClosedBallOf (g i) (o i) R) (O p : Y)
    (hbase : ∀ i, F i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]; exact bot_le⟩ = O)
    (hp : Tendsto (fun i => F i (P i)) atTop (𝓝 p))
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hdis : ∀ i x y, |dist (F i x) (F i y) -
      (riemannianEDistOf (g i) (x : M i) (y : M i)).toReal| ≤ δ i)
    (hmargin : dist p O + d < R)
    {U : Set Y} (hU : IsOpen U)
    (hUann : ∀ z ∈ U, c < dist p z ∧ dist p z ≤ d)
    (μ : FiniteMeasure Y) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    let ν := fun i =>
      (riemannianVolumeMeasure I (M i) (g i) (riemannianBallOf (g i) (o i) R) /
        riemannianVolumeMeasure I (M i) (g i) (riemannianBallOf (g i) (o i) 1)).toNNReal •
          (riemannianBallProbability (g i) (hg i) (o i) R hR).toFiniteMeasure
    (∀ i, Measurable (F i)) →
    Tendsto (fun i => (ν i).map (F i)) atTop (𝓝 μ) →
    (μ : Measure Y) U *
      ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) b -
        hyperbolicRadialVolume q (Module.finrank ℝ E - 1) a) ≤
      ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) d -
        hyperbolicRadialVolume q (Module.finrank ℝ E - 1) c) *
        (μ : Measure Y) {x | a < dist p x ∧ dist p x ≤ b ∧
          ∃ z ∈ U, dist p x + dist x z = dist p z} := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hF hμ
  by_cases habEq : a = b
  · subst b
    simp only [sub_self, ENNReal.ofReal_zero, mul_zero]
    exact bot_le
  have hablt : a < b := lt_of_le_of_ne hab habEq
  let ε := fun k : ℕ => 1 / ((k : ℝ) + 1)
  have hεpos (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  let V := hyperbolicRadialVolume q (Module.finrank ℝ E - 1)
  have hVc (t : ℝ) : ContinuousAt V t :=
    ((hyperbolicSn_continuous q).pow (Module.finrank ℝ E - 1)).integral_hasStrictDerivAt
      0 t |>.hasDerivAt.continuousAt
  have hminus : Tendsto (fun k => b - ε k) atTop (𝓝 b) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hεlim
  have hplus : Tendsto (fun k => a + ε k) atTop (𝓝 a) := by
    simpa only [add_zero] using tendsto_const_nhds.add hεlim
  have hfac : Tendsto (fun k => ENNReal.ofReal (V (b - ε k) - V (a + ε k)))
      atTop (𝓝 (ENNReal.ofReal (V b - V a))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((hVc b).tendsto.comp hminus).sub ((hVc a).tendsto.comp hplus))
  apply le_of_tendsto (ENNReal.Tendsto.const_mul hfac
    (Or.inr (measure_ne_top (μ : Measure Y) U)))
  have he : ∀ᶠ k in atTop, ε k < (b - a) / 2 :=
    hεlim.eventually (Iio_mem_nhds (by linarith))
  filter_upwards [he] with k hk
  have hbounded : Bornology.IsBounded U := isBounded_closedBall.subset (by
    intro z hz
    rw [mem_closedBall, dist_comm]
    exact (hUann z hz).2)
  have hcmp := open_shadow_comparison (μ : Measure Y) p hU hbounded (a + ε k) (b - ε k)
    (ENNReal.ofReal (V (b - ε k) - V (a + ε k))) (ENNReal.ofReal (V d - V c))
    (by
      intro W hW hWU K hWK
      exact unit_normalized_measured_limit_open_set_le_closed_shadow M g hg o hn hq hR
        (by linarith [hεpos k]) (by linarith) (by linarith [hεpos k]) hcd hRic
        F P O p hbase hp δ hδ hdis hmargin K hW hWK
        (fun z hz => hUann z (hWU hz)) μ hF hμ)
  refine hcmp.trans (mul_le_mul' le_rfl (measure_mono ?_))
  rintro x ⟨hx₁, hx₂, z, hz, heq⟩
  exact ⟨by linarith [hεpos k], by linarith [hεpos k], z, hz, heq⟩

/-- Original map density selects the comparison centers. The given global measure
retains directional comparison inside any fixed containing exhaustion ball. -/
theorem measured_riemannian_limit_open_set_le_radial_shadow
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    {q R a b c d : ℝ} (hq : 0 ≤ q) (hR : 0 < R) (ha : 0 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hRic : ∀ᶠ i in atTop, RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (F : ∀ i, riemannianClosedBallOf (g i) (o i) R → Y)
    (O p : Y)
    (hbase : ∀ i, F i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]; exact bot_le⟩ = O)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hdis : ∀ i x y, |dist (F i x) (F i y) -
      (riemannianEDistOf (g i) (x : M i) (y : M i)).toReal| ≤ δ i)
    (hdense : ∀ i z, z ∈ ball O R → ∃ x, dist (F i x) z ≤ δ i)
    (hmargin : dist p O + d < R)
    {U : Set Y} (hU : IsOpen U)
    (hUann : ∀ z ∈ U, c < dist p z ∧ dist p z ≤ d)
    (ν : Measure Y) (μ : FiniteMeasure Y)
    (hrestrict : (μ : Measure Y) = ν.restrict (ball O R)) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ i, Measurable (F i)) →
    Tendsto (fun i =>
      (riemannianVolumeMeasure I (M i) (g i) (riemannianBallOf (g i) (o i) R) /
        riemannianVolumeMeasure I (M i) (g i) (riemannianBallOf (g i) (o i) 1)).toNNReal •
          ((riemannianBallProbability (g i) (hg i) (o i) R hR).map (F i)).toFiniteMeasure)
      atTop (𝓝 μ) →
    ν U *
      ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) b -
        hyperbolicRadialVolume q (Module.finrank ℝ E - 1) a) ≤
      ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) d -
        hyperbolicRadialVolume q (Module.finrank ℝ E - 1) c) *
        ν {x | a < dist p x ∧ dist p x ≤ b ∧
          ∃ z ∈ U, dist p x + dist x z = dist p z} := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hF hμ
  have hd0 : 0 ≤ d := ((ha.trans hab).trans hbc).trans hcd
  have hpR : p ∈ ball O R := by
    rw [mem_ball]
    linarith
  choose P hP using fun i => hdense i p hpR
  have hPlim : Tendsto (fun i => F i (P i)) atTop (𝓝 p) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hP hδ)
  have hweak : Tendsto (fun i =>
      (((riemannianVolumeMeasure I (M i) (g i) (riemannianBallOf (g i) (o i) R) /
        riemannianVolumeMeasure I (M i) (g i) (riemannianBallOf (g i) (o i) 1)).toNNReal •
          (riemannianBallProbability (g i) (hg i) (o i) R hR).toFiniteMeasure).map (F i)))
      atTop (𝓝 μ) := by
    convert hμ using 1
    funext i
    rw [FiniteMeasure.map_smul _ (hF i).aemeasurable]
    congr 1
  have hh := unit_normalized_measured_limit_open_set_le_radial_shadow M g hg o hn hq hR
    ha hab hbc hcd hRic F P O p hbase hPlim δ hδ hdis hmargin hU hUann μ hF hweak
  have hloc {x : Y} (hx : dist p x ≤ d) : x ∈ ball O R := by
    rw [mem_ball]
    have htri := dist_triangle x p O
    rw [dist_comm x p] at htri
    linarith
  have hUloc : U ⊆ ball O R := fun x hx => hloc (hUann x hx).2
  have hSloc : {x | a < dist p x ∧ dist p x ≤ b ∧
      ∃ z ∈ U, dist p x + dist x z = dist p z} ⊆ ball O R :=
    fun _ hx => hloc (hx.2.1.trans (hbc.trans hcd))
  rw [hrestrict, Measure.restrict_apply' measurableSet_ball,
    Measure.restrict_apply' measurableSet_ball, inter_eq_left.mpr hUloc,
    inter_eq_left.mpr hSloc] at hh
  exact hh


/-- Every given normalized measured Riemannian exhaustion satisfies directional
comparison at every center and every ordered annulus, with its original measure. -/
theorem directional_comparison_of_normalized_riemannian_exhaustion
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    {q : ℝ} (hq : 0 ≤ q)
    (hRic : ∀ᶠ i in atTop, RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (R : ℕ → ℝ) (hR : ∀ m, 0 < R m) (hRtop : Tendsto R atTop atTop)
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (O : Y) (F : ∀ m i, riemannianClosedBallOf (g i) (o i) (R m) → Y)
    (hbase : ∀ m i, F m i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal (R m)
      rw [riemannianEDistOf_self]; exact bot_le⟩ = O)
    (δ : ℕ → ℕ → ℝ) (hδ : ∀ m, Tendsto (δ m) atTop (𝓝 0))
    (hdis : ∀ m i x y, |dist (F m i x) (F m i y) -
      (riemannianEDistOf (g i) (x : M i) (y : M i)).toReal| ≤ δ m i)
    (hdense : ∀ m i z, z ∈ ball O (R m) → ∃ x, dist (F m i x) z ≤ δ m i)
    (ν : Measure Y) (μ : ℕ → FiniteMeasure Y)
    (hrestrict : ∀ m, (μ m : Measure Y) = ν.restrict (ball O (R m))) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ m i, Measurable (F m i)) →
    (∀ m, Tendsto (fun i =>
      (riemannianVolumeMeasure I (M i) (g i) (riemannianBallOf (g i) (o i) (R m)) /
        riemannianVolumeMeasure I (M i) (g i) (riemannianBallOf (g i) (o i) 1)).toNNReal •
          ((riemannianBallProbability (g i) (hg i) (o i) (R m) (hR m)).map
            (F m i)).toFiniteMeasure) atTop (𝓝 (μ m))) →
    ∀ (p : Y) (a b c d : ℝ), 0 ≤ a → a ≤ b → b ≤ c → c ≤ d →
      ∀ U : Set Y, IsOpen U → (∀ z ∈ U, c < dist p z ∧ dist p z ≤ d) →
        ν U * ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) b -
          hyperbolicRadialVolume q (Module.finrank ℝ E - 1) a) ≤
        ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) d -
          hyperbolicRadialVolume q (Module.finrank ℝ E - 1) c) *
          ν {x | a < dist p x ∧ dist p x ≤ b ∧
            ∃ z ∈ U, dist p x + dist x z = dist p z} := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hF hμ p a b c d ha hab hbc hcd U hU hUann
  obtain ⟨m, hm⟩ := (hRtop.eventually (eventually_gt_atTop (dist p O + d))).exists
  exact measured_riemannian_limit_open_set_le_radial_shadow M g hg o hn hq (hR m)
    ha hab hbc hcd hRic (F m) O p (hbase m) (δ m) (hδ m) (hdis m) (hdense m)
    hm hU hUann ν (μ m) (hrestrict m) (hF m) (hμ m)

/-- Asymptotically nonnegative Ricci lower bounds give the Euclidean directional
comparison for the same given normalized exhaustion measure. -/
theorem euclidean_directional_comparison_of_normalized_riemannian_exhaustion
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ q : ℝ, 0 < q → ∀ᶠ i in atTop, RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (R : ℕ → ℝ) (hR : ∀ m, 0 < R m) (hRtop : Tendsto R atTop atTop)
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (O : Y) (F : ∀ m i, riemannianClosedBallOf (g i) (o i) (R m) → Y)
    (hbase : ∀ m i, F m i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal (R m)
      rw [riemannianEDistOf_self]; exact bot_le⟩ = O)
    (δ : ℕ → ℕ → ℝ) (hδ : ∀ m, Tendsto (δ m) atTop (𝓝 0))
    (hdis : ∀ m i x y, |dist (F m i x) (F m i y) -
      (riemannianEDistOf (g i) (x : M i) (y : M i)).toReal| ≤ δ m i)
    (hdense : ∀ m i z, z ∈ ball O (R m) → ∃ x, dist (F m i x) z ≤ δ m i)
    (ν : Measure Y) (μ : ℕ → FiniteMeasure Y)
    (hrestrict : ∀ m, (μ m : Measure Y) = ν.restrict (ball O (R m))) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ m i, Measurable (F m i)) →
    (∀ m, Tendsto (fun i =>
      (riemannianVolumeMeasure I (M i) (g i) (riemannianBallOf (g i) (o i) (R m)) /
        riemannianVolumeMeasure I (M i) (g i) (riemannianBallOf (g i) (o i) 1)).toNNReal •
          ((riemannianBallProbability (g i) (hg i) (o i) (R m) (hR m)).map
            (F m i)).toFiniteMeasure) atTop (𝓝 (μ m))) →
    ∀ (p : Y) (a b c d : ℝ), 0 ≤ a → a ≤ b → b ≤ c → c ≤ d →
      ∀ U : Set Y, IsOpen U → (∀ z ∈ U, c < dist p z ∧ dist p z ≤ d) →
        ν U * ENNReal.ofReal (b ^ Module.finrank ℝ E -
          a ^ Module.finrank ℝ E) ≤
        ENNReal.ofReal (d ^ Module.finrank ℝ E -
          c ^ Module.finrank ℝ E) *
          ν {x | a < dist p x ∧ dist p x ≤ b ∧
            ∃ z ∈ U, dist p x + dist x z = dist p z} := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hF hμ p a b c d ha hab hbc hcd U hU hUann
  obtain ⟨m, hm⟩ := (hRtop.eventually (eventually_gt_atTop (dist p O + d))).exists
  have hloc {x : Y} (hx : dist p x ≤ d) : x ∈ ball O (R m) := by
    rw [mem_ball]
    have htri := dist_triangle x p O
    rw [dist_comm x p] at htri
    linarith
  have hfinite {S : Set Y} (hS : S ⊆ ball O (R m)) : ν S ≠ ⊤ := by
    have heq : (μ m : Measure Y) S = ν S := by
      rw [hrestrict m, Measure.restrict_apply' measurableSet_ball, inter_eq_left.mpr hS]
    rw [← heq]
    exact measure_ne_top _ _
  apply euclidean_annulus_comparison (Module.finrank ℝ E)
    (lt_of_lt_of_le (by decide : 0 < 2) hn) ha hab hbc hcd (ν U) _
    (hfinite (fun x hx => hloc (hUann x hx).2))
    (hfinite (fun _ hx => hloc (hx.2.1.trans (hbc.trans hcd))))
  intro q hq
  exact measured_riemannian_limit_open_set_le_radial_shadow M g hg o hn hq.le (hR m)
    ha hab hbc hcd (hRic q hq) (F m) O p (hbase m) (δ m) (hδ m) (hdis m) (hdense m)
    hm hU hUann ν (μ m) (hrestrict m) (hF m) (hμ m)

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
