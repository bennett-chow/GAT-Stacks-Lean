/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Measure.TwoEndpointPythagoreanGoodSet
import RicciFlow.Geometry.Measure.RicciLargeSetPatches

/-! Ricci-controlled patches for an actual two-endpoint family. -/

noncomputable section
open Bundle Manifold Set Filter _root_.MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.Geometry
open DifferentialGeometry Geometry.Riemannian Geometry.Riemannian.VolumeComparison
open Geometry.Riemannian.BonnetMyers Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Ricci-controlled patches inside an existing large flow good set upgrade
an averaged Pythagorean comparison to one uniform comparison set. -/
theorem exists_uniform_two_endpoint_pythagorean_good_set_of_ricci_family_integral
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) (o : M)
    {q r a η ε β σ : ℝ} (hq : 0 ≤ q) (hr : 0 < r) (hscale : q * r ≤ a)
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2) (hε : 0 < ε) (hβ : 0 ≤ β) (hσ : 0 ≤ σ)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * q ^ 2))
    {T : Type*} {F F₂ : T → M → M} {f : M → ℝ} {time : T → ℝ}
    {K : Set M} (hK : MeasurableSet K) (hKS : K ⊆ riemannianBallOf g o (r / 2))
    (hDmeas : Measurable (((riemannianBallOf g o r) ×ˢ (riemannianBallOf g o r)).indicator
      (fun xy : M × M => ⨆ t : T,
        ‖dist (F t xy.1) (F₂ t xy.2) ^ 2 / 2 - dist xy.1 xy.2 ^ 2 / 2 -
          time t * (f xy.1 - f xy.2) - time t ^ 2 / 2‖ₑ)))
    (htime : ∀ t, |time t| ≤ r / 2)
    (hF : ∀ t, MapsTo (F t) K (riemannianBallOf g o (2 * r)))
    (hF₂ : ∀ t, MapsTo (F₂ t) K (riemannianBallOf g o (2 * r)))
    (hmetric : ∀ t, ∀ x ∈ K, ∀ z ∈ K, dist (F t x) (F t z) ≤ dist x z + σ * r)
    (hf : ∀ x ∈ K, ∀ z ∈ K, |f x - f z| ≤ 2 * dist x z)
    (hbad :
      let μ := riemannianVolumeMeasure I M g
      let D := Real.exp (2 * a * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) *
        (8 / η) ^ Module.finrank ℝ E
      μ (riemannianBallOf g o (r / 2) \ K) ≤ μ (riemannianBallOf g o r) /
        (2 * ENNReal.ofReal D))
    (hsmall :
      let μ := riemannianVolumeMeasure I M g
      let D := Real.exp (2 * a * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) *
        (8 / η) ^ Module.finrank ℝ E
      (∫⁻ xy in (riemannianBallOf g o r) ×ˢ (riemannianBallOf g o r), ⨆ t : T,
        ‖dist (F t xy.1) (F₂ t xy.2) ^ 2 / 2 - dist xy.1 xy.2 ^ 2 / 2 -
          time t * (f xy.1 - f xy.2) - time t ^ 2 / 2‖ₑ ∂μ.prod μ) <
        (ENNReal.ofReal (β * ε * r ^ 2) / (2 * (ENNReal.ofReal D) ^ 2)) *
          μ (riemannianBallOf g o r) ^ 2) :
    ∃ G ⊆ K ∩ riemannianBallOf g o (r / 4), MeasurableSet G ∧
      riemannianVolumeMeasure I M g (riemannianBallOf g o (r / 4) \ G) ≤
        riemannianVolumeMeasure I M g (riemannianBallOf g o (r / 2) \ K) +
          ENNReal.ofReal β * riemannianVolumeMeasure I M g (riemannianBallOf g o r) ∧
      ∀ t : T, ∀ x ∈ G, ∀ y ∈ G,
        |dist (F t x) (F₂ t y) ^ 2 / 2 - dist x y ^ 2 / 2 -
          time t * (f x - f y) - time t ^ 2 / 2| ≤ (ε + 7 * η + 4 * σ) * r ^ 2 := by
  classical
  let μ := riemannianVolumeMeasure I M g
  let : SigmaFinite μ := riemannianVolumeMeasure_sigmaFinite g
  let A := riemannianBallOf g o r
  let S := K ∩ riemannianBallOf g o (r / 4)
  let D := Real.exp (2 * a * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) *
    (8 / η) ^ Module.finrank ℝ E
  let m := μ A / (2 * ENNReal.ofReal D)
  let τ := ENNReal.ofReal β * ENNReal.ofReal (ε * r ^ 2) * μ A / ENNReal.ofReal D
  have hD : 0 < D := by positivity
  have hεr : 0 < ε * r ^ 2 := by positivity
  have hA : MeasurableSet A :=
    (isOpen_lt (continuous_riemannianEDist g o) continuous_const).measurableSet
  have hS : MeasurableSet S := hK.inter
    (isOpen_lt (continuous_riemannianEDist g o) continuous_const).measurableSet
  have hKA : K ⊆ A := hKS.trans (riemannianBallOf_mono g o (by linarith))
  obtain ⟨s, _hsK, hcard, hcover, hpatch⟩ :=
    exists_inner_patches_in_large_set g hEnorm o hq hr hscale hη hηhalf hRic hbad
  let P := fun z : {z // z ∈ s} => riemannianBallOf g z.val (η * r / 4) ∩ K
  have hP : ∀ z, MeasurableSet (P z) := fun z =>
    (isOpen_lt (continuous_riemannianEDist g z.val) continuous_const).measurableSet.inter hK
  have hPK : ∀ z, P z ⊆ K := fun _ => inter_subset_right
  have hm : ∀ z, m ≤ μ (P z) := fun z => (hpatch z.val z.property).2
  have hcover' : ∀ x ∈ S, ∃ z : {z // z ∈ s}, ∀ y ∈ P z,
      dist x y ≤ 3 * η * r / 4 := by
    intro x hx
    obtain ⟨z, hz, hd⟩ := hcover x hx.2
    exact ⟨⟨z, hz⟩, hd⟩
  have hdist (x : M) {R : ℝ} (hx : x ∈ riemannianBallOf g o R) : dist x o < R := by
    change riemannianEDistOf g o x < ENNReal.ofReal R at hx
    rw [riemannianEDistOf_eq_riemannianEDist g hEnorm,
      ← IsRiemannianManifold.out (I := I), edist_lt_ofReal, dist_comm] at hx
    exact hx
  have hdiam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 4 * r := by
    intro x hx y hy
    have hx' := hdist x (hKS hx)
    have hy' := hdist y (hKS hy)
    have hh := dist_triangle x o y
    rw [dist_comm o y] at hh
    linarith
  have hFdiam : ∀ t, ∀ x ∈ K, ∀ y ∈ K, dist (F t x) (F₂ t y) ≤ 4 * r := by
    intro t x hx y hy
    have hx' := hdist (F t x) (hF t hx)
    have hy' := hdist (F₂ t y) (hF₂ t hy)
    have hh := dist_triangle (F t x) o (F₂ t y)
    rw [dist_comm o (F₂ t y)] at hh
    linarith
  have hbudget : (ENNReal.ofReal (β * ε * r ^ 2) /
      (2 * (ENNReal.ofReal D) ^ 2)) * μ A ^ 2 = τ * m := by
    rw [show β * ε * r ^ 2 = β * (ε * r ^ 2) by ring, ENNReal.ofReal_mul hβ]
    simp only [τ, m, div_eq_mul_inv, ENNReal.mul_inv (a := 2)
      (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ 0))
      (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞))), ENNReal.inv_pow]
    ring
  have hsmall' : (∫⁻ xy in A ×ˢ A, ⨆ t : T,
      ‖dist (F t xy.1) (F₂ t xy.2) ^ 2 / 2 - dist xy.1 xy.2 ^ 2 / 2 -
        time t * (f xy.1 - f xy.2) - time t ^ 2 / 2‖ₑ ∂μ.prod μ) < τ * m :=
    hsmall.trans_eq hbudget
  obtain ⟨G, hGS, hG, hbadG, hgood⟩ :=
    exists_uniform_two_endpoint_pythagorean_good_set_of_pair_integral F F₂ f time hA hS
      inter_subset_left hKA hDmeas P hP hPK hm (by positivity : 0 ≤ 4 * r)
      (by positivity : 0 ≤ r / 2) (by norm_num : (0 : ℝ) ≤ 2)
      (by positivity : 0 ≤ 3 * η * r / 4) (mul_nonneg hσ hr.le) hεr
      htime hdiam hFdiam hmetric hf hcover' hsmall'
  have hbadG' : μ (S \ G) ≤ ENNReal.ofReal β * μ A := by
    apply hbadG.trans
    have hcard' : (Fintype.card {z // z ∈ s} : ℝ≥0∞) ≤ ENNReal.ofReal D := by
      simpa only [Fintype.card_coe] using hcard
    apply (mul_le_mul' hcard' le_rfl).trans_eq
    simp only [τ, div_eq_mul_inv]
    calc
      _ = (ENNReal.ofReal D * (ENNReal.ofReal D)⁻¹) *
          (ENNReal.ofReal (ε * r ^ 2) * (ENNReal.ofReal (ε * r ^ 2))⁻¹) *
          (ENNReal.ofReal β * μ A) := by ring
      _ = _ := by
        rw [ENNReal.mul_inv_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hD)) ENNReal.ofReal_ne_top,
          ENNReal.mul_inv_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hεr)) ENNReal.ofReal_ne_top,
          one_mul, one_mul]
  refine ⟨G, hGS, hG, ?_, ?_⟩
  · have hsub : riemannianBallOf g o (r / 4) \ G ⊆
        (riemannianBallOf g o (r / 2) \ K) ∪ (S \ G) := by
      intro x hx
      by_cases hxK : x ∈ K
      · exact Or.inr ⟨⟨hxK, hx.1⟩, hx.2⟩
      · exact Or.inl ⟨riemannianBallOf_mono g o (by linarith) hx.1, hxK⟩
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl hbadG'))
  · intro t x hx y hy
    apply (hgood t x hx y hy).trans
    nlinarith [mul_nonneg hη.le (sq_nonneg r)]
end RicciFlow.Geometry
