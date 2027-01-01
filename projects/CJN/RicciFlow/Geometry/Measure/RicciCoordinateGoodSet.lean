/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Measure.RicciTwoEndpointGoodSet
import RicciFlow.Geometry.Measure.RicciMetricGoodSet
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! One measurable set from coordinate, metric and two-time integral budgets. -/

noncomputable section

namespace RicciFlow.Geometry
open DifferentialGeometry Geometry.Riemannian Geometry.Riemannian.VolumeComparison
open Geometry.Riemannian.BonnetMyers Integral.Measure
open Bundle Manifold Set Filter _root_.MeasureTheory WithLp
open scoped Manifold ContDiff ENNReal Topology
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
/-- Actual coordinate, same-time metric and two-time Pythagorean integral
budgets select one measurable set for all parameters and all pairs.
The supplied family is unchanged throughout the three exceptional-set removals. -/
theorem exists_uniform_coordinate_cross_good_set_of_integrals
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) (o : M)
    {q r a η ε β ζ b : ℝ} (hq : 0 ≤ q) (hr : 0 < r) (hscale : q * r ≤ a)
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2) (hε : 0 < ε) (hβ : 0 < β) (hζ : 0 < ζ)
    (hb : 0 < b) (hbβ : b ≤ β)
    (hbpatch : b ≤ 1 / (4 * (Real.exp (2 * a * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) *
      (8 / η) ^ Module.finrank ℝ E)))
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * q ^ 2))
    {T : Type*} [TopologicalSpace T] [TopologicalSpace.SeparableSpace T]
    {F : T → M → M} (hF : ∀ t, Continuous (F t))
    (hFt : ∀ x, Continuous (fun t => F t x))
    {time : T → ℝ} (htime : Continuous time) (htimebound : ∀ t, |time t| ≤ r / 4)
    {k : ℕ} (u : M → EuclideanSpace ℝ (Fin k)) (j : Fin k)
    (hu : ContinuousOn (fun x => u x j) (riemannianBallOf g o r))
    (huLip : ∀ x ∈ riemannianBallOf g o (r / 2),
      ∀ y ∈ riemannianBallOf g o (r / 2), |u x j - u y j| ≤ 2 * dist x y)
    (himage : ∀ t, MapsTo (F t) (riemannianBallOf g o (r / 2))
      (riemannianBallOf g o (2 * r)))
    {J : M → ℝ≥0∞} (hJ : Measurable J)
    (hcoord : ∀ x ∈ riemannianBallOf g o r, ∀ t,
      ‖u (F t x) - u x - time t • PiLp.single 2 j 1‖ₑ ≤ J x)
    (hJavg : let μ := riemannianVolumeMeasure I M g
      (∫⁻ x in riemannianBallOf g o r, J x ∂μ) ≤
        ENNReal.ofReal (ζ * r) * (ENNReal.ofReal b * μ (riemannianBallOf g o r)))
    (hmetricavg : let μ := riemannianVolumeMeasure I M g
      let D := Real.exp (2 * a * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) *
        (4 / η) ^ Module.finrank ℝ E
      (∫⁻ xy in (riemannianBallOf g o r) ×ˢ (riemannianBallOf g o r), ⨆ t : T,
        ‖dist (F t xy.1) (F t xy.2) - dist xy.1 xy.2‖ₑ ∂μ.prod μ) <
        (ENNReal.ofReal (b * ε * r) / ENNReal.ofReal D ^ 2) *
          μ (riemannianBallOf g o r) ^ 2)
    (hcrossavg : let μ := riemannianVolumeMeasure I M g
      let D := Real.exp (2 * a * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) *
        (8 / η) ^ Module.finrank ℝ E
      (∫⁻ xy in (riemannianBallOf g o r) ×ˢ (riemannianBallOf g o r),
        ⨆ t : T, ⨆ s : T,
          ‖dist (F t xy.1) (F s xy.2) ^ 2 / 2 - dist xy.1 xy.2 ^ 2 / 2 -
            (time t - time s) * (u xy.1 j - u xy.2 j) - (time t - time s) ^ 2 / 2‖ₑ
              ∂μ.prod μ) <
        (ENNReal.ofReal (β * ε * r ^ 2) / (2 * ENNReal.ofReal D ^ 2)) *
          μ (riemannianBallOf g o r) ^ 2) :
    ∃ G ⊆ riemannianBallOf g o (r / 4), MeasurableSet G ∧
      riemannianVolumeMeasure I M g (riemannianBallOf g o (r / 4) \ G) ≤
        ENNReal.ofReal (3 * β) * riemannianVolumeMeasure I M g (riemannianBallOf g o r) ∧
      (∀ x ∈ G, ∀ t, ‖u (F t x) - u x - time t • PiLp.single 2 j 1‖ ≤ ζ * r) ∧
      (∀ x ∈ G, ∀ y ∈ G, ∀ t,
        |dist (F t x) (F t y) - dist x y| ≤ (3 * η + 2 * ε) * r) ∧
      ∀ x ∈ G, ∀ y ∈ G, ∀ t s,
        |dist (F t x) (F s y) ^ 2 / 2 - dist x y ^ 2 / 2 -
          (time t - time s) * (u x j - u y j) - (time t - time s) ^ 2 / 2| ≤
            (9 * ε + 19 * η) * r ^ 2 := by
  classical
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let μ := riemannianVolumeMeasure I M g
  let A := riemannianBallOf g o r
  let S := riemannianBallOf g o (r / 2)
  let Dp := Real.exp (2 * a * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) *
    (8 / η) ^ Module.finrank ℝ E
  have hDp : 0 < Dp := by positivity
  have hSA : S ⊆ A := riemannianBallOf_mono g o (by linarith)
  have hcostMeas := measurable_iSup_metric_distortion (F := F) hF
  obtain ⟨Gm, hGmS, hGm, hGmbad, hGmMetric⟩ :=
    exists_uniform_metric_good_set_of_ricci_family_integral g hEnorm o hq hr hscale
      hη hηhalf hε hb.le hRic (F := F) hcostMeas hmetricavg
  have hζr : 0 < ζ * r := mul_pos hζ hr
  let B := {x | ENNReal.ofReal (ζ * r) ≤ J x}
  have hB : MeasurableSet B := measurableSet_le measurable_const hJ
  have hbadJ : (μ.restrict A) B ≤ ENNReal.ofReal b * μ A := by
    apply (ENNReal.mul_le_mul_iff_right (ne_of_gt (ENNReal.ofReal_pos.mpr hζr))
      ENNReal.ofReal_ne_top).mp
    exact (mul_meas_ge_le_lintegral (μ := μ.restrict A) hJ (ENNReal.ofReal (ζ * r))).trans hJavg
  let K := Gm \ B
  have hKS : K ⊆ S := fun _ hx => hGmS hx.1
  have hK : MeasurableSet K := hGm.diff hB
  have hKbad : μ (S \ K) ≤ ENNReal.ofReal (2 * b) * μ A := by
    have hsub : S \ K ⊆ (S \ Gm) ∪ (B ∩ A) := by
      intro x hx
      by_cases hxGm : x ∈ Gm
      · exact Or.inr ⟨by by_contra hh; exact hx.2 ⟨hxGm, hh⟩, hSA hx.1⟩
      · exact Or.inl ⟨hx.1, hxGm⟩
    have hbadB : μ (B ∩ A) ≤ ENNReal.ofReal b * μ A := by
      rwa [← Measure.restrict_apply hB]
    calc
      _ ≤ μ ((S \ Gm) ∪ (B ∩ A)) := measure_mono hsub
      _ ≤ μ (S \ Gm) + μ (B ∩ A) := measure_union_le _ _
      _ ≤ ENNReal.ofReal b * μ A + ENNReal.ofReal b * μ A := add_le_add hGmbad hbadB
      _ = _ := by rw [← add_mul, ← ENNReal.ofReal_add hb.le hb.le]; congr 2; ring
  have hKpatch : μ (S \ K) ≤ μ A / (2 * ENNReal.ofReal Dp) := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 4 * Dp)).mp hbpatch
    have h2b : 2 * b ≤ 1 / (2 * Dp) :=
      (le_div_iff₀ (by positivity)).mpr (by nlinarith)
    apply hKbad.trans
    calc
      _ ≤ ENNReal.ofReal (1 / (2 * Dp)) * μ A :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal h2b) le_rfl
      _ = _ := by
        rw [ENNReal.ofReal_div_of_pos (by positivity : 0 < 2 * Dp),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_one,
          ENNReal.ofReal_ofNat]
        simp only [div_eq_mul_inv, one_mul, mul_comm]
  have hPmeas := measurable_indicator_iSup_two_endpoint_pythagorean_defect
    (A := A) (f := fun x => u x j) (F := fun t : T × T => F t.1)
    (F₂ := fun t : T × T => F t.2) (time := fun t : T × T => time t.1 - time t.2)
    (isOpen_lt (continuous_riemannianEDist g o) continuous_const).measurableSet hu
    (fun t => (hF t.1).measurable) (fun t => (hF t.2).measurable)
    (fun x => (hFt x).comp continuous_fst) (fun x => (hFt x).comp continuous_snd)
    ((htime.comp continuous_fst).sub (htime.comp continuous_snd))
  have hcrossavg' : (∫⁻ xy in A ×ˢ A, ⨆ t : T × T,
      ‖dist (F t.1 xy.1) (F t.2 xy.2) ^ 2 / 2 - dist xy.1 xy.2 ^ 2 / 2 -
        (time t.1 - time t.2) * (u xy.1 j - u xy.2 j) -
          (time t.1 - time t.2) ^ 2 / 2‖ₑ ∂μ.prod μ) <
      (ENNReal.ofReal (β * ε * r ^ 2) / (2 * ENNReal.ofReal Dp ^ 2)) * μ A ^ 2 := by
    simpa only [iSup_prod] using hcrossavg
  obtain ⟨G, hGK, hG, hGbad, hGcross⟩ :=
    exists_uniform_two_endpoint_pythagorean_good_set_of_ricci_family_integral
      g hEnorm o hq hr hscale hη hηhalf hε hβ.le (by positivity : 0 ≤ 3 * η + 2 * ε)
      hRic (F := fun t : T × T => F t.1) (F₂ := fun t : T × T => F t.2)
      (f := fun x => u x j) (time := fun t : T × T => time t.1 - time t.2) hK hKS hPmeas
      (fun t : T × T => (abs_sub _ _).trans (by linarith [htimebound t.1, htimebound t.2]))
      (fun t _ hx => himage t.1 (hKS hx)) (fun t _ hx => himage t.2 (hKS hx))
      (fun t x hx z hz => by
        have hh := (abs_le.mp (hGmMetric t.1 x hx.1 z hz.1)).2
        linarith)
      (fun _ hx _ hy => huLip _ (hKS hx) _ (hKS hy)) hKpatch hcrossavg'
  refine ⟨G, (fun _ hx => (hGK hx).2), hG, ?_, ?_, ?_, ?_⟩
  · apply hGbad.trans
    calc
      _ ≤ ENNReal.ofReal (2 * b) * μ A + ENNReal.ofReal β * μ A := add_le_add hKbad le_rfl
      _ ≤ ENNReal.ofReal (2 * β) * μ A + ENNReal.ofReal β * μ A :=
        add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl) le_rfl
      _ = _ := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) hβ.le]
        congr 2
        ring
  · intro x hx t
    have hh := (hcoord x (hSA (hKS (hGK hx).1)) t).trans_lt (lt_of_not_ge (hGK hx).1.2)
    rw [← ofReal_norm] at hh
    exact ((ENNReal.ofReal_lt_ofReal_iff hζr).mp hh).le
  · intro x hx y hy t
    exact hGmMetric t x (hGK hx).1.1 y (hGK hy).1.1
  · intro x hx y hy t s
    have hh := hGcross (t, s) x hx y hy
    convert hh using 1
    ring
end RicciFlow.Geometry
