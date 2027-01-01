/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Splitting.CoordinateFlowPythagorean
import RicciFlow.CheegerJiangNaber.Splitting.CompatibleDistanceUpper
import RicciFlow.Geometry.Measure.PythagoreanGoodSet
import RicciFlow.Geometry.Measure.CrossTimePythagorean

/-!
# Independent endpoint times for the actual original coordinate flow.
-/

noncomputable section
namespace CheegerJiangNaber
open DifferentialGeometry DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open Geometry.Riemannian Geometry.Operator Geometry.Connection Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open Bundle Manifold Set Filter _root_.MeasureTheory WithLp
open scoped Manifold ContDiff ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- One actual flow of the original B16r coordinate controls the averaged
Pythagorean error at two independently chosen times. A normalized finite
time net is chosen after the flow, and its cardinal loss is explicit. -/
theorem IsHarmonicSplittingOnBall.exists_cross_time_coordinateFlow_control
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm g)
    (hn : 2 ≤ Module.finrank ℝ E) {q : ℝ} (hq : 0 ≤ q)
    {k : ℕ} {u : Fin k → M → ℝ} {o : M} {r δ : ℝ}
    (h : IsHarmonicSplittingOnBall g u o (16 * r) δ) (hδ : δ ≤ 1)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (12 * r))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) (j : Fin k) :
    ∃ X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯, ∃ hX : HasCompactSupport X,
      tsupport (fun x => X x) ⊆ riemannianBallOf g o (16 * r) ∧
      ((fun x => X x) =ᶠ[𝓝ˢ (riemannianClosedBallOf g o (12 * r))]
        (fun x => gradFun g (u j) x)) ∧
      (∀ x, Real.sqrt (g.inner x (X x) (X x)) ≤ 1 + δ) ∧
      let hc := exists_globalIntegralCurve_of_compactSupport (fun y => X y) X.contMDiff hX
      let Φ := fun t z => curveAt (fun y => X y) hc z t
      let μ := riemannianVolumeMeasure I M g
      (∀ t, |t| ≤ r / 4 → MapsTo (Φ t) (riemannianBallOf g o r)
          (riemannianBallOf g o (2 * r)) ∧
        (Measure.map (Φ t) μ).restrict (riemannianBallOf g o (2 * r)) =
          μ.restrict (riemannianBallOf g o (2 * r))) ∧
      ∃ J : M → ℝ≥0∞, Measurable J ∧
        (∀ x ∈ riemannianBallOf g o (2 * r), ∀ t, |t| ≤ r / 2 →
          ‖coordinateValue u (Φ t x) - coordinateValue u x - t • PiLp.single 2 j 1‖ₑ ≤ J x) ∧
        (∫⁻ x in riemannianBallOf g o (2 * r), J x ∂μ) ≤
          ENNReal.ofReal ((k : ℝ) * δ * r) * μ (riemannianBallOf g o (16 * r)) ∧
        ((∫⁻ xy in (riemannianBallOf g o (2 * r)) ×ˢ (riemannianBallOf g o (2 * r)),
          ⨆ t : Icc (-(r / 2)) (r / 2),
            ‖dist (Φ t.val xy.1) (Φ t.val xy.2) - dist xy.1 xy.2‖ₑ ∂μ.prod μ) ≤
          ENNReal.ofReal (((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
            Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (8 * r))) * δ * r) *
              μ (riemannianBallOf g o (16 * r)) ^ 2) ∧
        ∀ (N : ℕ) (θ : ℝ), 0 ≤ θ → ∀ grid : Fin N → ℝ,
          (∀ i, |grid i| ≤ 1 / 4) →
          (∀ s : ℝ, |s| ≤ 1 / 4 → ∃ i, |s - grid i| ≤ θ) →
          (∫⁻ xy in (riemannianBallOf g o r) ×ˢ (riemannianBallOf g o r),
            ⨆ t : Icc (-(r / 4)) (r / 4), ⨆ s : Icc (-(r / 4)) (r / 4),
              ‖dist (Φ t.val xy.1) (Φ s.val xy.2) ^ 2 / 2 - dist xy.1 xy.2 ^ 2 / 2 -
                (t.val - s.val) * (u j xy.1 - u j xy.2) -
                  (t.val - s.val) ^ 2 / 2‖ₑ ∂μ.prod μ) ≤
            ENNReal.ofReal (((((N : ℝ) + 1) * (8 * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
              Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (8 * r))) + (k : ℝ)) +
                (k : ℝ) / 4) * δ + 17 * θ) * r ^ 2) *
                  μ (riemannianBallOf g o (16 * r)) ^ 2 := by
  classical
  have hr : 0 < r := by linarith [h.radius_pos]
  have hδ0 : 0 ≤ δ := h.tolerance_pos.le
  have h16 : 8 * (2 * r) = 16 * r := by ring
  have h12 : 6 * (2 * r) = 12 * r := by ring
  have h' : IsHarmonicSplittingOnBall g u o (8 * (2 * r)) δ := by rwa [h16]
  obtain ⟨X, hX, hsupp, hXe, hspeed, hflow, ⟨J, hJ, hJpoint, hJavg⟩, hpair, hpyth⟩ :=
    h'.exists_coordinateFlow_pythagorean_control hEnorm hn hq hδ (by rwa [h12]) j
  rw [h16] at hsupp hJavg hpyth
  rw [h12] at hXe
  let hc := exists_globalIntegralCurve_of_compactSupport (fun y => X y) X.contMDiff hX
  let Φ := fun t z => curveAt (fun y => X y) hc z t
  let μ := riemannianVolumeMeasure I M g
  let A := riemannianBallOf g o r
  let B := riemannianBallOf g o (2 * r)
  let S := Icc (-(r / 4)) (r / 4)
  let C := (2 : ℝ) ^ (Module.finrank ℝ E - 1) *
    Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (8 * r))
  have hC : 0 ≤ C := by positivity
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let : SigmaFinite μ := riemannianVolumeMeasure_sigmaFinite g
  have hA : MeasurableSet A :=
    (isOpen_lt (continuous_riemannianEDist g o) continuous_const).measurableSet
  have hB : MeasurableSet B :=
    (isOpen_lt (continuous_riemannianEDist g o) continuous_const).measurableSet
  have hAB : A ⊆ B := riemannianBallOf_mono g o (by linarith)
  have hspeed2 (x : M) : Real.sqrt (g.inner x (X x) (X x)) ≤ 2 :=
    (hspeed x).trans (by linarith)
  have hbuffer (t : ℝ) (ht : |t| ≤ r / 4) : MapsTo (Φ t) A B ∧
      (Measure.map (Φ t) μ).restrict B = μ.restrict B := by
    refine ⟨?_, ?_⟩
    · intro x hx
      exact curveAt_mem_riemannianBallOf g X hc (by norm_num : (0 : ℝ) ≤ 2) hspeed2 hx
        (by nlinarith : 2 * |t| ≤ 2 * r - r)
    · have hm := (hflow t (by linarith : |t| ≤ (2 * r) / 4)).2
      have he := congrArg (fun ν : Measure M => ν.restrict B) hm
      have hsub : B ⊆ riemannianBallOf g o (2 * (2 * r)) :=
        riemannianBallOf_mono g o (by linarith)
      simpa only [Measure.restrict_restrict_of_subset hsub] using he
  have hJpoint' : ∀ x ∈ B, ∀ t, |t| ≤ r / 2 →
      ‖coordinateValue u (Φ t x) - coordinateValue u x - t • PiLp.single 2 j 1‖ₑ ≤ J x := by
    intro x hx t ht
    exact hJpoint x hx t (by linarith)
  have hJavg' : (∫⁻ x in B, J x ∂μ) ≤
      ENNReal.ofReal ((k : ℝ) * δ * r) * μ (riemannianBallOf g o (16 * r)) := by
    convert hJavg using 1
    congr 2
    ring
  have hpair' : (∫⁻ xy in B ×ˢ B, ⨆ t : Icc (-(r / 2)) (r / 2),
      ‖dist (Φ t.val xy.1) (Φ t.val xy.2) - dist xy.1 xy.2‖ₑ ∂μ.prod μ) ≤
      ENNReal.ofReal (C * δ * r) * μ (riemannianBallOf g o (16 * r)) ^ 2 := by
    rw [h16, show (2 * r) / 4 = r / 2 by ring, show 4 * (2 * r) = 8 * r by ring] at hpair
    apply hpair.trans_eq
    congr 2
    ring
  refine ⟨X, hX, hsupp, hXe, hspeed, hbuffer, J, hJ, hJpoint', hJavg', hpair', ?_⟩
  intro N θ hθ grid hgrid hcover
  have htime (t : ℝ) (ht : t ∈ S) : |t| ≤ r / 4 := abs_le.mpr ht
  have hdiam : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ 4 * r := by
    intro x hx y hy
    have hd (z : M) (hz : z ∈ B) : dist o z < 2 * r := by
      change riemannianEDistOf g o z < ENNReal.ofReal (2 * r) at hz
      rwa [riemannianEDistOf_eq_riemannianEDist g hEnorm,
        ← IsRiemannianManifold.out (I := I), edist_lt_ofReal] at hz
    have hh := dist_triangle x o y
    rw [dist_comm x o] at hh
    linarith [hd x hx, hd y hy]
  have hpotential : ∀ x ∈ B, ∀ y ∈ B, |u j x - u j y| ≤ 2 * dist x y := by
    intro x hx y hy
    have hx8 : x ∈ riemannianBallOf g o ((16 * r) / 2) :=
      riemannianBallOf_mono g o (by linarith) hx
    have hy8 : y ∈ riemannianBallOf g o ((16 * r) / 2) :=
      riemannianBallOf_mono g o (by linarith) hy
    have hh := h.dist_coordinateValue_le_compatible hEnorm hδ hx8 hy8
    have hp := PiLp.dist_apply_le (coordinateValue u x) (coordinateValue u y) j
    change dist (u j x) (u j y) ≤ dist (coordinateValue u x) (coordinateValue u y) at hp
    rw [Real.dist_eq] at hp
    exact hp.trans (by simpa only [one_add_one_eq_two] using hh)
  have htimeLip : ∀ x ∈ A, ∀ s ∈ S, ∀ t ∈ S, dist (Φ s x) (Φ t x) ≤ 2 * |s - t| := by
    intro x _ s _ t _
    have hh := (lipschitzWith_curveAt g hEnorm X hc (by norm_num) hspeed2 x).dist_le_mul s t
    simpa only [Real.coe_toNNReal _ (by norm_num : (0 : ℝ) ≤ 2), Real.dist_eq] using hh
  have hDmeas : Measurable ((B ×ˢ B).indicator (fun xy : M × M =>
      ⨆ t : S, ‖dist (Φ t.val xy.1) xy.2 ^ 2 / 2 - dist xy.1 xy.2 ^ 2 / 2 -
        t.val * (u j xy.1 - u j xy.2) - t.val ^ 2 / 2‖ₑ)) :=
    RicciFlow.Geometry.measurable_indicator_iSup_pythagorean_defect (A := B) (f := u j)
      (F := fun t : S => Φ t.val) (time := fun t : S => t.val) hB
      ((h.smooth j).continuousOn.mono (riemannianBallOf_mono g o (by linarith)))
      (fun t => (curveAtDiffeomorph (fun y => X y) X.contMDiff hc t.val).toHomeomorph.measurable)
      (fun x => (contMDiff_curveAt (fun y => X y) X.contMDiff hc).continuous.comp
        (continuous_subtype_val.prodMk continuous_const)) continuous_subtype_val
  have hscalar : ∀ y ∈ A, ∀ s ∈ S, ‖u j (Φ s y) - u j y - s‖ₑ ≤ J y := by
    intro y hy s hs
    have hp := PiLp.enorm_apply_le
      (coordinateValue u (Φ s y) - coordinateValue u y - s • PiLp.single 2 j 1) j
    have hp' : ‖u j (Φ s y) - u j y - s‖ₑ ≤
        ‖coordinateValue u (Φ s y) - coordinateValue u y - s • PiLp.single 2 j 1‖ₑ := by
      simpa [coordinateValue, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply] using hp
    exact hp'.trans (hJpoint' y (hAB hy) s (by linarith [htime s hs]))
  let timeGrid := fun i => r * grid i
  have htgrid (i : Fin N) : timeGrid i ∈ S := by
    have hh := abs_le.mp (hgrid i)
    change -(r / 4) ≤ r * grid i ∧ r * grid i ≤ r / 4
    constructor <;> nlinarith
  have htcover : ∀ t ∈ S, ∃ i, |t - timeGrid i| ≤ θ * r := by
    intro t ht
    have htr : |t / r| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos hr]
      exact (div_le_iff₀ hr).mpr (by linarith [htime t ht])
    obtain ⟨i, hi⟩ := hcover (t / r) htr
    refine ⟨i, ?_⟩
    have heq : t - r * grid i = r * (t / r - grid i) := by field_simp
    dsimp only [timeGrid]
    rw [heq, abs_mul, abs_of_pos hr]
    nlinarith
  have hcross := RicciFlow.Geometry.lintegral_iSup_cross_time_pythagorean_le_finite_net
    (μ := μ) (A := A) (B := B) (F := Φ) (f := u j)
    (T := r / 4) (R := 4 * r) (L := 2) (Lf := 2) hA hB hAB
    (by positivity) (by positivity) (by norm_num) (by norm_num)
    (fun t _ =>
      (curveAtDiffeomorph (fun y => X y) X.contMDiff hc t).toHomeomorph.measurableEmbedding)
    (fun t ht => (hbuffer t (htime t ht)).2) (fun t ht => (hbuffer t (htime t ht)).1)
    hdiam hpotential htimeLip hDmeas hJ hscalar timeGrid htgrid htcover
  have hcore : (∫⁻ xy in B ×ˢ B, ⨆ t : S,
      ‖dist (Φ t.val xy.1) xy.2 ^ 2 / 2 - dist xy.1 xy.2 ^ 2 / 2 -
        t.val * (u j xy.1 - u j xy.2) - t.val ^ 2 / 2‖ₑ ∂μ.prod μ) ≤
      ENNReal.ofReal ((8 * C + (k : ℝ)) * δ * r ^ 2) *
        μ (riemannianBallOf g o (16 * r)) ^ 2 := by
    apply (le_trans ?_ hpyth).trans_eq ?_
    · apply lintegral_mono
      intro xy
      apply iSup_le
      intro t
      exact le_iSup_of_le ⟨t.val, by
        have hh := htime t.val t.property
        exact abs_le.mp (by linarith : |t.val| ≤ (2 * r) / 4)⟩ le_rfl
    · congr 2
      dsimp only [C]
      rw [show 4 * (2 * r) = 8 * r by ring]
      ring
  have hmass : μ A ≤ μ (riemannianBallOf g o (16 * r)) :=
    measure_mono (riemannianBallOf_mono g o (by linarith))
  have hJsmall : (∫⁻ y in A, J y ∂μ) ≤ ENNReal.ofReal ((k : ℝ) * δ * r) *
      μ (riemannianBallOf g o (16 * r)) :=
    (lintegral_mono_set hAB).trans hJavg'
  have hNcast : (Fintype.card (Fin N) : ℝ≥0∞) + 1 = ENNReal.ofReal ((N : ℝ) + 1) := by
    rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one]
    simp
  rw [hNcast, show (2 * (4 * r) + (r / 4) * 2) * 2 * (θ * r) = 17 * θ * r ^ 2 by ring] at hcross
  apply hcross.trans
  apply (add_le_add (add_le_add (mul_le_mul' le_rfl hcore)
    (mul_le_mul' le_rfl (mul_le_mul' hmass hJsmall)))
      (mul_le_mul' le_rfl (pow_le_pow_left' hmass 2))).trans_eq
  calc
    _ = (ENNReal.ofReal ((N : ℝ) + 1) * ENNReal.ofReal ((8 * C + (k : ℝ)) * δ * r ^ 2) +
        ENNReal.ofReal (r / 4) * ENNReal.ofReal ((k : ℝ) * δ * r) +
        ENNReal.ofReal (17 * θ * r ^ 2)) * μ (riemannianBallOf g o (16 * r)) ^ 2 := by ring
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (N : ℝ) + 1),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ r / 4),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 2
      dsimp only [C]
      ring
end CheegerJiangNaber
