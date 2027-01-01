/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.OriginalHarmonicDistanceCoordinates
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.RiemannianProductGH
import Mathlib.Tactic
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientBounds

/-! Finite-scale budgets retaining an original harmonic coordinate. -/
noncomputable section
open Filter
open scoped Topology
namespace DifferentialGeometry
open Geometry.Riemannian.VolumeComparison

private def originalProductQ (R s : ℝ) : ℝ :=
  let r := 4 * (3 * R)
  let D := 6 * s + 4 * s
  2 * (Real.sqrt (1 + s) * max 1 (2 * r) * s +
    4 * r * Real.sqrt (4 * r * D + 4 * r ^ 2 * s * (1 + s))) + 16 * r * (2 + s) * s

private def originalProductE (R s : ℝ) : ℝ := Real.sqrt (2 * originalProductQ R s)

private def originalProductError (R s : ℝ) : ℝ :=
  2 * Real.sqrt ((2 * s + originalProductE R s) * (2 * R + 2 * s + originalProductE R s)) +
    3 * originalProductE R s

private theorem exists_original_product_error_budget {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ s > 0, s ≤ R / 4 ∧ s ≤ 1 ∧ originalProductE R s ≤ R ∧
      originalProductError R s ≤ ε := by
  have he : Continuous (originalProductE R) := by
    unfold originalProductE originalProductQ
    fun_prop
  have herr : Continuous (originalProductError R) := by
    unfold originalProductError
    fun_prop
  have he0 : originalProductE R 0 = 0 := by norm_num [originalProductE, originalProductQ]
  have herr0 : originalProductError R 0 = 0 := by norm_num [originalProductError, he0]
  have hevent : ∀ᶠ s in 𝓝 (0 : ℝ), originalProductE R s < R :=
    he.continuousAt.tendsto.eventually (gt_mem_nhds (by rwa [he0]))
  have hrevent : ∀ᶠ s in 𝓝 (0 : ℝ), originalProductError R s < ε :=
    herr.continuousAt.tendsto.eventually (gt_mem_nhds (by rwa [herr0]))
  obtain ⟨b, hb, hgood⟩ := Metric.eventually_nhds_iff.mp (hevent.and hrevent)
  let s := min (b / 2) (min (R / 4) 1)
  have hs : 0 < s := by dsimp [s]; positivity
  have hsb : s < b := (min_le_left _ _).trans_lt (by linarith)
  have hh := hgood (show dist s 0 < b by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs]; exact hsb)
  exact ⟨s, hs, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _), hh.1.le, hh.2.le⟩

private theorem exists_original_product_hessian_budget (n : ℕ) {R s : ℝ} (hs : 0 < s) :
    ∃ ζ > 0,
      let r := 4 * (3 * R)
      let V := hyperbolicRadialVolume 1 (n - 1)
      let J := (V (9 * r) / V r) * (V (2 * r) / V s)
      let K := fun t : ℝ => (2 : ℝ) ^ (n - 1) *
        Real.exp (1 * ((n - 1 : ℕ) : ℝ) * (2 * t)) * (2 * t)
      2 * K r * (2 * r + 12 * r * K (3 * r)) * ζ * J ^ 3 < s := by
  let r := 4 * (3 * R)
  let V := hyperbolicRadialVolume 1 (n - 1)
  let J := (V (9 * r) / V r) * (V (2 * r) / V s)
  let K := fun t : ℝ => (2 : ℝ) ^ (n - 1) *
    Real.exp (1 * ((n - 1 : ℕ) : ℝ) * (2 * t)) * (2 * t)
  let C := 2 * K r * (2 * r + 12 * r * K (3 * r)) * J ^ 3
  let ζ := s / (|C| + 1)
  have hden : 0 < |C| + 1 := by positivity
  have hζ : 0 < ζ := div_pos hs hden
  have heq : ζ * (|C| + 1) = s := div_mul_cancel₀ s hden.ne'
  refine ⟨ζ, hζ, ?_⟩
  change 2 * K r * (2 * r + 12 * r * K (3 * r)) * ζ * J ^ 3 < s
  calc
    _ = C * ζ := by dsimp only [C]; ring
    _ ≤ |C| * ζ := mul_le_mul_of_nonneg_right (le_abs_self C) hζ.le
    _ < s := by nlinarith
end DifferentialGeometry


/-! Actual ball products preserve the original centered harmonic function. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory Metric WithLp
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Integral.Measure Tensor0SBundle
universe uE uH uM

/-- Original scalar harmonic data on a sufficiently large finite ball, with
small Gram error there and small Hessian energy on the fixed inner buffer,
construct an actual based ball product retaining that same scalar coordinate. -/
theorem exists_original_harmonic_product_constants
    (n : ℕ) (hn2 : 2 ≤ n) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ S > 216 * R, ∃ δ > 0,
      ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E], Module.finrank ℝ E = n →
      ∀ (H : Type uH) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (M : Type uM) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
        (g : SmoothRiemannianMetric I M), RiemannianMetricComplete g →
      ∀ (o : M) (f : M → ℝ), f o = 0 →
        ContMDiffOn I 𝓘(ℝ) ∞ f (riemannianBallOf g o S) →
        (∀ x ∈ riemannianBallOf g o S, laplacian (LeviCivita g) g f x = 0) →
        (∀ x ∈ riemannianBallOf g o S,
          Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) ≤ 1 + δ) →
        ricciBoundedBelowOn g (riemannianBallOf g o S) (((n - 1 : ℕ) : ℝ) * (-δ)) →
        letI : MeasurableSpace M := borel M
        (∫ x in riemannianBallOf g o S,
          (g.inner x (gradFun g f x) (gradFun g f x) - 1) ^ 2
            ∂riemannianVolumeMeasure I M g) ≤
          δ ^ 2 * (riemannianVolumeMeasure I M g).real (riemannianBallOf g o S) →
        (∫ x, normSq0S g x 2 (hessTensorAt g f x)
          ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o (108 * R)]) ≤ δ ^ 2 →
        letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
        letI : PseudoMetricSpace M := g.toPseudoMetricSpace
        letI : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
        ∃ (Y : Type uM) (dY : MetricSpace Y),
          letI := dY
          ∃ (cY : CompactSpace Y) (y₀ : Y),
            letI := cY
            let p : WithLp 2 (ℝ × Y) := toLp 2 (0, y₀)
            ∃ F : closedBall o R → closedBall p R,
              F ⟨o, mem_closedBall_self hR.le⟩ = ⟨p, mem_closedBall_self hR.le⟩ ∧
              (∀ x y, |dist (F x) (F y) - dist x y| ≤ ε) ∧
              (∀ y, ∃ x, dist (F x) y ≤ ε) ∧
              ∀ x, |(F x : WithLp 2 (ℝ × Y)).fst - f x| ≤ ε := by
  obtain ⟨s, hs, hsR, hs1, heSmall, herr⟩ := exists_original_product_error_budget hR hε
  obtain ⟨ζ, hζ, hbudget⟩ := exists_original_product_hessian_budget n (R := R) hs
  obtain ⟨S, hS, τ, hτ, hcoord⟩ :=
    exists_original_harmonic_distance_coordinate_constants.{uE, uH, uM} n
      (r := 216 * R) (ε := s) (A := 9 * R) (by positivity) hs (by positivity)
  let δ := min τ (min (s / 3) ζ)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hdτ : δ ≤ τ := min_le_left _ _
  have hds : δ ≤ s / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hdζ : δ ≤ ζ := (min_le_right _ _).trans (min_le_right _ _)
  have hd1 : δ ≤ 1 := by linarith
  refine ⟨S, hS, δ, hδ, ?_⟩
  intro E _ _ _ hn H _ I _ M _ _ _ _ _ _ _ g hg o f hf0 hf hΔ hgrad hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  intro hG hH
  have hRicτ : ricciBoundedBelowOn g (riemannianBallOf g o S)
      (((n - 1 : ℕ) : ℝ) * (-τ)) := by
    intro x hx v
    apply le_trans _ (hRic x hx v)
    apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg g x v)
    exact mul_le_mul_of_nonneg_left (neg_le_neg hdτ) (Nat.cast_nonneg _)
  have hGτ : (∫ x in riemannianBallOf g o S,
      (g.inner x (gradFun g f x) (gradFun g f x) - 1) ^ 2
        ∂riemannianVolumeMeasure I M g) ≤
      τ ^ 2 * (riemannianVolumeMeasure I M g).real (riemannianBallOf g o S) := by
    exact hG.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le hdτ 2)
      (measureReal_nonneg (μ := riemannianVolumeMeasure I M g)))
  obtain ⟨qm, qp, hfarM, hfarP, hclose⟩ := hcoord E hn H I M g hg o f hf hΔ
    (fun x hx => (hgrad x hx).trans (by linarith)) hRicτ hGτ
  let U := riemannianBallOf g o S
  let K₀ := riemannianClosedBallOf g o (162 * R)
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hK : IsCompact K₀ := hg.closedEBall_isCompact o _
  have hKU : K₀ ⊆ U := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < S)).mpr
      (by linarith))
  have hballK : riemannianBallOf g o (9 * (4 * (3 * R))) ⊆ K₀ := by
    intro x hx
    exact (show riemannianEDistOf g o x < ENNReal.ofReal (9 * (4 * (3 * R)))
      from hx).le.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hRic' : ricciBoundedBelowOn g (riemannianBallOf g o (9 * (4 * (3 * R))))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((1 : ℝ) ^ 2))) := by
    rw [hn]
    intro x hx v
    have hxS : x ∈ riemannianBallOf g o S := hKU (hballK hx)
    apply le_trans _ (hRic x hxS v)
    apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg g x v)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    norm_num only [one_pow]
    exact neg_le_neg hd1
  have hgrad' : ∀ x ∈ riemannianBallOf g o (3 * (4 * (3 * R))),
      g.inner x (gradFun g f x) (gradFun g f x) ≤ 1 + s := by
    intro x hx
    have hxS := riemannianBallOf_mono g o (show 3 * (4 * (3 * R)) ≤ S by linarith) hx
    have hb := hgrad x hxS
    have hz := metric_inner_self_nonneg g x (gradFun g f x)
    have hsqrt := Real.sq_sqrt hz
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 2
    rw [hsqrt] at hpow
    have hdd : δ ^ 2 ≤ δ := by nlinarith
    nlinarith
  have hclose' (x : M) (hx : x ∈ riemannianBallOf g o (4 * (3 * R))) :
      |f x - ((riemannianEDistOf g qm x).toReal -
        (riemannianEDistOf g qm o).toReal)| ≤ s ∧
      |-f x - ((riemannianEDistOf g qp x).toReal -
        (riemannianEDistOf g qp o).toReal)| ≤ s := by
    have hx' : x ∈ riemannianClosedBallOf g o (216 * R) :=
      (show riemannianEDistOf g o x < ENNReal.ofReal (4 * (3 * R)) from hx).le.trans
        (ENNReal.ofReal_le_ofReal (by linarith))
    simpa only [hf0, sub_zero] using hclose x hx'
  have henergy : (∫ x, normSq0S g x 2 (hessTensorAt g f x)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o (9 * (4 * (3 * R)))]) ≤ ζ ^ 2 := by
    simpa only [show 9 * (4 * (3 * R)) = 108 * R by ring] using
      hH.trans (pow_le_pow_left₀ hδ.le hdζ 2)
  have hgeom := exists_coordinate_closedBall_level_product_of_hessian_energy g hg
    (by omega : 2 ≤ Module.finrank ℝ E) o qm qp (q := 1) (R := R) (ρ := s)
    (ε := s) (ν := s) (ζ := ζ) (by norm_num) hR hs (by linarith)
    hs.le hs.le hζ.le (by linarith) hfarM hfarP hU hK hKU hballK hRic' hf0 hf
    hgrad' (fun x hx => (hclose' x hx).1) (fun x hx => (hclose' x hx).2) henergy
    (η := Real.toNNReal s)
    (by simpa only [hn, Real.coe_toNNReal _ hs.le] using hbudget)
    (by simpa only [originalProductE, originalProductQ, Real.coe_toNNReal _ hs.le]
      using heSmall)
  let Y := {y : M // y ∈ riemannianClosedBallOf g o (9 * R) ∧ f y = 0}
  have hf9 : ContinuousOn f (riemannianClosedBallOf g o (9 * R)) := by
    apply hf.continuousOn.mono
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < S)).mpr
      (by linarith))
  have hz := hf9.preimage_isClosed_of_isClosed (hg.closedEBall_isCompact o (9 * R)).isClosed
    (isClosed_singleton (x := (0 : ℝ)))
  let : CompactSpace Y := isCompact_iff_compactSpace.mp
    ((hg.closedEBall_isCompact o (9 * R)).of_isClosed_subset hz inter_subset_left)
  let y₀ : Y := ⟨o, by
    constructor
    · change riemannianEDistOf g o o ≤ ENNReal.ofReal (9 * R)
      rw [riemannianEDistOf_self]
      exact bot_le
    · exact hf0⟩
  let p : WithLp 2 (ℝ × Y) := toLp 2 (0, y₀)
  let : Nonempty (closedBall o R) := ⟨⟨o, mem_closedBall_self hR.le⟩⟩
  let : Nonempty (closedBall p R) := ⟨⟨p, mem_closedBall_self hR.le⟩⟩
  refine ⟨Y, inferInstance, inferInstance, y₀, ?_⟩
  have hmaps : ∃ F : closedBall o R → closedBall p R,
      F ⟨o, mem_closedBall_self hR.le⟩ = ⟨p, mem_closedBall_self hR.le⟩ ∧
      (∀ x y, |dist (F x) (F y) - dist x y| ≤ 3 * originalProductE R s) ∧
      (∀ y, ∃ x, dist (F x) y ≤ originalProductError R s) ∧
      ∀ x, |(F x : WithLp 2 (ℝ × Y)).fst - f x| ≤ 2 * originalProductE R s := by
    convert hgeom using 1
    simp only [originalProductE, originalProductQ, originalProductError,
      Real.coe_toNNReal _ hs.le]
    rfl
  obtain ⟨F, hF0, hFd, hFden, hFc⟩ := hmaps
  have he : 0 ≤ originalProductE R s := Real.sqrt_nonneg _
  have hterm : 0 ≤ Real.sqrt
      ((2 * s + originalProductE R s) * (2 * R + 2 * s + originalProductE R s)) :=
    Real.sqrt_nonneg _
  have herror : 3 * originalProductE R s ≤ ε := by
    dsimp only [originalProductError] at herr
    linarith
  refine ⟨F, hF0, fun x y => (hFd x y).trans herror, ?_, ?_⟩
  · intro y
    obtain ⟨x, hx⟩ := hFden y
    exact ⟨x, hx.trans herr⟩
  · intro x
    exact (hFc x).trans (by linarith)
end DifferentialGeometry
