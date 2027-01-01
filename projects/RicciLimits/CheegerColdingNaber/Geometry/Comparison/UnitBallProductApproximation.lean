/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic
import CheegerColdingNaber.Geometry.Metric.RiemannianProductGH
import CheegerColdingNaber.Geometry.Measure.BallProbability
import CheegerColdingNaber.Geometry.Metric.HessianIntegrability
import CheegerColdingNaber.Geometry.Comparison.CenteredHarmonicDistance

/-! Scalar choices for the actual unit-radius product approximation. -/
noncomputable section
open Filter
open scoped Topology
namespace DifferentialGeometry

private def unitProductQ (s : ℝ) : ℝ :=
  let r : ℝ := 4 * (3 * 1)
  let D := 6 * s + 4 * s
  2 * (Real.sqrt (1 + s) * max 1 (2 * r) * s +
    4 * r * Real.sqrt (4 * r * D + 4 * r ^ 2 * s * (1 + s))) + 16 * r * (2 + s) * s

private def unitProductE (s : ℝ) : ℝ := Real.sqrt (2 * unitProductQ s)

private def unitProductGH (s : ℝ) : ℝ :=
  2 * Real.sqrt ((2 * s + unitProductE s) * (2 + 2 * s + unitProductE s)) +
    9 * unitProductE s / 2

private theorem exists_unit_product_error_budget {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 / 4 ∧ unitProductE s ≤ 1 ∧ unitProductGH s ≤ ε := by
  have he : Continuous unitProductE := by
    unfold unitProductE unitProductQ
    fun_prop
  have hgh : Continuous unitProductGH := by
    unfold unitProductGH
    fun_prop
  have he0 : unitProductE 0 = 0 := by norm_num [unitProductE, unitProductQ]
  have hgh0 : unitProductGH 0 = 0 := by norm_num [unitProductGH, he0]
  have hevent : ∀ᶠ s in 𝓝 (0 : ℝ), unitProductE s < 1 :=
    he.continuousAt.tendsto.eventually (gt_mem_nhds (by rw [he0]; norm_num))
  have hgevent : ∀ᶠ s in 𝓝 (0 : ℝ), unitProductGH s < ε :=
    hgh.continuousAt.tendsto.eventually (gt_mem_nhds (by rwa [hgh0]))
  obtain ⟨r, hr, hgood⟩ := Metric.eventually_nhds_iff.mp (hevent.and hgevent)
  let s := min (r / 2) (1 / 4)
  have hs : 0 < s := lt_min (half_pos hr) (by norm_num)
  have hsr : s < r := (min_le_left _ _).trans_lt (by linarith)
  have hh := hgood (show dist s 0 < r by rw [Real.dist_eq, sub_zero, abs_of_pos hs]; exact hsr)
  exact ⟨s, hs, min_le_right _ _, hh.1.le, hh.2.le⟩
end DifferentialGeometry

/-! A positive Hessian tolerance for the explicit unit-radius product estimate. -/
noncomputable section
namespace DifferentialGeometry
open Geometry.Riemannian.VolumeComparison

private theorem exists_unit_product_hessian_budget (n : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ ζ : ℝ, 0 < ζ ∧
      let r : ℝ := 4 * (3 * 1)
      let V := hyperbolicRadialVolume 1 (n - 1)
      let J := (V (9 * r) / V r) * (V (2 * r) / V s)
      let K := fun t : ℝ => (2 : ℝ) ^ (n - 1) *
        Real.exp (1 * ((n - 1 : ℕ) : ℝ) * (2 * t)) * (2 * t)
      2 * K r * (2 * r + 12 * r * K (3 * r)) * ζ * J ^ 3 < s := by
  let r : ℝ := 4 * (3 * 1)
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

/-! The actual open-ball conditional Hessian average is bounded by the closed-ball integral. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure Tensor0SBundle
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem conditional_hessian_le_closed_average
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {r : ℝ} (hr : 0 < r) (h : M → ℝ)
    (hi : IntegrableOn (fun x => normSq0S g x 2 (hessTensorAt g h x))
      (riemannianClosedBallOf g o r) (riemannianVolumeMeasure I M g)) :
    (∫ x, normSq0S g x 2 (hessTensorAt g h x)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]) ≤
      (∫ x in riemannianClosedBallOf g o r, normSq0S g x 2 (hessTensorAt g h x)
        ∂riemannianVolumeMeasure I M g) /
        (riemannianVolumeMeasure I M g).real (riemannianBallOf g o r) := by
  have hmass := riemannianBall_volume_ne_zero_ne_top g hg o hr
  have hpos : 0 < (riemannianVolumeMeasure I M g).real (riemannianBallOf g o r) :=
    ENNReal.toReal_pos hmass.1 hmass.2
  have hsub : riemannianBallOf g o r ⊆ riemannianClosedBallOf g o r :=
    fun x hx => (show riemannianEDistOf g o x < ENNReal.ofReal r from hx).le
  have hle := setIntegral_mono_set hi
    (Eventually.of_forall fun x => normSq0S_nonneg g x 2 (hessTensorAt g h x))
    (Eventually.of_forall hsub)
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  change _ ≤ _ / (riemannianVolumeMeasure I M g).real (riemannianBallOf g o r)
  rw [mul_comm, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right hle hpos.le
end DifferentialGeometry

/-! Actual harmonic data on fixed buffers for unit-ball product approximation. -/
noncomputable section
universe uE uH uM
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian Integral.Measure Tensor0SBundle
open Geometry.Riemannian.VolumeComparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance {M : Type*} [TopologicalSpace M] : MeasurableSpace M := borel M
private local instance {M : Type*} [TopologicalSpace M] : BorelSpace M := ⟨rfl⟩

private theorem exists_unit_product_harmonic_data
    (n : ℕ) (hn2 : 2 ≤ n) {s ζ : ℝ} (hs : 0 < s) (hζ : 0 < ζ) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ L : ℝ, 0 < L ∧
      ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E], Module.finrank ℝ E = n →
      ∀ (H : Type uH) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (M : Type uM) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
        (g : SmoothRiemannianMetric I M), RiemannianMetricComplete g →
      ∀ (o p₁ p₂ : M),
        ricciBoundedBelowOn g (riemannianBallOf g o (2 * L))
          (((n - 1 : ℕ) : ℝ) * (-τ)) →
        L ≤ (riemannianEDistOf g o p₁).toReal →
        L ≤ (riemannianEDistOf g o p₂).toReal →
        (riemannianEDistOf g p₁ o).toReal + (riemannianEDistOf g p₂ o).toReal -
          (riemannianEDistOf g p₁ p₂).toReal ≤ τ →
        ricciBoundedBelowOn g (riemannianBallOf g o 108) (-((n - 1 : ℕ) : ℝ)) ∧
        9 ≤ (riemannianEDistOf g o p₁).toReal ∧
        9 ≤ (riemannianEDistOf g o p₂).toReal ∧
        ∃ h : M → ℝ, h o = 0 ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h (riemannianBallOf g o 216) ∧
          (∀ x ∈ riemannianBallOf g o 36, normGradSqFun g h x ≤ 1 + s) ∧
          (∀ x ∈ riemannianBallOf g o 12,
            |h x - ((riemannianEDistOf g p₁ x).toReal -
              (riemannianEDistOf g p₁ o).toReal)| ≤ s) ∧
          (∀ x ∈ riemannianBallOf g o 12,
            |-h x - ((riemannianEDistOf g p₂ x).toReal -
              (riemannianEDistOf g p₂ o).toReal)| ≤ s) ∧
          (∫ x, normSq0S g x 2 (hessTensorAt g h x)
            ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o 108]) ≤ ζ ^ 2 := by
  let α := min (s / 216) (min s ((216 : ℝ) ^ 2 * ζ ^ 2))
  have hα : 0 < α := lt_min (div_pos hs (by norm_num))
    (lt_min hs (mul_pos (by norm_num) (sq_pos_of_pos hζ)))
  have hαsmall : α ≤ s / 216 := min_le_left _ _
  have hαs : α ≤ s := (min_le_right _ _).trans (min_le_left _ _)
  have hαζ : α ≤ (216 : ℝ) ^ 2 * ζ ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨τ₀, hτ₀, L₀, hL₀, happ⟩ :=
    exists_centered_opposite_harmonic_approximation_constants.{uE, uH, uM} n hn2 hα
  let B := max L₀ 1
  let L := 216 * B
  let τ := min (τ₀ / (216 : ℝ) ^ 2) 1
  have hB : 1 ≤ B := le_max_right _ _
  have hL₀B : L₀ ≤ B := le_max_left _ _
  have hL : 0 < L := by dsimp only [L]; positivity
  have hτ : 0 < τ := lt_min (div_pos hτ₀ (by norm_num)) (by norm_num)
  have hτ₀' : τ ≤ τ₀ / (216 : ℝ) ^ 2 := min_le_left _ _
  have hτ1 : τ ≤ 1 := min_le_right _ _
  have hL216 : (216 : ℝ) ≤ L := by dsimp only [L]; nlinarith
  refine ⟨τ, hτ, L, hL, ?_⟩
  intro E _ _ _ hn H _ I _ M _ _ _ _ _ _ g hg o p₁ p₂ hRic hfar₁ hfar₂ hbase
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ConnectedSpace M := { toNonempty := ⟨o⟩ }
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : T2Space (TangentBundle I M) := inferInstance
  let μ := riemannianVolumeMeasure I M g
  let m : ℝ := ((n - 1 : ℕ) : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hRic₀ : ricciBoundedBelowOn g (riemannianBallOf g o (2 * L₀ * 216))
      (m * (-τ₀) / (216 : ℝ) ^ 2) := by
    apply ricciBoundedBelowOn_mono_bound (b := m * (-τ))
    · have hh := mul_le_mul_of_nonneg_left hτ₀' hm
      nlinarith
    · apply ricciBoundedBelowOn_mono _ hRic
      apply riemannianBallOf_mono
      dsimp only [L]
      nlinarith
  have hfar₁₀ : L₀ * 216 ≤ (riemannianEDistOf g o p₁).toReal := by
    dsimp only [L] at hfar₁
    nlinarith
  have hfar₂₀ : L₀ * 216 ≤ (riemannianEDistOf g o p₂).toReal := by
    dsimp only [L] at hfar₂
    nlinarith
  have hbase₀ : (riemannianEDistOf g p₁ o).toReal +
      (riemannianEDistOf g p₂ o).toReal - (riemannianEDistOf g p₁ p₂).toReal ≤ τ₀ * 216 := by
    nlinarith [hτ₀']
  obtain ⟨h, h0, hh, _, hplus, hminus, hHi, hH, hgrad⟩ :=
    happ E hn H I M g hg o p₁ p₂ 216 (by norm_num) hRic₀ hfar₁₀ hfar₂₀ hbase₀
  norm_num only [show (216 : ℝ) / 2 = 108 by norm_num,
    show (216 : ℝ) ^ 2 = 46656 by norm_num] at hHi hH
  norm_num only [show (216 : ℝ) / 4 = 54 by norm_num] at hgrad
  have hRic1 : ricciBoundedBelowOn g (riemannianBallOf g o 108) (-m) := by
    apply ricciBoundedBelowOn_mono_bound (b := m * (-τ))
    · nlinarith [mul_le_mul_of_nonneg_left hτ1 hm]
    · exact ricciBoundedBelowOn_mono (riemannianBallOf_mono g o (by linarith)) hRic
  have hclose : α * 216 ≤ s := (le_div_iff₀ (by norm_num : (0 : ℝ) < 216)).mp hαsmall
  refine ⟨hRic1, by linarith, by linarith, h, h0, hh, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (hgrad x (riemannianBallOf_mono g o (by norm_num : (36 : ℝ) ≤ 54) hx)).trans
      (add_le_add (le_refl 1) hαs)
  · intro x hx
    exact (hplus x (riemannianBallOf_mono g o (by norm_num : (12 : ℝ) ≤ 216) hx)).trans hclose
  · intro x hx
    exact (hminus x (riemannianBallOf_mono g o (by norm_num : (12 : ℝ) ≤ 216) hx)).trans hclose
  · have havg := conditional_hessian_le_closed_average g hg o (by norm_num : (0 : ℝ) < 108) h hHi
    apply havg.trans
    have hscaled : 46656 * ((∫ x in riemannianClosedBallOf g o 108,
        normSq0S g x 2 (hessTensorAt g h x) ∂μ) /
        μ.real (riemannianBallOf g o 108)) ≤ α := by
      simpa only [mul_div_assoc] using hH
    norm_num only [show (216 : ℝ) ^ 2 = 46656 by norm_num] at hαζ
    nlinarith
end DifferentialGeometry

/-! Actual unit-ball product approximation from local Ricci geometry and small excess. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Metric GromovHausdorff
open scoped Manifold ContDiff Topology ENNReal NNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian Integral.Measure Tensor0SBundle
open Geometry.Riemannian.VolumeComparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance {M : Type*} [TopologicalSpace M] : MeasurableSpace M := borel M
private local instance {M : Type*} [TopologicalSpace M] : BorelSpace M := ⟨rfl⟩

private theorem unit_product_proper
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M) :
    let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    let : PseudoMetricSpace M := g.toPseudoMetricSpace
    ProperSpace M := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  by_cases hn : Module.finrank ℝ E = 0
  · let : Subsingleton M := subsingleton_of_preconnected_of_finrank_eq_zero I hn
    infer_instance
  · let : NeZero (Module.finrank ℝ E) := ⟨hn⟩
    let : ConnectedSpace M := { toNonempty := ⟨o⟩ }
    let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
    let : T2Space (TangentBundle I M) := inferInstance
    exact hg.properSpace_toPseudoMetricSpace

/-- Remote poles and small actual excess under a local Ricci bound give a
unit-ball approximation by the Euclidean product with an actual compact metric
factor. All constants precede the model space and geometry. -/
theorem exists_unit_ball_product_approximation_constants
    (n : ℕ) (hn2 : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ L : ℝ, 0 < L ∧
      ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E], Module.finrank ℝ E = n →
      ∀ (H : Type uH) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (M : Type uM) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
        (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g),
      ∀ (o p₁ p₂ : M),
        ricciBoundedBelowOn g (riemannianBallOf g o (2 * L))
          (((n - 1 : ℕ) : ℝ) * (-τ)) →
        L ≤ (riemannianEDistOf g o p₁).toReal →
        L ≤ (riemannianEDistOf g o p₂).toReal →
        (riemannianEDistOf g p₁ o).toReal + (riemannianEDistOf g p₂ o).toReal -
          (riemannianEDistOf g p₁ p₂).toReal ≤ τ →
        letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
        letI : PseudoMetricSpace M := g.toPseudoMetricSpace
        letI : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
        letI : ProperSpace M := unit_product_proper g hg o
        ∃ (Y : Type uM) (dY : MetricSpace Y),
          letI := dY
          ∃ (cY : CompactSpace Y) (y₀ : Y),
            letI := cY
            let p : WithLp 2 (ℝ × Y) := WithLp.toLp 2 (0, y₀)
            letI : Nonempty (closedBall o (1 : ℝ)) := ⟨⟨o, mem_closedBall_self (by norm_num)⟩⟩
            letI : Nonempty (closedBall p (1 : ℝ)) := ⟨⟨p, mem_closedBall_self (by norm_num)⟩⟩
            ghDist (closedBall o (1 : ℝ)) (closedBall p (1 : ℝ)) ≤ ε := by
  obtain ⟨s, hs, hs14, heSmall, hGH⟩ := exists_unit_product_error_budget hε
  obtain ⟨ζ, hζ, hbudget⟩ := exists_unit_product_hessian_budget n hs
  obtain ⟨τ, hτ, L, hL, hdata⟩ :=
    exists_unit_product_harmonic_data.{uE, uH, uM} n hn2 hs hζ
  refine ⟨τ, hτ, L, hL, ?_⟩
  intro E _ _ _ hn H _ I _ M _ _ _ _ _ _ g hg o p₁ p₂ hRic hfar₁ hfar₂ hbase
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ConnectedSpace M := { toNonempty := ⟨o⟩ }
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : T2Space (TangentBundle I M) := inferInstance
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  obtain ⟨hRic108, hfar9₁, hfar9₂, h, h0, hh, hgrad, hplus, hminus, henergy⟩ :=
    hdata E hn H I M g hg o p₁ p₂ hRic hfar₁ hfar₂ hbase
  let U := riemannianBallOf g o 216
  let K₀ := riemannianClosedBallOf g o 162
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hK : IsCompact K₀ := hg.closedEBall_isCompact o _
  have hKU : K₀ ⊆ U := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 216)).mpr
      (by norm_num))
  have hballK : riemannianBallOf g o (9 * (4 * (3 * (1 : ℝ)))) ⊆ K₀ := by
    intro x hx
    exact (show riemannianEDistOf g o x < ENNReal.ofReal (9 * (4 * (3 * (1 : ℝ))))
      from hx).le.trans (ENNReal.ofReal_le_ofReal (by norm_num))
  have hRic' : ricciBoundedBelowOn g (riemannianBallOf g o (9 * (4 * (3 * (1 : ℝ)))))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((1 : ℝ) ^ 2))) := by
    simpa only [hn, one_pow, mul_neg_one,
      show (9 : ℝ) * (4 * (3 * 1)) = 108 by norm_num] using hRic108
  have hgrad' : ∀ x ∈ riemannianBallOf g o (3 * (4 * (3 * (1 : ℝ)))),
      g.inner x (gradFun g h x) (gradFun g h x) ≤ 1 + s := by
    simpa only [normGradSqFun_def,
      show (3 : ℝ) * (4 * (3 * 1)) = 36 by norm_num] using hgrad
  have hplus' : ∀ x ∈ riemannianBallOf g o (4 * (3 * (1 : ℝ))),
      |h x - ((riemannianEDistOf g p₁ x).toReal -
        (riemannianEDistOf g p₁ o).toReal)| ≤ s := by
    simpa only [show (4 : ℝ) * (3 * 1) = 12 by norm_num] using hplus
  have hminus' : ∀ x ∈ riemannianBallOf g o (4 * (3 * (1 : ℝ))),
      |-h x - ((riemannianEDistOf g p₂ x).toReal -
        (riemannianEDistOf g p₂ o).toReal)| ≤ s := by
    simpa only [show (4 : ℝ) * (3 * 1) = 12 by norm_num] using hminus
  have henergy' : (∫ x, normSq0S g x 2 (hessTensorAt g h x)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o (9 * (4 * (3 * (1 : ℝ))))]) ≤
      ζ ^ 2 := by
    simpa only [show (9 : ℝ) * (4 * (3 * 1)) = 108 by norm_num] using henergy
  have hgeom := ghDist_riemannian_closedBall_level_product_le_of_hessian_energy g hg
    (by omega : 2 ≤ Module.finrank ℝ E) o p₁ p₂ (q := 1) (R := 1) (ρ := s)
    (ε := s) (ν := s) (ζ := ζ) (by norm_num) (by norm_num) hs (by linarith)
    hs.le hs.le hζ.le (by linarith) (by simpa only [mul_one] using hfar9₁)
    (by simpa only [mul_one] using hfar9₂) hU hK hKU hballK hRic' h0 hh
    hgrad' hplus' hminus' henergy' (η := Real.toNNReal s)
    (by simpa only [hn, Real.coe_toNNReal _ hs.le] using hbudget)
    (by simpa only [unitProductE, unitProductQ, Real.coe_toNNReal _ hs.le] using heSmall)
  let Y := {y : M // y ∈ riemannianClosedBallOf g o (9 * (1 : ℝ)) ∧ h y = 0}
  have hf9 : ContinuousOn h (riemannianClosedBallOf g o (9 * (1 : ℝ))) := by
    apply hh.continuousOn.mono
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 216)).mpr
      (by norm_num))
  have hz := hf9.preimage_isClosed_of_isClosed (hg.closedEBall_isCompact o (9 * (1 : ℝ))).isClosed
    (isClosed_singleton (x := (0 : ℝ)))
  let : CompactSpace Y := isCompact_iff_compactSpace.mp
    ((hg.closedEBall_isCompact o (9 * (1 : ℝ))).of_isClosed_subset hz inter_subset_left)
  let y₀ : Y := ⟨o, by
    constructor
    · change riemannianEDistOf g o o ≤ ENNReal.ofReal (9 * (1 : ℝ))
      rw [riemannianEDistOf_self]
      exact bot_le
    · exact h0⟩
  let p : WithLp 2 (ℝ × Y) := WithLp.toLp 2 (0, y₀)
  let : Nonempty (closedBall o (1 : ℝ)) := ⟨⟨o, mem_closedBall_self (by norm_num)⟩⟩
  let : Nonempty (closedBall p (1 : ℝ)) := ⟨⟨p, mem_closedBall_self (by norm_num)⟩⟩
  refine ⟨Y, inferInstance, inferInstance, y₀, ?_⟩
  change ghDist (closedBall o (1 : ℝ)) (closedBall p (1 : ℝ)) ≤ ε
  have hbound : ghDist (closedBall o (1 : ℝ)) (closedBall p (1 : ℝ)) ≤ unitProductGH s := by
    convert hgeom using 1
    simp only [unitProductGH, unitProductE, unitProductQ,
        Real.coe_toNNReal _ hs.le, mul_one]
  exact hbound.trans hGH

/-- Remote poles and small actual excess under a local Ricci bound give a
unit-ball approximation by the Euclidean product with an actual compact metric
factor. All constants precede the model space and geometry. -/
theorem exists_based_unit_ball_product_approximation_constants
    (n : ℕ) (hn2 : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ L : ℝ, 0 < L ∧
      ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E], Module.finrank ℝ E = n →
      ∀ (H : Type uH) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (M : Type uM) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
        (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g),
      ∀ (o p₁ p₂ : M),
        ricciBoundedBelowOn g (riemannianBallOf g o (2 * L))
          (((n - 1 : ℕ) : ℝ) * (-τ)) →
        L ≤ (riemannianEDistOf g o p₁).toReal →
        L ≤ (riemannianEDistOf g o p₂).toReal →
        (riemannianEDistOf g p₁ o).toReal + (riemannianEDistOf g p₂ o).toReal -
          (riemannianEDistOf g p₁ p₂).toReal ≤ τ →
        letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
        letI : PseudoMetricSpace M := g.toPseudoMetricSpace
        letI : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
        letI : ProperSpace M := unit_product_proper g hg o
        ∃ (Y : Type uM) (dY : MetricSpace Y),
          letI := dY
          ∃ (cY : CompactSpace Y) (y₀ : Y),
            letI := cY
            let p : WithLp 2 (ℝ × Y) := WithLp.toLp 2 (0, y₀)
            letI : Nonempty (closedBall o (1 : ℝ)) := ⟨⟨o, mem_closedBall_self (by norm_num)⟩⟩
            letI : Nonempty (closedBall p (1 : ℝ)) := ⟨⟨p, mem_closedBall_self (by norm_num)⟩⟩
            ∃ F : closedBall o (1 : ℝ) → closedBall p (1 : ℝ),
              F ⟨o, mem_closedBall_self (by norm_num)⟩ =
                ⟨p, mem_closedBall_self (by norm_num)⟩ ∧
              (∀ x y, |dist (F x) (F y) - dist x y| ≤ ε) ∧
              ∀ y, ∃ x, dist (F x) y ≤ ε := by
  obtain ⟨s, hs, hs14, heSmall, hGH⟩ := exists_unit_product_error_budget hε
  obtain ⟨ζ, hζ, hbudget⟩ := exists_unit_product_hessian_budget n hs
  obtain ⟨τ, hτ, L, hL, hdata⟩ :=
    exists_unit_product_harmonic_data.{uE, uH, uM} n hn2 hs hζ
  refine ⟨τ, hτ, L, hL, ?_⟩
  intro E _ _ _ hn H _ I _ M _ _ _ _ _ _ g hg o p₁ p₂ hRic hfar₁ hfar₂ hbase
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ConnectedSpace M := { toNonempty := ⟨o⟩ }
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : T2Space (TangentBundle I M) := inferInstance
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  obtain ⟨hRic108, hfar9₁, hfar9₂, h, h0, hh, hgrad, hplus, hminus, henergy⟩ :=
    hdata E hn H I M g hg o p₁ p₂ hRic hfar₁ hfar₂ hbase
  let U := riemannianBallOf g o 216
  let K₀ := riemannianClosedBallOf g o 162
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hK : IsCompact K₀ := hg.closedEBall_isCompact o _
  have hKU : K₀ ⊆ U := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 216)).mpr
      (by norm_num))
  have hballK : riemannianBallOf g o (9 * (4 * (3 * (1 : ℝ)))) ⊆ K₀ := by
    intro x hx
    exact (show riemannianEDistOf g o x < ENNReal.ofReal (9 * (4 * (3 * (1 : ℝ))))
      from hx).le.trans (ENNReal.ofReal_le_ofReal (by norm_num))
  have hRic' : ricciBoundedBelowOn g (riemannianBallOf g o (9 * (4 * (3 * (1 : ℝ)))))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((1 : ℝ) ^ 2))) := by
    simpa only [hn, one_pow, mul_neg_one,
      show (9 : ℝ) * (4 * (3 * 1)) = 108 by norm_num] using hRic108
  have hgrad' : ∀ x ∈ riemannianBallOf g o (3 * (4 * (3 * (1 : ℝ)))),
      g.inner x (gradFun g h x) (gradFun g h x) ≤ 1 + s := by
    simpa only [normGradSqFun_def,
      show (3 : ℝ) * (4 * (3 * 1)) = 36 by norm_num] using hgrad
  have hplus' : ∀ x ∈ riemannianBallOf g o (4 * (3 * (1 : ℝ))),
      |h x - ((riemannianEDistOf g p₁ x).toReal -
        (riemannianEDistOf g p₁ o).toReal)| ≤ s := by
    simpa only [show (4 : ℝ) * (3 * 1) = 12 by norm_num] using hplus
  have hminus' : ∀ x ∈ riemannianBallOf g o (4 * (3 * (1 : ℝ))),
      |-h x - ((riemannianEDistOf g p₂ x).toReal -
        (riemannianEDistOf g p₂ o).toReal)| ≤ s := by
    simpa only [show (4 : ℝ) * (3 * 1) = 12 by norm_num] using hminus
  have henergy' : (∫ x, normSq0S g x 2 (hessTensorAt g h x)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o (9 * (4 * (3 * (1 : ℝ))))]) ≤
      ζ ^ 2 := by
    simpa only [show (9 : ℝ) * (4 * (3 * 1)) = 108 by norm_num] using henergy
  have hgeom := exists_based_closedBall_level_product_of_hessian_energy g hg
    (by omega : 2 ≤ Module.finrank ℝ E) o p₁ p₂ (q := 1) (R := 1) (ρ := s)
    (ε := s) (ν := s) (ζ := ζ) (by norm_num) (by norm_num) hs (by linarith)
    hs.le hs.le hζ.le (by linarith) (by simpa only [mul_one] using hfar9₁)
    (by simpa only [mul_one] using hfar9₂) hU hK hKU hballK hRic' h0 hh
    hgrad' hplus' hminus' henergy' (η := Real.toNNReal s)
    (by simpa only [hn, Real.coe_toNNReal _ hs.le] using hbudget)
    (by simpa only [unitProductE, unitProductQ, Real.coe_toNNReal _ hs.le] using heSmall)
  let Y := {y : M // y ∈ riemannianClosedBallOf g o (9 * (1 : ℝ)) ∧ h y = 0}
  have hf9 : ContinuousOn h (riemannianClosedBallOf g o (9 * (1 : ℝ))) := by
    apply hh.continuousOn.mono
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 216)).mpr
      (by norm_num))
  have hz := hf9.preimage_isClosed_of_isClosed (hg.closedEBall_isCompact o (9 * (1 : ℝ))).isClosed
    (isClosed_singleton (x := (0 : ℝ)))
  let : CompactSpace Y := isCompact_iff_compactSpace.mp
    ((hg.closedEBall_isCompact o (9 * (1 : ℝ))).of_isClosed_subset hz inter_subset_left)
  let y₀ : Y := ⟨o, by
    constructor
    · change riemannianEDistOf g o o ≤ ENNReal.ofReal (9 * (1 : ℝ))
      rw [riemannianEDistOf_self]
      exact bot_le
    · exact h0⟩
  let p : WithLp 2 (ℝ × Y) := WithLp.toLp 2 (0, y₀)
  let : Nonempty (closedBall o (1 : ℝ)) := ⟨⟨o, mem_closedBall_self (by norm_num)⟩⟩
  let : Nonempty (closedBall p (1 : ℝ)) := ⟨⟨p, mem_closedBall_self (by norm_num)⟩⟩
  refine ⟨Y, inferInstance, inferInstance, y₀, ?_⟩
  have hmaps : ∃ F : closedBall o (1 : ℝ) → closedBall p (1 : ℝ),
      F ⟨o, mem_closedBall_self (by norm_num)⟩ =
        ⟨p, mem_closedBall_self (by norm_num)⟩ ∧
      (∀ x y, |dist (F x) (F y) - dist x y| ≤ 3 * unitProductE s) ∧
      ∀ y, ∃ x, dist (F x) y ≤
        2 * Real.sqrt ((2 * s + unitProductE s) * (2 + 2 * s + unitProductE s)) +
          3 * unitProductE s := by
    convert hgeom using 1
    simp only [unitProductE, unitProductQ, Real.coe_toNNReal _ hs.le, mul_one]
    rfl
  obtain ⟨F, hF0, hFd, hFden⟩ := hmaps
  have he : 0 ≤ unitProductE s := Real.sqrt_nonneg _
  have hb : 0 ≤ Real.sqrt
      ((2 * s + unitProductE s) * (2 + 2 * s + unitProductE s)) := Real.sqrt_nonneg _
  have hG : 2 * Real.sqrt
      ((2 * s + unitProductE s) * (2 + 2 * s + unitProductE s)) +
      9 * unitProductE s / 2 ≤ ε := hGH
  refine ⟨F, hF0, fun x y => (hFd x y).trans (by linarith), ?_⟩
  intro y
  obtain ⟨x, hx⟩ := hFden y
  exact ⟨x, hx.trans (by linarith)⟩
end DifferentialGeometry
