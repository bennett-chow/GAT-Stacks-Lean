/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientSegments
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.HessianPythagoreanSelected
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PythagoreanPerturbation
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.ScalarSeparationPerturbation

/-! Passing from selected triples to prescribed endpoints in a buffered ball. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Tensor0SBundle Integral.Measure
open Geometry.Riemannian Geometry.Riemannian.Geodesic Geometry.Riemannian.Exponential
open Geometry.Riemannian.VolumeComparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [MetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem lipschitzOn_scalar_of_buffered_gradient_bound
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (o : M) {r : ℝ} (hr : 0 < r) {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hballU : {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)} ⊆ U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) {ε : ℝ}
    (hgrad : ∀ y ∈ {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)},
      g.inner y (gradFun g f y) (gradFun g f y) ≤ 1 + ε) :
    LipschitzOnWith ⟨Real.sqrt (1 + ε), Real.sqrt_nonneg _⟩ f
      {y : M | riemannianEDist I o y < ENNReal.ofReal r} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hσ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      riemannianEDist I o (minJoin g hEnorm x y t) < ENNReal.ofReal (3 * r) :=
    minJoin_mem_ball_three_mul g hEnorm o hr hx hy ht
  have ha := enorm_sub_le_lintegral_gradient_minJoin g hEnorm x y
    (fun t ht => (hf.contMDiffAt (hU.mem_nhds (hballU (hσ t ht)))).of_le (by simp))
  have hI : (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt
      (g.inner (minJoin g hEnorm x y t) (gradFun g f (minJoin g hEnorm x y t))
        (gradFun g f (minJoin g hEnorm x y t))))) ≤ ENNReal.ofReal (Real.sqrt (1 + ε)) := by
    calc
      _ ≤ ∫⁻ _t in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt (1 + ε)) := by
        apply setLIntegral_mono' measurableSet_Icc
        intro t ht
        exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hgrad _ (hσ t ht)))
      _ = _ := by simp
  have hh := ha.trans (mul_le_mul' le_rfl hI)
  have hreal : |f y - f x| ≤ Real.sqrt (1 + ε) * dist x y := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)).mp
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← edist_dist,
      IsRiemannianManifold.out (I := I)]
    simpa only [← ofReal_norm, Real.norm_eq_abs, mul_comm] using hh
  change |f x - f y| ≤ Real.sqrt (1 + ε) * dist x y
  simpa only [abs_sub_comm] using hreal

/-- An actual ambient Hessian-mass bound gives a quantitative Pythagorean
comparison at prescribed points. The scalar gap is derived from a Lipschitz
reference and approximation errors, and selected points are returned to the
prescribed ones using the derived local scalar Lipschitz estimate. -/
theorem enorm_pythagorean_discrepancy_le_of_hessian_mass_and_reference
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    {U : Set M} {ρ : ℝ} (hρ : 0 < ρ) (x₀ p₀ z₀ : M)
    (hAsub : Metric.ball x₀ ρ ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hBsub : Metric.ball p₀ ρ ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hCsub : Metric.ball z₀ ρ ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hRic : ricciBoundedBelowOn g
      {y : M | riemannianEDist I o y < ENNReal.ofReal (9 * r)}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (hU : IsOpen U)
    (hballU : {y : M | riemannianEDist I o y < ENNReal.ofReal (9 * r)} ⊆ U)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) {η : ℝ≥0∞}
    {ε ν κ : ℝ} (hε : 0 ≤ ε) (hν : 0 ≤ ν) (hκ : 0 ≤ κ)
    (hgrad : ∀ y ∈ {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)},
      g.inner y (gradFun g f y) (gradFun g f y) ≤ 1 + ε)
    {b : M → ℝ}
    (hb : LipschitzOnWith 1 b {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hclose : ∀ y ∈ {y : M | riemannianEDist I o y < ENNReal.ofReal r}, |f y - b y| ≤ ν)
    (hcal : dist p₀ z₀ - (b z₀ - b p₀) ≤ κ)
    (hsmall :
      let μ := riemannianVolumeMeasure I M g
      let A := Metric.ball x₀ ρ
      let B := Metric.ball p₀ ρ
      let C := Metric.ball z₀ ρ
      let D := {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)}
      let K := fun R : ℝ => ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * R))) * ENNReal.ofReal (2 * R)
      K r * (μ B + μ C) *
        (μ A * ENNReal.ofReal (2 * r) + ENNReal.ofReal (6 * r) * K (3 * r) * (μ A + μ D)) *
          (∫⁻ z in {y : M | riemannianEDist I o y < ENNReal.ofReal (9 * r)},
            ENNReal.ofReal (Real.sqrt (normSq0S g z 2 (hessTensorAt g f z))) ∂μ) <
            η * (μ A * (μ B * μ C))) :
    let D := κ + 4 * ρ + 2 * ν
    ‖(dist x₀ z₀ ^ 2 - (f z₀ - f x₀) ^ 2) -
        (dist x₀ p₀ ^ 2 - (f p₀ - f x₀) ^ 2)‖ₑ ≤
      2 * (ENNReal.ofReal (Real.sqrt (1 + ε)) * max 1 (ENNReal.ofReal (2 * r)) * η +
        ENNReal.ofReal (4 * r) *
          ENNReal.ofReal (Real.sqrt (4 * r * D + 4 * r ^ 2 * ε * (1 + ε)))) +
        ENNReal.ofReal (16 * r * (2 + ε) * ρ) := by
  let S := {y : M | riemannianEDist I o y < ENNReal.ofReal r}
  let A := Metric.ball x₀ ρ
  let B := Metric.ball p₀ ρ
  let C := Metric.ball z₀ ρ
  let D := κ + 4 * ρ + 2 * ν
  let P := fun a b : M => dist a b ^ 2 - (f b - f a) ^ 2
  have hx₀ : x₀ ∈ S := hAsub (Metric.mem_ball_self hρ)
  have hp₀ : p₀ ∈ S := hBsub (Metric.mem_ball_self hρ)
  have hz₀ : z₀ ∈ S := hCsub (Metric.mem_ball_self hρ)
  have hDR (a b : M) : (riemannianEDist I a b).toReal = dist a b := by
    rw [← IsRiemannianManifold.out (I := I), edist_dist,
      ENNReal.toReal_ofReal dist_nonneg]
  have hnear {a a' : M} (ha : a' ∈ Metric.ball a ρ) : dist a a' ≤ ρ := by
    exact (by simpa only [Metric.mem_ball, dist_comm] using ha : dist a a' < ρ).le
  have hsep (p : M) (hp : p ∈ B) (z : M) (hz : z ∈ C) :
      (riemannianEDist I p z).toReal - (f z - f p) ≤ D := by
    have ht := Metric.scalar_separation_defect_le_of_lipschitzOnWith
      (f := f) hb hp₀ hz₀ (hBsub hp) (hCsub hz)
    have hpρ := hnear hp
    have hzρ := hnear hz
    have hfp := hclose p (hBsub hp)
    have hfz := hclose z (hCsub hz)
    rw [hDR]
    simp only [NNReal.coe_one] at ht
    dsimp only [D]
    linarith
  have hBall (a : M) : MeasurableSet (Metric.ball a ρ) := by
    have hm : MeasurableSet {y : M | riemannianEDist I a y < ENNReal.ofReal ρ} :=
      (isOpen_lt ((continuous_riemannianEDist_to (I := I) a).congr
        (fun _ => riemannianEDist_comm)) continuous_const).measurableSet
    convert hm using 1
    ext y
    change dist y a < ρ ↔ riemannianEDist I a y < ENNReal.ofReal ρ
    rw [← IsRiemannianManifold.out (I := I), edist_comm, edist_lt_ofReal]
  obtain ⟨x, hx, p, hp, z, hz, hselected⟩ :=
    exists_minJoin_triple_with_pythagorean_error_bound g hEnorm hn o hq hr
      (A := A) (B := B) (C := C) (hBall x₀) (hBall p₀) (hBall z₀)
      hAsub hBsub hCsub hRic hU hballU hf hε (show 0 ≤ D by dsimp [D]; positivity)
      hgrad hsep hsmall
  simp only [hDR] at hselected
  have hLip : LipschitzOnWith ⟨Real.sqrt (1 + ε), Real.sqrt_nonneg _⟩ f S :=
    lipschitzOn_scalar_of_buffered_gradient_bound g hEnorm o hr hU
      (fun y hy => hballU (hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith)))) hf hgrad
  have hdist {a b : M} (ha : a ∈ S) (hb : b ∈ S) : dist a b ≤ 2 * r := by
    have hrad {y : M} (hy : y ∈ S) : dist o y ≤ r := by
      change riemannianEDist I o y < ENNReal.ofReal r at hy
      rw [← IsRiemannianManifold.out (I := I), edist_dist,
        ENNReal.ofReal_lt_ofReal_iff hr] at hy
      exact hy.le
    have ht := dist_triangle a o b
    have ha' := hrad ha
    have hb' := hrad hb
    rw [dist_comm a o] at ht
    linarith
  have hPair {a b a' b' : M} (ha : a ∈ S) (hb : b ∈ S)
      (ha' : a' ∈ S) (hb' : b' ∈ S) (haa' : dist a a' ≤ ρ) (hbb' : dist b b' ≤ ρ) :
      |P a b - P a' b'| ≤ 8 * r * (2 + ε) * ρ := by
    have ht := Metric.abs_pythagorean_discrepancy_sub_le_of_lipschitzOnWith hLip ha hb ha' hb'
    change |P a b - P a' b'| ≤ (1 + Real.sqrt (1 + ε) ^ 2) *
      (dist a b + dist a' b') * (dist a a' + dist b b') at ht
    rw [Real.sq_sqrt (by linarith : 0 ≤ 1 + ε)] at ht
    have hsum : dist a b + dist a' b' ≤ 4 * r := by
      have h₁ := hdist ha hb
      have h₂ := hdist ha' hb'
      linarith
    have hdelta : dist a a' + dist b b' ≤ 2 * ρ := by linarith
    calc
      _ ≤ (1 + (1 + ε)) * (dist a b + dist a' b') * (dist a a' + dist b b') := ht
      _ = (2 + ε) * (dist a b + dist a' b') * (dist a a' + dist b b') := by ring
      _ ≤ ((2 + ε) * (4 * r)) * (2 * ρ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsum (by linarith)) hdelta
          (by positivity) (by positivity)
      _ = _ := by ring
  have hzerr := hPair hx₀ hz₀ (hAsub hx) (hCsub hz) (hnear hx) (hnear hz)
  have hperr := hPair hx₀ hp₀ (hAsub hx) (hBsub hp) (hnear hx) (hnear hp)
  have htransfer : |(P x₀ z₀ - P x₀ p₀) - (P x z - P x p)| ≤
      16 * r * (2 + ε) * ρ := by
    calc
      _ = |(P x₀ z₀ - P x z) + -(P x₀ p₀ - P x p)| := by congr 1; ring
      _ ≤ |P x₀ z₀ - P x z| + |-(P x₀ p₀ - P x p)| := abs_add_le _ _
      _ ≤ 8 * r * (2 + ε) * ρ + 8 * r * (2 + ε) * ρ := by
        rw [abs_neg]
        exact add_le_add hzerr hperr
      _ = _ := by ring
  have htransferE : ‖(P x₀ z₀ - P x₀ p₀) - (P x z - P x p)‖ₑ ≤
      ENNReal.ofReal (16 * r * (2 + ε) * ρ) := by
    rw [← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal htransfer
  calc
    _ = ‖(P x z - P x p) + ((P x₀ z₀ - P x₀ p₀) - (P x z - P x p))‖ₑ := by
      congr 1
      dsimp only [P]
      ring
    _ ≤ ‖P x z - P x p‖ₑ + ‖(P x₀ z₀ - P x₀ p₀) - (P x z - P x p)‖ₑ :=
      enorm_add_le _ _
    _ ≤ _ := add_le_add hselected htransferE
end DifferentialGeometry
