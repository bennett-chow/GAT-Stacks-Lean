/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.HessianTripleSelection
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.HessianPythagoreanCombinedError

/-! Quantitative Pythagorean comparison on selected actual endpoint triples. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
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

/-- A small actual Hessian mass, a squared-gradient bound and nearly maximal
scalar separation select actual endpoints with a quantitative Pythagorean
comparison. No product map or selected comparison geodesic is a hypothesis. -/
theorem exists_minJoin_triple_with_pythagorean_error_bound
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    {A B C U : Set M} (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hAsub : A ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hBsub : B ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hCsub : C ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hRic : ricciBoundedBelowOn g
      {y : M | riemannianEDist I o y < ENNReal.ofReal (9 * r)}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (hU : IsOpen U)
    (hballU : {y : M | riemannianEDist I o y < ENNReal.ofReal (9 * r)} ⊆ U)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) {η : ℝ≥0∞}
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hgrad : ∀ y ∈ {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)},
      g.inner y (gradFun g f y) (gradFun g f y) ≤ 1 + ε)
    (hsep : ∀ p ∈ B, ∀ z ∈ C, (riemannianEDist I p z).toReal - (f z - f p) ≤ δ)
    (hsmall :
      let μ := riemannianVolumeMeasure I M g
      let D := {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)}
      let K := fun R : ℝ => ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * R))) * ENNReal.ofReal (2 * R)
      K r * (μ B + μ C) *
        (μ A * ENNReal.ofReal (2 * r) + ENNReal.ofReal (6 * r) * K (3 * r) * (μ A + μ D)) *
          (∫⁻ z in {y : M | riemannianEDist I o y < ENNReal.ofReal (9 * r)},
            ENNReal.ofReal (Real.sqrt (normSq0S g z 2 (hessTensorAt g f z))) ∂μ) <
            η * (μ A * (μ B * μ C))) :
    ∃ x ∈ A, ∃ p ∈ B, ∃ z ∈ C,
      ‖((riemannianEDist I x z).toReal ^ 2 - (f z - f x) ^ 2) -
          ((riemannianEDist I x p).toReal ^ 2 - (f p - f x) ^ 2)‖ₑ ≤
        2 * (ENNReal.ofReal (Real.sqrt (1 + ε)) * max 1 (ENNReal.ofReal (2 * r)) * η +
          ENNReal.ofReal (4 * r) *
            ENNReal.ofReal (Real.sqrt (4 * r * δ + 4 * r ^ 2 * ε * (1 + ε)))) := by
  obtain ⟨x, hx, p, hp, z, hz, hgood⟩ := exists_minJoin_triple_with_small_hessian_errors
    g hEnorm hn o hq hr hA hB hC hAsub hBsub hCsub hRic hU hballU hf hsmall
  let σ := minJoin g hEnorm p z
  let α := f z - f p
  let L := (riemannianEDist I p z).toReal
  let Hseg := fun y z => riemannianEDist I y z ^ 2 * ∫⁻ t in Icc (0 : ℝ) 1,
    ENNReal.ofReal (Real.sqrt (normSq0S g (minJoin g hEnorm y z t) 2
      (hessTensorAt g f (minJoin g hEnorm y z t))))
  let J := Hseg p z + riemannianEDist I p z * ∫⁻ t in Icc (0 : ℝ) 1, Hseg x (σ t)
  change J < η at hgood
  have hσ3 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      riemannianEDist I o (σ t) < ENNReal.ofReal (3 * r) :=
    minJoin_mem_ball_three_mul g hEnorm o hr (hBsub hp) (hCsub hz) ht
  have hσU : MapsTo σ (Icc (0 : ℝ) 1) U := fun t ht =>
    hballU ((hσ3 t ht).trans_le (ENNReal.ofReal_le_ofReal (by linarith)))
  have hx3 : riemannianEDist I o x < ENNReal.ofReal (3 * r) :=
    (hAsub hx).trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  have hpath (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      MapsTo (minJoin g hEnorm x (σ t)) (Icc (0 : ℝ) 1) U := by
    intro s hs
    apply hballU
    have hb := minJoin_mem_ball_three_mul g hEnorm o (show 0 < 3 * r by positivity)
      hx3 (hσ3 t ht) hs
    change riemannianEDist I o (minJoin g hEnorm x (σ t) s) < ENNReal.ofReal (9 * r)
    simpa only [show (3 : ℝ) * (3 * r) = 9 * r by ring] using hb
  have hdist (a b : M)
      (ha : riemannianEDist I o a < ENNReal.ofReal r)
      (hb : riemannianEDist I o b < ENNReal.ofReal r) :
      riemannianEDist I a b ≤ ENNReal.ofReal (2 * r) := by
    calc
      _ ≤ riemannianEDist I a o + riemannianEDist I o b := riemannianEDist_triangle
      _ ≤ ENNReal.ofReal r + ENNReal.ofReal r :=
        add_le_add (by rw [riemannianEDist_comm]; exact ha.le) hb.le
      _ = _ := by rw [← ENNReal.ofReal_add hr.le hr.le]; congr 1; ring
  have hE := hdist p z (hBsub hp) (hCsub hz)
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hL : L ≤ 2 * r := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * r)] using hh
  have hLd : L = dist p z := by
    dsimp only [L]
    rw [← IsRiemannianManifold.out (I := I), edist_dist,
      ENNReal.toReal_ofReal dist_nonneg]
  have hxp : dist x p ≤ 2 * r := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hdist x p (hAsub hx) (hBsub hp))
    rw [← IsRiemannianManifold.out (I := I), edist_dist,
      ENNReal.toReal_ofReal dist_nonneg,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * r)] at hh
    exact hh
  have hR : dist x p + dist p z ≤ 4 * r := by rw [← hLd]; linarith
  have hgradσ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      g.inner (σ t) (gradFun g f (σ t)) (gradFun g f (σ t)) ≤ 1 + ε :=
    hgrad _ (hσ3 t ht)
  have hαE : ENNReal.ofReal |α| ≤
      ENNReal.ofReal (Real.sqrt (1 + ε)) * riemannianEDist I p z := by
    have ha := enorm_sub_le_lintegral_gradient_minJoin g hEnorm p z
      (fun t ht => (hf.contMDiffAt (hU.mem_nhds (hσU ht))).of_le (by simp))
    have hI : (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt
        (g.inner (σ t) (gradFun g f (σ t)) (gradFun g f (σ t))))) ≤
          ENNReal.ofReal (Real.sqrt (1 + ε)) := by
      calc
        _ ≤ ∫⁻ _t in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt (1 + ε)) := by
          apply setLIntegral_mono' measurableSet_Icc
          intro t ht
          exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hgradσ t ht))
        _ = _ := by simp
    have hh := ha.trans (mul_le_mul' le_rfl hI)
    simpa only [α, ← ofReal_norm, Real.norm_eq_abs, mul_comm] using hh
  have hα : |α| ≤ Real.sqrt (1 + ε) * L := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.sqrt_nonneg _) hL0)).mp
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ENNReal.ofReal_toReal (riemannianEDist_ne_top (I := I) p z)]
    exact hαE
  have hαsq : α ^ 2 ≤ (1 + ε) * L ^ 2 := by
    have hh := mul_self_le_mul_self (abs_nonneg α) hα
    simpa only [← pow_two, sq_abs, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 + ε)] using hh
  have hgap : L ^ 2 - α ^ 2 ≤ 2 * L * δ := by
    have hh := mul_le_mul_of_nonneg_left (hsep p hp z hz)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hL0)
    change 2 * L * (L - α) ≤ 2 * L * δ at hh
    nlinarith [sq_nonneg (L - α)]
  have hQ : L ^ 2 - α ^ 2 + ε * α ^ 2 ≤ 4 * r * δ + 4 * r ^ 2 * ε * (1 + ε) := by
    have he := mul_le_mul_of_nonneg_left hαsq hε
    have hd := mul_le_mul_of_nonneg_right hL (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hδ)
    have hs := mul_le_mul_of_nonneg_left (mul_self_le_mul_self hL0 hL)
      (mul_nonneg hε (by linarith : 0 ≤ 1 + ε))
    nlinarith
  have hb := enorm_pythagorean_discrepancy_increment_le_combined_hessian_error
    g hEnorm hU hf x p z hpath hgradσ
  change _ ≤ 2 * (ENNReal.ofReal (Real.sqrt (1 + ε)) *
    max 1 (riemannianEDist I p z) * J + ENNReal.ofReal (dist x p + dist p z) *
      ENNReal.ofReal (Real.sqrt (L ^ 2 - α ^ 2 + ε * α ^ 2))) at hb
  refine ⟨x, hx, p, hp, z, hz, hb.trans ?_⟩
  apply mul_le_mul' le_rfl
  exact add_le_add
    (mul_le_mul' (mul_le_mul' le_rfl (max_le_max le_rfl hE)) hgood.le)
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hR) (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hQ)))
end DifferentialGeometry
