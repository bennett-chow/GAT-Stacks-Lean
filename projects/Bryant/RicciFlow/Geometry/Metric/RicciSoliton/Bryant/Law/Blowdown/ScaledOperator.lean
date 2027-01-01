/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/


import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.PullbackOperator
import DifferentialGeometry.Geometry.Metric.Tensor.Scaling
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.LocalAllOrdersScaled

/-! # Constant metric and tensor rescaling of the Lichnerowicz Laplacian

When the metric is multiplied by `c`, the two curvature contractions and the
rough Laplacian all scale by `c⁻¹`. The basis on the right is renormalized
for the original metric, and the tensor can be multiplied by any real number.
-/

noncomputable section
open Bundle Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
namespace BryantLaw
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
local notation "Two" => Tensor0SField (I := I) (M := M) (n := ∞) 2

/-- Multiplying a frame for `c g` by `√c` yields the corresponding frame for `g`. -/
def unscaledFrame {ι : Type*} {x : M} (b : Module.Basis ι ℝ (TangentSpace I x))
    (c : ℝ) (hc : 0 < c) : Module.Basis ι ℝ (TangentSpace I x) :=
  b.unitsSMul (fun _ => Units.mk0 (Real.sqrt c) (Real.sqrt_pos.mpr hc).ne')

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] in
theorem unscaledFrame_apply {ι : Type*} {x : M} (b : Module.Basis ι ℝ (TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (i) : unscaledFrame b c hc i = Real.sqrt c • b i :=
  Module.Basis.unitsSMul_apply i

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
theorem orthonormal_unscaledFrame {ι : Type*} [DecidableEq ι] (g : SmoothRiemannianMetric I M)
    {c : ℝ} (hc : 0 < c) {x : M} (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, (scaleMetric c hc g).inner x (b i) (b j) = if i = j then 1 else 0)
    (i j : ι) : g.inner x (unscaledFrame b c hc i) (unscaledFrame b c hc j) =
      if i = j then 1 else 0 := by
  rw [unscaledFrame_apply, unscaledFrame_apply]
  have h := hb i j
  change c * g.inner x (b i) (b j) = _ at h
  rw [← h, map_smul]
  rw [(g.inner x).map_smul]
  change Real.sqrt c * (Real.sqrt c * g.inner x (b i) (b j)) = _
  rw [← mul_assoc, Real.mul_self_sqrt hc.le]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
theorem tensor02_eval_smul {x : M} (A : Tensor0SSpace 2 I x)
    (c d : ℝ) (v w : TangentSpace I x) :
    A (vec2 (I := I) (c • v) (d • w)) = (c * d) * A (vec2 (I := I) v w) := by
  let u : Fin 2 → ℝ := ![c, d]
  have he : vec2 (I := I) (c • v) (d • w) = fun j => u j • vec2 (I := I) v w j := by
    funext j
    fin_cases j <;> rfl
  rw [he, A.map_smul_univ]
  simp [u, Fin.prod_univ_two, smul_eq_mul]

omit [I.Boundaryless] [T2Space M] in
private theorem rm04_middle_smul (g : SmoothRiemannianMetric I M) (x : M) (c : ℝ)
    (u v w z : TangentSpace I x) :
    metricRm04StandardAt g x u (c • v) (c • w) z = (c * c) * metricRm04StandardAt g x u v w z := by
  let a : Fin 4 → ℝ := ![1, c, c, 1]
  let V := vec4 (I := I) u v w z
  have he : vec4 (I := I) u (c • v) (c • w) z = fun j => a j • V j := by
    funext j
    fin_cases j <;> simp [a,V,vec4]
  rw [metricRm04StandardAt_apply, he, (metricRm04At g x).map_smul_univ]
  change ((∏ j, a j) * metricRm04At g x V) = _
  rw [Fin.prod_univ_four]
  simp [a, V]

omit [I.Boundaryless] in
/-- Rescaling for the genuine rough Laplacian in every tensor rank. -/
theorem scaled_rough_laplacian {k : ℕ} (g : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c)
    (d : ℝ) (A : Tensor0SField (I := I) (M := M) (n := ∞) k) (x : M)
    (v : Fin k → TangentSpace I x) :
    weightedRoughLaplacian0S (scaleMetric c hc g) 0 (d • A) x v =
      c⁻¹ * d * weightedRoughLaplacian0S g 0 A x v := by
  obtain ⟨b,hb⟩ := Tensor0SBundle.exists_orthonormal_basis g x
  rw [zero_drift_roughLaplacian, zero_drift_roughLaplacian]
  change roughLap0STensor (scaleMetric c hc g) (iterCov (scaleMetric c hc g) k (d • A) 2 x) v =
    c⁻¹ * d * roughLap0STensor g (iterCov g k A 2 x) v
  rw [Tensor.iterCov_scaleMetric, Tensor.iterCov_smul, roughLap0STensor_apply,
    metricTraceFirstTwo0SAt, metricTracePair0SAt_scaleMetric]
  rw [show metricTracePair0SAt g (freezeFirstTwo0S (((d • iterCov g k A 2) x)) v) =
    roughLap0STensor g ((d • iterCov g k A 2) x) v from (roughLap0STensor_apply ..).symm]
  rw [rough_tensor_trace_in_basis g b hb, rough_tensor_trace_in_basis g b hb, Finset.mul_sum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc]
  rfl

/-- Parabolic scaling of the complete Lichnerowicz operator. -/
theorem scaled_frameLichnerowicz (g : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c)
    (d : ℝ) (A : Two) (x : M) {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ (TangentSpace I x))
    (v w : TangentSpace I x) :
    frameLichnerowicz (scaleMetric c hc g) (d • A) b v w =
      c⁻¹ * d * frameLichnerowicz g A (unscaledFrame b c hc) v w := by
  let R (i j : ι) := metricRm04StandardAt g x v (b i) (b j) w
  let H (i j : ι) := A x (vec2 (I := I) (b i) (b j))
  have h₁ : A x (vec2 (I := I) (c⁻¹ • ricciSharp g x v) w) =
      c⁻¹ * A x (vec2 (I := I) (ricciSharp g x v) w) := by
    simpa only [one_smul,mul_one] using tensor02_eval_smul (A x) c⁻¹ 1 (ricciSharp g x v) w
  have h₂ : A x (vec2 (I := I) v (c⁻¹ • ricciSharp g x w)) =
      c⁻¹ * A x (vec2 (I := I) v (ricciSharp g x w)) := by
    simpa only [one_smul,one_mul] using tensor02_eval_smul (A x) 1 c⁻¹ v (ricciSharp g x w)
  have hr (i j) : metricRm04StandardAt g x v (unscaledFrame b c hc i) (unscaledFrame b c hc j) w =
      c * R i j := by
    rw [unscaledFrame_apply, unscaledFrame_apply, rm04_middle_smul, Real.mul_self_sqrt hc.le]
  have hh (i j) : A x (vec2 (I := I) (unscaledFrame b c hc i) (unscaledFrame b c hc j)) =
      c * H i j := by
    rw [unscaledFrame_apply, unscaledFrame_apply, tensor02_eval_smul, Real.mul_self_sqrt hc.le]
  unfold frameLichnerowicz
  rw [scaled_rough_laplacian, ricciSharp_scaleMetric]
  simp only [metricRm04StandardAt_scaleMetric, hr, hh]
  change c⁻¹ * d * _ + 2 * (∑ i, ∑ j, c * R i j * (d * H i j)) -
      d * A x (vec2 (I := I) (c⁻¹ • ricciSharp g x v) w) -
      d * A x (vec2 (I := I) v (c⁻¹ • ricciSharp g x w)) =
    c⁻¹ * d * (_ + 2 * (∑ i, ∑ j, c * R i j * (c * H i j)) - _ - _)
  rw [h₁,h₂]
  simp only [show ∀ i j, c * R i j * (d * H i j) = (c*d) * (R i j * H i j) by intros; ring,
    show ∀ i j, c * R i j * (c * H i j) = (c*c) * (R i j * H i j) by intros; ring,
    ← Finset.mul_sum]
  field_simp [hc.ne']

end BryantLaw
