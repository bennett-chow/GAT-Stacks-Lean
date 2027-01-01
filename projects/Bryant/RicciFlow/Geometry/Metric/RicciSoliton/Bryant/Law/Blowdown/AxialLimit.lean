/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.AxialInvariance
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.RadialDerivative
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.TimeLimit

/-! # Translation invariance of a soliton blow-down limit

Law's rescaled drift identity forces the limiting derivative along the axis to
vanish. The convergence is tested on fixed tangent slots. The rescaled drift
direction itself may vary with the approximating soliton geometry.
-/

noncomputable section
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
namespace BryantLaw
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
local notation "Metric" => SmoothRiemannianMetric I M
local notation "Two" => Tensor0SField (I := I) (M := M) (n := ∞) 2

theorem roughCurvatureHeat_eq_value (g : Metric) (A : Two) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) (u v : TangentSpace I x) :
    roughCurvatureHeat g A e u v = roughCurvatureValue g A x u v := by
  rw [roughCurvatureHeat, ← lichnerowiczValue_eq_frame g A x e he]
  unfold lichnerowiczValue roughCurvatureValue
  ring

omit [I.Boundaryless] in
/-- Convergence of the rough Laplacian plus the Riemann action in a fixed basis. -/
theorem SpatialJetConvergence.roughCurvature {α : Type*} {L : Filter α} {g : α → Metric}
    {G : Metric} {A : α → Two} {U : Two} {x : M} (h : SpatialJetConvergence L g G A U x)
    (u v : TangentSpace I x) :
    Tendsto (fun i => roughCurvatureValue (g i) (A i) x u v) L
      (𝓝 (roughCurvatureValue G U x u v)) := by
  classical
  let b := Module.finBasis ℝ (TangentSpace I x)
  have hg (i j) := h.metric (b i) (b j)
  have hZ (i j) := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (gram_inverse_tendsto b hg) i) j
  have hf (m : Metric) (B : Two) :=
    roughCurvatureValue_in_basis m B x b _ (basisGram_inverse m b) u v
  simp_rw [hf]
  apply Tendsto.add
  · exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (hZ i j).mul (h.second (b i) (b j) u v)
  · apply tendsto_const_nhds.mul
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ =>
      (((hZ i k).mul (hZ j l)).mul (h.curvature u (b i) (b j) v)).mul (h.tensor (b k) (b l))

omit [I.Boundaryless] in
/-- First covariant derivatives tested against a converging vector converge
whenever their components converge on fixed tangent vectors. -/
theorem covStep_tendsto_moving_vector {α : Type*} {L : Filter α} {g : α → Metric}
    {G : Metric} {A : α → Two} {U : Two} {x : M} {Z : α → TangentSpace I x}
    {z : TangentSpace I x} (hZ : Tendsto Z L (𝓝 z)) (v : Fin 2 → TangentSpace I x)
    (hD : ∀ w : TangentSpace I x, Tendsto (fun i => covStep (g i) 2 (A i) x (Fin.cons w v)) L
      (𝓝 (covStep G 2 U x (Fin.cons w v)))) :
    Tendsto (fun i => covStep (g i) 2 (A i) x (Fin.cons (Z i) v)) L
      (𝓝 (covStep G 2 U x (Fin.cons z v))) := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  have hf (K : Tensor0SSpace 3 I x) (w : TangentSpace I x) :
      K (Fin.cons w v) = ∑ j, b.repr w j * K (Fin.cons (b j) v) := by
    let F := K.toMultilinearMap.toLinearMap (Fin.cons 0 v) 0
    have hF (l : TangentSpace I x) : F l = K (Fin.cons l v) := by
      apply congrArg K
      funext a
      refine Fin.cases ?_ (fun i => ?_) a <;> simp
    rw [← hF]
    conv_lhs => rw [← b.sum_repr w, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, smul_eq_mul, hF]
  rw [hf (covStep G 2 U x) z]
  have he (i : α) := hf (covStep (g i) 2 (A i) x) (Z i)
  simp_rw [he]
  apply tendsto_finsetSum
  intro j _
  have hc : Continuous (b.coord j) := (b.coord j).continuous_of_finiteDimensional
  exact (hc.continuousAt.tendsto.comp hZ).mul (hD (b j))

omit [I.Boundaryless] in
/-- The normalized soliton drift direction has zero covariant derivative in
the spatial limit. The scale and drift identity need only hold eventually. -/
theorem covStep_zero_of_rescaled_drift {α : Type*} {L : Filter α} [NeBot L] {g : α → Metric}
    {G : Metric} {A : α → Two} {U : Two} {x : M} {r : α → ℝ} {Z : α → TangentSpace I x}
    {z : TangentSpace I x} (hr : Tendsto r L atTop) (hZ : Tendsto Z L (𝓝 z))
    (hj : SpatialJetConvergence L g G A U x) (u v : TangentSpace I x)
    (hD : ∀ w : TangentSpace I x, Tendsto
      (fun i => covStep (g i) 2 (A i) x (Fin.cons w (vec2 (I := I) u v))) L
      (𝓝 (covStep G 2 U x (Fin.cons w (vec2 (I := I) u v)))))
    (he : ∀ᶠ i in L, covStep (g i) 2 (A i) x (Fin.cons (Z i) (vec2 (I := I) u v)) =
      (Real.sqrt (r i))⁻¹ * roughCurvatureValue (g i) (A i) x u v) :
    covStep G 2 U x (Fin.cons z (vec2 (I := I) u v)) = 0 := by
  have h₀ := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hr)).mul
    (hj.roughCurvature u v)
  rw [zero_mul] at h₀
  exact tendsto_nhds_unique_of_eventuallyEq (covStep_tendsto_moving_vector hZ _ hD) h₀ he

local notation "P" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
local notation "Cyl" => RoundLink × ℝ
local notation "PField" => Tensor0SField (I := P) (M := Cyl) (n := ∞)

/-- Law's blow-down tensor is invariant under axial translation whenever the
drift tends to a nonzero multiple of the cylinder axis. The scalar multiple
may have either sign and may depend on the spatial point. -/
theorem axiallyInvariant_of_rescaled_drift {α : Type*} (L : Filter α) [NeBot L]
    (g : α → SmoothRiemannianMetric P Cyl) (G : SmoothRiemannianMetric (𝓡 3) RoundLink)
    (A : α → PField 2) (U : PField 2) (r : α → ℝ) (hr : Tendsto r L atTop)
    (Z : α → (x : Cyl) → TangentSpace P x) (σ : Cyl → ℝ) (hσ : ∀ x, σ x ≠ 0)
    (hZ : ∀ x, Tendsto (fun i => Z i x) L (𝓝 (σ x • cylinderAxis x)))
    (hj : ∀ x, SpatialJetConvergence L g (cylinderMetric G) A U x)
    (hD : ∀ x w u v, Tendsto
      (fun i => covStep (g i) 2 (A i) x (Fin.cons w (vec2 (I := P) u v))) L
      (𝓝 (covStep (cylinderMetric G) 2 U x (Fin.cons w (vec2 (I := P) u v)))))
    (he : ∀ x u v, ∀ᶠ i in L, covStep (g i) 2 (A i) x (Fin.cons (Z i x) (vec2 (I := P) u v)) =
      (Real.sqrt (r i))⁻¹ * roughCurvatureValue (g i) (A i) x u v) :
    AxiallyInvariant U := by
  apply axiallyInvariant_of_cov_axis_zero G U
  intro x q
  have h := covStep_zero_of_rescaled_drift hr (hZ x) (hj x) (q 0) (q 1)
    (fun w => hD x w (q 0) (q 1)) (he x (q 0) (q 1))
  have heq : vec2 (I := P) (q 0) (q 1) = q := by
    funext i
    fin_cases i <;> rfl
  rw [heq, ← tensor0S_curry_apply_cons, map_smul] at h
  change σ x * (tensor0SCurry 2 x (covStep (cylinderMetric G) 2 U x) (cylinderAxis x) q) = 0 at h
  exact (mul_eq_zero.mp h).resolve_left (hσ x)

end BryantLaw
