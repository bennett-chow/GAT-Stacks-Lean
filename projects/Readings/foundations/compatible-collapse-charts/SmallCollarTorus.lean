/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Comparison.SliceParallelTransport
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction.Endpoint
import DifferentialGeometry.Geometry.Geodesic.Ray
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # The height differential on a small collar torus

Use the actual smooth metric, its Hessian, and its parallel transport. The
gradient of a height function on a compact connected boundaryless manifold
is small on every unit tangent when its intrinsic diameter is small and its
Hessian is bounded. A radial vector on which height increases at speed one
therefore cannot be tangent to the torus.
-/

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Topology

namespace RicciFlow.Geometrization.SmallCollarTorus

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The Hessian bounds the change of the directional differential along a
unit-speed segment. The final unit vector is pulled back using parallel transport. -/
-- BEGIN READER height_differential_along_segment
theorem height_differential_along_segment
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) {L C : ℝ} (hL : 0 < L)
    (hcrit : gradFun g f (γ 0) = 0)
    (hspeed : ∀ t ∈ Icc 0 L, g.inner (γ t) (curveVelocity γ t) (curveVelocity γ t) = 1)
    (hHess : ∀ x (u v : TangentSpace I x),
      g.inner x u u = 1 → g.inner x v v = 1 → |hessFun g f x u v| ≤ C)
    (w : TangentSpace I (γ L)) (hw : g.inner (γ L) w w = 1) :
    |g.inner (γ L) (gradFun g f (γ L)) w| ≤ C * L := by
  have hγ₂ := hγ.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)
  let P := parallelTransportLinearEquivOnIcc g γ hγ₂ hL
  let v := P.symm w
  let V := parallelTransportSectionOnIcc g γ hγ₂ hL v
  have hstart : V 0 = v := parallelTransportSectionOnIcc_initial g γ hγ₂ hL v
  have hend : V L = w := P.apply_symm_apply w
  have hva : g.inner (γ 0) v v = 1 := by
    rw [← parallelTransportLinearEquivOnIcc_inner g γ hγ₂ hL v v]
    change g.inner (γ L) (V L) (V L) = 1
    rwa [hend]
  have hdiff := fun t (ht : t ∈ Icc 0 L) =>
    parallelTransportSectionOnIcc_differentiableAt g γ hγ₂ hL v ht
  have hpar := fun t (ht : t ∈ Icc 0 L) =>
    parallelTransportSectionOnIcc_covDerivAlong g γ hγ₂ hL v ht
  have hinner := parallel_transport_preserves_inner_product g γ le_rfl hγ₂ V V
    hdiff hdiff hpar hpar
  have hunit (t) (ht : t ∈ Icc 0 L) : g.inner (γ t) (V t) (V t) = 1 := by
    rw [hinner t ht, hstart, hva]
  have hd (t) (ht : t ∈ Icc 0 L) :=
    hasDerivAt_inner_gradFun_of_parallel g hf hγ V (hdiff t ht) (hpar t ht)
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t (ht : t ∈ Icc 0 L) => (hd t ht).hasDerivWithinAt)
    (fun t ht => by
      rw [Real.norm_eq_abs]
      exact hHess (γ t) _ _ (hspeed t (Ico_subset_Icc_self ht))
        (hunit t (Ico_subset_Icc_self ht)))
    L (show L ∈ Icc 0 L from ⟨hL.le, le_rfl⟩)
  change ‖g.inner (γ L) (gradFun g f (γ L)) (V L) -
    g.inner (γ 0) (gradFun g f (γ 0)) (V 0)‖ ≤ C * (L - 0) at h
  rw [hcrit, hend] at h
  simpa [Real.norm_eq_abs] using h
-- END READER height_differential_along_segment

/-- A Hessian and an intrinsic diameter bound control the differential at
every point, with a genuine critical point and minimizing geodesic supplied. -/
-- BEGIN READER height_differential_of_diameter
theorem height_differential_of_diameter [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [ConnectedSpace M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hdiam : ∀ x y : M, (riemannianEDistOf g x y).toReal ≤ D)
    (hHess : ∀ x (u v : TangentSpace I x),
      g.inner x u u = 1 → g.inner x v v = 1 → |hessFun g f x u v| ≤ C)
    (x : M) (v : TangentSpace I x) (hv : g.inner x v v = 1) :
    |g.inner x (gradFun g f x) v| ≤ C * D := by
  obtain ⟨p, _, hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set M).Nonempty)
    hf.continuous.continuousOn
  have hcrit : gradFun g f p = 0 :=
    gradientFun_eq_zero_of_isLocalMin g (Eventually.of_forall fun y => hmin (mem_univ y))
      (hf.contMDiffAt.mdifferentiableAt (by simp))
  by_cases heq : p = x
  · subst x
    rw [hcrit]
    simpa using mul_nonneg hC hD
  let L := (riemannianEDistOf g p x).toReal
  obtain ⟨γ, hp, hx, hγ, _, hunit, _⟩ :=
    exists_unitSpeed_minimizing_geodesic_of_complete g (RiemannianMetricComplete.of_compact g)
      p x heq
  have hx' : γ L = x := hx
  have hL : 0 < L := by
    refine lt_of_le_of_ne ENNReal.toReal_nonneg ?_
    intro h
    rw [← h, hp] at hx'
    exact heq hx'
  have hstart : gradFun g f (γ 0) = 0 := hp ▸ hcrit
  have hbound := height_differential_along_segment g hf hγ hL hstart
    (fun t _ => hunit t) hHess
  rw [hx'] at hbound
  exact (hbound v hv).trans (mul_le_mul_of_nonneg_left (hdiam p x) hC)
-- END READER height_differential_of_diameter

/-- A smooth periodic height with a fixed slope on shrinking flat tori. Its
second derivative grows exactly like the inverse side length. -/
-- BEGIN READER periodic_height_without_uniform_hessian
theorem periodic_height_without_uniform_hessian {r : ℝ} (hr : 0 < r) :
    let k := 2 * Real.pi / r
    let height := fun x : ℝ => Real.sin (k * x) / k
    Function.Periodic height r ∧
      HasDerivAt height 1 0 ∧
      HasDerivAt (deriv height) (-k) (r / 4) := by
  dsimp only
  let k := 2 * Real.pi / r
  have hk : k ≠ 0 := (div_pos (mul_pos (by norm_num) Real.pi_pos) hr).ne'
  have hkr : k * r = 2 * Real.pi := by dsimp [k]; field_simp
  have hquarter : k * (r / 4) = Real.pi / 2 := by rw [mul_div_assoc', hkr]; ring
  have dh (x : ℝ) :
      HasDerivAt (fun y : ℝ => Real.sin (k * y) / k) (Real.cos (k * x)) x := by
    convert (((Real.hasDerivAt_sin _).comp x ((hasDerivAt_id x).const_mul k)).div_const k) using 1
    · rfl
    · simp [hk]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    change Real.sin (k * (x + r)) / k = Real.sin (k * x) / k
    rw [mul_add, hkr, Real.sin_add_two_pi]
  · simpa using dh 0
  · change HasDerivAt (deriv (fun y : ℝ => Real.sin (k * y) / k)) (-k) (r / 4)
    rw [show deriv (fun y : ℝ => Real.sin (k * y) / k) = fun y => Real.cos (k * y) from
      funext fun y => (dh y).deriv]
    convert (Real.hasDerivAt_cos _).comp (r / 4) ((hasDerivAt_id _).const_mul k) using 1
    · rfl
    · simp [hquarter]
-- END READER periodic_height_without_uniform_hessian

end RicciFlow.Geometrization.SmallCollarTorus

#print axioms RicciFlow.Geometrization.SmallCollarTorus.height_differential_along_segment
#print axioms RicciFlow.Geometrization.SmallCollarTorus.height_differential_of_diameter
#print axioms RicciFlow.Geometrization.SmallCollarTorus.periodic_height_without_uniform_hessian
