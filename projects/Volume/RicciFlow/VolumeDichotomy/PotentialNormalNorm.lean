/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.PotentialNormal
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
import DifferentialGeometry.Geometry.Connection.Coordinates.CovariantDerivativeRealization

/-! # Full norm decay of the potential normal derivative

Metric compatibility makes its radial component zero. Parseval then converts
finitely many genuine horizontal component limits to the full metric norm limit.
-/
noncomputable section
open Bundle Manifold Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy

section Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [T2Space M] in
/-- The radial component of the derivative of the actual unit potential normal vanishes. -/
theorem potentialUnitNormal_derivative_radial_eq_zero
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M)
    (hpos : 0 < normGradSqFun g f x) (v : TangentSpace I x) :
    g.inner x ((LeviCivita g).toFun (potentialUnitNormal g f) x v)
      (potentialUnitNormal g f x) = 0 := by
  have hN := (potentialUnitNormal_contMDiffAt g hf x hpos).mdifferentiableAt (by simp)
  have hc := IsMetricCompatible.mvfderiv_inner
    (leviCivitaConnectionOfMetric_isMetricCompatible g) v hN hN
  have he : (fun y => g.inner y (potentialUnitNormal g f y)
      (potentialUnitNormal g f y)) =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
    have hcont := (normGradSqFun_continuous g hf).continuousAt (x := x)
    filter_upwards [hcont.eventually (isOpen_Ioi.mem_nhds hpos)] with y hy
    exact potentialUnitNormal_unit g f y hy
  have hz : mvfderiv I (fun y => g.inner y (potentialUnitNormal g f y)
      (potentialUnitNormal g f y)) x v = 0 := by
    rw [DifferentialGeometry.PDE.RicciFlow.mvfderiv_eventuallyEq_congr v he, mvfderiv_const]
    rfl
  rw [hz] at hc
  change 0 = g.inner x ((LeviCivita g).toFun (potentialUnitNormal g f) x v)
    (potentialUnitNormal g f x) + g.inner x (potentialUnitNormal g f x)
      ((LeviCivita g).toFun (potentialUnitNormal g f) x v) at hc
  have hs := g.symm x (potentialUnitNormal g f x)
    ((LeviCivita g).toFun (potentialUnitNormal g f) x v)
  linarith

end Geometry

section Parseval
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {α : Type*} {l : Filter α} {n : ℕ}

/-- Actual Parseval converts component convergence in moving orthonormal frames to norm decay. -/
theorem metric_norm_tendsto_zero_of_orthonormal_components
    (G : α → SmoothRiemannianMetric I M) (x : α → M)
    (e : ∀ i, Fin (n + 1) → TangentSpace I (x i))
    (hcard : Module.finrank ℝ E = n + 1)
    (hON : ∀ i j k, (G i).inner (x i) (e i j) (e i k) = if j = k then 1 else 0)
    (V : ∀ i, TangentSpace I (x i))
    (hcomp : ∀ k, Tendsto (fun i => (G i).inner (x i) (V i) (e i k)) l (𝓝 0)) :
    Tendsto (fun i => Real.sqrt ((G i).inner (x i) (V i) (V i))) l (𝓝 0) := by
  have hsq (i : α) : (G i).inner (x i) (V i) (V i) =
      ∑ k, ((G i).inner (x i) (V i) (e i k)) ^ 2 := by
    have hc : Fintype.card (Fin (n + 1)) = Module.finrank ℝ (TangentSpace I (x i)) := by
      rw [Fintype.card_fin]
      change n + 1 = Module.finrank ℝ E
      exact hcard.symm
    rw [Riemannian.inner_self_eq_sum_sq (G i) (x i) hc (e i) (hON i) (V i)]
    apply Finset.sum_congr rfl
    intro k _
    rw [(G i).symm]
  have ht : Tendsto (fun i => ∑ k, ((G i).inner (x i) (V i) (e i k)) ^ 2)
      l (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun k _ => (hcomp k).pow 2)
  have ht' : Tendsto (fun i => (G i).inner (x i) (V i) (V i)) l (𝓝 0) := by
    simpa only [hsq] using ht
  simpa only [Real.sqrt_zero] using ht'.sqrt

end Parseval
section ShrinkerNorm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] {α : Type*} {l : Filter α} {n : ℕ}

/-- Full metric norm decay, with the normal as the first vector of an actual orthonormal frame.
The other frame vectors are proved horizontal from orthogonality. The curvature bound is actual. -/
theorem potentialUnitNormal_scalar_scaled_derivative_norm_tendsto_zero
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (x : α → M)
    {m C : ℝ} (hm : 0 < m) (hS : ∀ i, m ≤ metricScalarAt g (x i))
    (hcard : Module.finrank ℝ E = n + 1)
    (v : ∀ i, TangentSpace I (x i))
    (e : ∀ i, Fin (n + 1) → TangentSpace I (x i))
    (hratio : Tendsto (fun i => metricScalarAt g (x i) / f (x i)) l (𝓝 0)) :
    let G := fun i => scaleMetric (metricScalarAt g (x i)) (hm.trans_le (hS i)) g
    let D := fun i => (LeviCivita (G i)).toFun (potentialUnitNormal (G i) f) (x i) (v i)
    (∀ i j k, (G i).inner (x i) (e i j) (e i k) = if j = k then 1 else 0) →
    (∀ᶠ i in l, e i 0 = potentialUnitNormal (G i) f (x i)) →
    (∀ᶠ i in l, (G i).inner (x i) (v i) (v i) = 1) →
    (∀ᶠ i in l, Real.sqrt (Tensor0SBundle.normSq0S (G i) (x i) 4
      (metricRm04At (G i) (x i))) ≤ C) →
    Tendsto (fun i => Real.sqrt ((G i).inner (x i) (D i) (D i))) l (𝓝 0) := by
  let G := fun i => scaleMetric (metricScalarAt g (x i)) (hm.trans_le (hS i)) g
  let D := fun i => (LeviCivita (G i)).toFun (potentialUnitNormal (G i) f) (x i) (v i)
  change (∀ i j k, (G i).inner (x i) (e i j) (e i k) = if j = k then 1 else 0) →
    (∀ᶠ i in l, e i 0 = potentialUnitNormal (G i) f (x i)) →
    (∀ᶠ i in l, (G i).inner (x i) (v i) (v i) = 1) →
    (∀ᶠ i in l, Real.sqrt (Tensor0SBundle.normSq0S (G i) (x i) 4
      (metricRm04At (G i) (x i))) ≤ C) → _
  intro hON hzero hv hRm
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hreg : ∀ᶠ i in l, 0 < normGradSqFun (G i) f (x i) := by
    have he := hratio.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [he] with i hi
    have hnrm := hn.2.2 (x i)
    have hnon := normGradSqFun_nonneg g f (x i)
    have hspos := hm.trans_le (hS i)
    have hfpos : 0 < f (x i) := by linarith
    have hlt := (div_lt_one hfpos).mp hi
    dsimp only [G]
    rw [normGradSqFun_scaleMetric]
    exact mul_pos (inv_pos.mpr hspos) (by linarith)
  apply metric_norm_tendsto_zero_of_orthonormal_components G x e hcard hON D
  intro k
  by_cases hk : k = 0
  · subst k
    apply tendsto_const_nhds.congr'
    filter_upwards [hzero, hreg] with i hzi hri
    rw [hzi]
    exact (potentialUnitNormal_derivative_radial_eq_zero
      (G i) f.contMDiff (x i) hri (v i)).symm
  · have hh : ∀ᶠ i in l, mvfderiv I f (x i) (e i k) = 0 := by
      filter_upwards [hzero, hreg] with i hzi hri
      have he : (G i).inner (x i) (potentialUnitNormal (G i) f (x i)) (e i k) = 0 := by
        rw [← hzi]
        simpa only [ite_eq_right (Ne.symm hk)] using hON i 0 k
      rw [potentialUnitNormal_eq_levelSetOutwardNormal _ _ _ hri,
        Boundary.levelSetOutwardNormal_inner] at he
      exact (mul_eq_zero.mp he).resolve_left (inv_ne_zero (Real.sqrt_pos.mpr hri).ne')
    exact potentialUnitNormal_scalar_scaled_unit_components_tendsto_zero hn x hm hS
      v (fun i => e i k) hh hratio
      (hv.mono fun i hi => ⟨hi, by simpa only [ite_true] using hON i k k⟩) hRm

end ShrinkerNorm
section LocalPatch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {α : Type*} {l : Filter α} {n : ℕ}

/-- Local scaled identity using only the soliton and Hamilton identities at the center. -/
theorem potentialUnitNormal_scaled_identity_at
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (x : M)
    (hHamilton : metricScalarAt g x + normGradSqFun g f x = f x)
    (hsol : ∀ v w : TangentSpace I x, ricciTensor g x v w + hessFun g f x v w =
      (1 / 2 : ℝ) * g.inner x v w)
    (Q : ℝ) (hQ : 0 < Q) (hreg : metricScalarAt g x < f x)
    (v w : TangentSpace I x) (hw : mvfderiv I f x w = 0) :
    (scaleMetric Q hQ g).inner x
      ((LeviCivita (scaleMetric Q hQ g)).toFun
        (potentialUnitNormal (scaleMetric Q hQ g) f) x v) w =
      (Real.sqrt ((f x - metricScalarAt g x) / Q))⁻¹ *
        ((scaleMetric Q hQ g).inner x v w / (2 * Q) - ricciTensor g x v w) := by
  have hnorm : normGradSqFun (scaleMetric Q hQ g) f x =
      (f x - metricScalarAt g x) / Q := by
    rw [normGradSqFun_scaleMetric]
    rw [show normGradSqFun g f x = f x - metricScalarAt g x by linarith]
    ring
  rw [potentialUnitNormal_horizontal_derivative _ f.contMDiff x
    (hnorm ▸ div_pos (sub_pos.mpr hreg) hQ) v w hw, hnorm]
  congr 1
  rw [hessFun_scaleMetric]
  have hs := hsol v w
  rw [scaleMetric_inner]
  change hessFun g f x v w = Q * g.inner x v w / (2 * Q) - _
  field_simp
  nlinarith

/-- Full norm decay on a common convergence patch, with varying smooth metrics and potentials.
Only the center values of the soliton and Hamilton equations are used. No completeness,
normal-frame smoothness, or globally adapted frame at a critical point is required. -/
theorem potentialUnitNormal_local_scaled_derivative_norm_tendsto_zero
    (g : α → SmoothRiemannianMetric I M) (f : α → C^∞⟮I, M; ℝ⟯) (x : α → M)
    (hHamilton : ∀ i, metricScalarAt (g i) (x i) + normGradSqFun (g i) (f i) (x i) =
      f i (x i))
    (hsol : ∀ i (v w : TangentSpace I (x i)), ricciTensor (g i) (x i) v w +
      hessFun (g i) (f i) (x i) v w = (1 / 2 : ℝ) * (g i).inner (x i) v w)
    {m C : ℝ} (hm : 0 < m) (hS : ∀ i, m ≤ metricScalarAt (g i) (x i))
    (hcard : Module.finrank ℝ E = n + 1)
    (v : ∀ i, TangentSpace I (x i))
    (e : ∀ i, Fin (n + 1) → TangentSpace I (x i))
    (hratio : Tendsto (fun i => metricScalarAt (g i) (x i) / f i (x i)) l (𝓝 0)) :
    let G := fun i => scaleMetric (metricScalarAt (g i) (x i)) (hm.trans_le (hS i)) (g i)
    let D := fun i => (LeviCivita (G i)).toFun (potentialUnitNormal (G i) (f i)) (x i) (v i)
    (∀ i j k, (G i).inner (x i) (e i j) (e i k) = if j = k then 1 else 0) →
    (∀ᶠ i in l, e i 0 = potentialUnitNormal (G i) (f i) (x i)) →
    (∀ᶠ i in l, (G i).inner (x i) (v i) (v i) = 1) →
    (∀ᶠ i in l, Real.sqrt (Tensor0SBundle.normSq0S (G i) (x i) 4
      (metricRm04At (G i) (x i))) ≤ C) →
    Tendsto (fun i => Real.sqrt ((G i).inner (x i) (D i) (D i))) l (𝓝 0) := by
  let G := fun i => scaleMetric (metricScalarAt (g i) (x i)) (hm.trans_le (hS i)) (g i)
  let D := fun i => (LeviCivita (G i)).toFun (potentialUnitNormal (G i) (f i)) (x i) (v i)
  change (∀ i j k, (G i).inner (x i) (e i j) (e i k) = if j = k then 1 else 0) →
    (∀ᶠ i in l, e i 0 = potentialUnitNormal (G i) (f i) (x i)) →
    (∀ᶠ i in l, (G i).inner (x i) (v i) (v i) = 1) →
    (∀ᶠ i in l, Real.sqrt (Tensor0SBundle.normSq0S (G i) (x i) 4
      (metricRm04At (G i) (x i))) ≤ C) → _
  intro hON hzero hv hRm
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hreg : ∀ᶠ i in l, metricScalarAt (g i) (x i) < f i (x i) := by
    have he := hratio.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [he] with i hi
    have hnrm := hHamilton i
    have hnon := normGradSqFun_nonneg (g i) (f i) (x i)
    have hspos := hm.trans_le (hS i)
    have hfpos : 0 < f i (x i) := by linarith
    exact (div_lt_one hfpos).mp hi
  have hpos : ∀ᶠ i in l, 0 < normGradSqFun (G i) (f i) (x i) := by
    filter_upwards [hreg] with i hi
    dsimp only [G]
    rw [normGradSqFun_scaleMetric]
    have hnrm := hHamilton i
    exact mul_pos (inv_pos.mpr (hm.trans_le (hS i))) (by linarith)
  apply metric_norm_tendsto_zero_of_orthonormal_components G x e hcard hON D
  intro k
  by_cases hk : k = 0
  · subst k
    apply tendsto_const_nhds.congr'
    filter_upwards [hzero, hpos] with i hzi hri
    rw [hzi]
    exact (potentialUnitNormal_derivative_radial_eq_zero
      (G i) (f i).contMDiff (x i) hri (v i)).symm
  · have hh : ∀ᶠ i in l, mvfderiv I (f i) (x i) (e i k) = 0 := by
      filter_upwards [hzero, hpos] with i hzi hri
      have he : (G i).inner (x i) (potentialUnitNormal (G i) (f i) (x i)) (e i k) = 0 := by
        rw [← hzi]
        simpa only [ite_eq_right (Ne.symm hk)] using hON i 0 k
      rw [potentialUnitNormal_eq_levelSetOutwardNormal _ _ _ hri,
        Boundary.levelSetOutwardNormal_inner] at he
      exact (mul_eq_zero.mp he).resolve_left (inv_ne_zero (Real.sqrt_pos.mpr hri).ne')
    have hA : ∀ᶠ i in l, |(G i).inner (x i) (v i) (e i k)| ≤ 1 := by
      filter_upwards [hv] with i hi
      have hb := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic
        (G i) (x i) (v i) (e i k)
      simpa only [hi, hON i k k, ite_true, Real.sqrt_one, one_mul] using hb
    have hR : ∀ᶠ i in l, |ricciTensor (g i) (x i) (v i) (e i k)| ≤
        (Module.finrank ℝ E : ℝ) * C := by
      filter_upwards [hv, hRm] with i hi hri
      have hb := ricciTensor_abs_le_dim_mul_rmNorm_of_unit (G i) (x i) (v i) (e i k)
        hi (by simpa only [ite_true] using hON i k k)
      dsimp only [G] at hb
      rw [ricciTensor_scaleMetric] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left hri (Nat.cast_nonneg _))
    have ht := horizontal_normal_component_tendsto_zero hm (by norm_num : (0 : ℝ) ≤ 1)
      (Filter.Eventually.of_forall hS) hreg hratio hA hR
    apply ht.congr'
    filter_upwards [hreg, hh] with i hri hhi
    exact (potentialUnitNormal_scaled_identity_at (g i) (f i) (x i) (hHamilton i)
      (hsol i) _ (hm.trans_le (hS i)) hri (v i) (e i k) hhi).symm

end LocalPatch
end RicciFlow.VolumeDichotomy
