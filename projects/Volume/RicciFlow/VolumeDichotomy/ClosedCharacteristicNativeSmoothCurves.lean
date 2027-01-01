/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicNativeField
import RicciFlow.VolumeDichotomy.ClosedTimeBandCharacteristicSuspension
import RicciFlow.VolumeDichotomy.ClosedCharacteristicMaximalMetricGerms

/-! # Smooth coordinate characteristics through prescribed original points -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
section LocalODE
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]

/-- A smooth field on an open physical time strip has a smooth two-sided
coordinate trajectory through the specified point, with the original clock. -/
theorem exists_smooth_local_time_dependent_characteristic
    (V : ℝ → (x : M) → TangentSpace I x) (l u t : ℝ) (inside : t ∈ Ioo l u) (x : M)
    (smooth : ContMDiffOn (𝓘(ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M => (⟨p.2, V p.1 p.2⟩ : TangentBundle I M)) (Ioo l u ×ˢ univ)) :
    ∃ (a b : ℝ) (γ : ℝ → M), t ∈ Ioo a b ∧ Ioo a b ⊆ Ioo l u ∧
      ContMDiffOn 𝓘(ℝ) I ∞ γ (Ioo a b) ∧ γ t = x ∧
      ∀ q ∈ Ioo a b, HasMFDerivAt 𝓘(ℝ) I γ q
        ((1 : ℝ →L[ℝ] ℝ).smulRight (V q (γ q))) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨c, lc, ct⟩ := exists_between inside.1
  obtain ⟨d, td, du⟩ := exists_between inside.2
  have cd : c ≤ d := (ct.trans td).le
  obtain ⟨Z, clock, velocity, sZ, _, _⟩ :=
    smooth_characteristic_suspension_on_time_band V lc cd du smooth
  have one := sZ.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have zero := zero_mem_maximalIntegralCurveInterval (one (t, x))
  have op : IsOpen {q : ℝ | q-t ∈ maximalIntegralCurveInterval Z (t, x)} :=
    isOpen_maximalIntegralCurveInterval.preimage
    (show Continuous (fun q : ℝ => q-t) from continuous_id.sub continuous_const)
  have near : {q : ℝ | q-t ∈ maximalIntegralCurveInterval Z (t, x)} ∩ Ioo c d ∈ 𝓝 t :=
    inter_mem (op.mem_nhds (by simpa using zero)) (isOpen_Ioo.mem_nhds ⟨ct, td⟩)
  obtain ⟨a, b, start, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp near
  let γ (q : ℝ) := (maximalIntegralCurve Z (t, x) (q-t)).2
  have alive q (hq : q ∈ Ioo a b) : q-t ∈ maximalIntegralCurveInterval Z (t, x) :=
    (sub hq).1
  refine ⟨a, b, γ, start, ?_, ?_, ?_, ?_⟩
  · intro q hq
    exact ⟨lc.trans (sub hq).2.1, (sub hq).2.2.trans du⟩
  · intro q hq
    exact ((characteristic_maximal_map_contMDiffAt Z sZ t q x (alive q hq)).comp q
      (contMDiffAt_id.prodMk contMDiffAt_const)).contMDiffWithinAt
  · dsimp only [γ]
    rw [sub_self, maximalIntegralCurve_zero zero]
  · intro q hq
    let path := maximalIntegralCurve Z (t, x)
    have time : (path (q-t)).1 = q := by
      dsimp only [path]
      rw [maximal_suspended_characteristic_time Z one clock (t, x) (alive q hq)]
      change t+(q-t) = q
      ring
    have pair : (q, (path (q-t)).2) = path (q-t) := Prod.ext time.symm rfl
    have actual := velocity q (Ioo_subset_Icc_self (sub hq).2) (γ q)
    change (Z (q, (path (q-t)).2)).2 = V q (γ q) at actual
    rw [pair] at actual
    have sol := isMIntegralCurveOn_maximalIntegralCurve one (x := (t, x))
    have hd := (sol (q-t) (alive q hq)).hasMFDerivAt
      (isOpen_maximalIntegralCurveInterval.mem_nhds (alive q hq))
    have shift := ((hasDerivAt_id q).sub_const t).hasFDerivAt.hasMFDerivAt
    have md := ((hasMFDerivAt_snd (I := 𝓘(ℝ)) (I' := I) (path (q-t))).comp
      (q-t) hd).comp q shift
    apply md.congr_mfderiv
    apply ContinuousLinearMap.ext
    intro z
    change ((show ℝ from z)*1) • (Z (path (q-t))).2 =
      (show ℝ from z) • V q (γ q)
    rw [mul_one, actual]
end LocalODE

universe u
/-- Every prescribed point of an arbitrary original native regular chart
has a smooth coordinate characteristic of its actual calibrated density.
This applies in particular to charts lifted from the same-point finite-window atlas. -/
theorem closedNativeChart_exists_smooth_calibrated_characteristic {I : Set ℝ}
    (R : MetricFlowPair.{u} I) (hI : R.times.OrdConnected)
    (past : R.times ⊆ Iio (0 : ℝ)) (n : ℕ) (W : ℝ)
    (φ : R.flow.RegularChart) (V : TopologicalSpace.Opens φ.Carrier)
    (t : ℝ) (ht : t ∈ interior φ.times) (x : V) :
    let g (q : ℝ) := (φ.metric q).restrictOpen V
    let F (q : ℝ) (y : V) := -Real.log
      (pullFun φ id (nonterminalDensity hI R.conjugate) (q, y.val)) -
      (n : ℝ)/2 * Real.log (4*Real.pi*(0-q)) - W
    ∃ (a b : ℝ) (γ : ℝ → V), t ∈ Ioo a b ∧ Ioo a b ⊆ interior φ.times ∧
      ContMDiffOn 𝓘(ℝ) (𝓡 φ.dim) ∞ γ (Ioo a b) ∧ γ t = x ∧
      ∀ q ∈ Ioo a b, HasMFDerivAt 𝓘(ℝ) (𝓡 φ.dim) γ q
        ((1 : ℝ →L[ℝ] ℝ).smulRight (-gradientFun (g q) (F q) (γ q))) := by
  intro g F
  obtain ⟨l, u, inside, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (isOpen_interior.mem_nhds ht)
  have field := closedNativeChart_calibrated_characteristic_field_smooth R hI past n W φ V
  obtain ⟨a, b, γ, start, window, sγ, hit, ode⟩ :=
    exists_smooth_local_time_dependent_characteristic
      (fun q y => -gradientFun (g q) (F q) y) l u t inside x
      (field.mono (prod_mono sub Subset.rfl))
  exact ⟨a, b, γ, start, window.trans sub, sγ, hit, ode⟩

end RicciFlow.VolumeDichotomy
