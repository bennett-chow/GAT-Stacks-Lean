/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.NormalCurvatureSlots
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.InitialPinching

/-! # Pointwise cylindrical curvature in adapted frames

The radial Codazzi estimate removes every index in the normal direction. On the
remaining three-dimensional space the Ricci contraction determines the curvature.
-/

noncomputable section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
namespace BryantBlueprint

/-- Tangential metric on the orthogonal complement of coordinate zero in an adapted frame. -/
def horizontalDelta (i j : Fin 4) : ℝ := if i = 0 then 0 else if i = j then 1 else 0

/-- Curvature of the three-sphere cylinder scaled to scalar curvature three halves. -/
def cylinderCurvatureEntry (i j k l : Fin 4) : ℝ :=
  (1/4) * (horizontalDelta i l * horizontalDelta j k - horizontalDelta i k * horizontalDelta j l)

namespace NormalEndChart
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
local notation "L∞" => comap (norm : E₄ → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

omit [SigmaCompactSpace M] in
private theorem horizontal_rescaled_ricci
    (hleading : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x)) L∞ (𝓝 (3 / 2 : ℝ)))
    (hlim : Tendsto (fun y => (f y) ^ 2 * normSq0S g y 2 (brendleDeviation g f y))
      (comap (f : M → ℝ) atTop) (𝓝 0)) :
    ∀ δ > 0, ∀ᶠ x in L∞, ∀ (q : ℝ) (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ (C.chart x))),
      BryantComparison.IsMetricOrthonormal g (C.chart x) e → gradFun g f (C.chart x) = q • e 0 →
      ∀ i j : Fin 3,
        |‖x‖ * ricciTensor g (C.chart x) (e i.succ) (e j.succ) - 1/2 * delta3 i j| ≤ δ := by
  intro δ hδ
  have hsmall := eventually_comap.mp (hlim.eventually_lt_const (sq_pos_of_pos hδ))
  filter_upwards [tendsto_comap.eventually hsmall, Metric.tendsto_nhds.mp hleading δ hδ,
    tendsto_comap.eventually_gt_atTop C.start] with x hx hR hsrc
  intro q e he hX i j
  let y := C.chart x
  let X := gradFun g f y
  let r := ‖x‖
  let R := metricScalarAt g y
  have hu (i : Fin 3) : g.inner y (e i.succ) (e i.succ) = 1 := by
    simpa only [ite_true] using he i.succ i.succ
  have ho (i : Fin 3) : g.inner y X (e i.succ) = 0 := by
    change X = q • e 0 at hX
    rw [hX, (g.inner y).map_smul, smul_apply, smul_eq_mul, he 0 i.succ]
    simp [Ne.symm (Fin.succ_ne_zero i)]
  have hpot : f y = r := C.potential_eq x ((C.source_iff x).mpr hsrc)
  have hn := hx y hpot
  rw [hpot] at hn
  let T := brendleDeviation g f y
  have hb : |T (vec2 (I := I₄) (e i.succ) (e j.succ))| ≤ √(normSq0S g y 2 T) := by
    simpa [vec2, Fin.prod_univ_two, hu] using
      abs_apply_le_sqrt_normSq0S g y 2 e he T (vec2 (I := I₄) (e i.succ) (e j.succ))
  have hT : |r * brendleDeviation g f y (vec2 (I := I₄) (e i.succ) (e j.succ))| ≤ δ := by
    rw [abs_mul, abs_of_nonneg (norm_nonneg x)]
    apply (mul_le_mul_of_nonneg_left hb (norm_nonneg x)).trans
    apply le_of_sq_le_sq _ hδ.le
    rw [mul_pow, Real.sq_sqrt (normSq0S_nonneg ..)]
    exact hn.le
  rw [brendleDeviation_apply, ho i, zero_mul, sub_zero, he i.succ j.succ] at hT
  let Rc := ricciTensor g y (e i.succ) (e j.succ)
  change |r * (3*Rc-R*(if i.succ = j.succ then 1 else 0))| ≤ δ at hT
  rw [Real.dist_eq] at hR
  change |r*R-3/2| < δ at hR
  change |r*Rc-1/2*delta3 i j| ≤ δ
  by_cases hij : i = j
  · subst j
    simp only [ite_true, delta3, mul_one] at hT ⊢
    rw [abs_le] at hT ⊢
    rw [abs_lt] at hR
    constructor <;> linarith only [hT.1, hT.2, hR.1, hR.2, hδ]
  · have hs' := fun h : i.succ = j.succ => hij (Fin.succ_inj.mp h)
    simp only [delta3, ite_eq_right hij, ite_eq_right hs', mul_zero, sub_zero] at hT ⊢
    rw [abs_le] at hT ⊢
    constructor <;> linarith only [hT.1, hT.2, hδ]

private theorem normalDelta (i : Fin 4) : horizontalDelta 0 i = 0 ∧ horizontalDelta i 0 = 0 := by
  by_cases hi : i = 0 <;> simp [horizontalDelta, hi]

private theorem cylinderCurvatureEntry_zero {i j k l : Fin 4}
    (h : i = 0 ∨ j = 0 ∨ k = 0 ∨ l = 0) : cylinderCurvatureEntry i j k l = 0 := by
  rcases h with h | h | h | h <;> subst_vars <;>
    simp [cylinderCurvatureEntry, (normalDelta _).1, (normalDelta _).2]

omit [SigmaCompactSpace M] in
/-- Each component of potential times the full Riemann tensor converges uniformly to
its cylindrical value, in every orthonormal frame adapted to the positive gradient. -/
theorem rescaled_curvature_cylindrical_of_pinching (hs : PositiveSolitonChart g f)
    (hc : C.ScaledCurvatureEstimates)
    (hleading : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x)) L∞ (𝓝 (3 / 2 : ℝ)))
    (hlim : Tendsto (fun y => (f y) ^ 2 * normSq0S g y 2 (brendleDeviation g f y))
      (comap (f : M → ℝ) atTop) (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ x in L∞, ∀ (q : ℝ) (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ (C.chart x))),
      1/2 ≤ q → BryantComparison.IsMetricOrthonormal g (C.chart x) e →
      gradFun g f (C.chart x) = q • e 0 → ∀ i j k l : Fin 4,
      |‖x‖ * metricRm04StandardAt g (C.chart x) (e i) (e j) (e k) (e l) -
        cylinderCurvatureEntry i j k l| ≤ ε := by
  intro ε hε
  let δ := ε/16
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  filter_upwards [C.horizontal_rescaled_ricci hleading hlim δ hδ,
    hc.normal_curvature_rescaled_small C hs.toSteadySolitonEquations δ hδ]
    with x hrc hnorm
  intro q e hq he hX i j k l
  by_cases h : i = 0 ∨ j = 0 ∨ k = 0 ∨ l = 0
  · rw [cylinderCurvatureEntry_zero h, sub_zero]
    exact (hnorm q e hq he hX i j k l h).trans (by dsimp only [δ]; linarith)
  push Not at h
  obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.mpr h.1
  obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.mpr h.2.1
  obtain ⟨c, rfl⟩ := Fin.exists_succ_eq.mpr h.2.2.1
  obtain ⟨d, rfl⟩ := Fin.exists_succ_eq.mpr h.2.2.2
  let y := C.chart x
  let r := ‖x‖
  let A := horizontalCurvature3 g y e
  let B (a b c d : Fin 3) := r * A a b c d
  have hA := horizontalCurvature3_symmetries g y e
  have hB : AlgebraicCurvatureSymmetries3 B := by
    dsimp only [B, A]
    constructor
    · intro i j k l; rw [hA.anti_first]; ring
    · intro i j k l; rw [hA.anti_last]; ring
    · intro i j k l; rw [hA.block_symm]
  have htrace (i j) : standardRicci3 B i j = r * standardRicci3 A i j := by
    unfold standardRicci3; dsimp only [B]; ring
  have hpin (i j) : |standardRicci3 B i j - 2*(1/4)*delta3 i j| ≤ 2*δ := by
    rw [htrace, show standardRicci3 A i j = _ from standardRicci3_horizontalCurvature3 g y e he i j]
    let P := ricciTensor g y (e i.succ) (e j.succ)
    let Q := metricRm04StandardAt g y (e 0) (e i.succ) (e j.succ) (e 0)
    have hP := hrc q e he hX i j
    have hQ := hnorm q e hq he hX 0 i.succ j.succ 0 (Or.inl rfl)
    have h' := abs_sub (r*P-1/2*delta3 i j) (r*Q)
    change |r*P-1/2*delta3 i j| ≤ δ at hP
    change |r*Q| ≤ δ at hQ
    change |r*(P-Q)-2*(1/4)*delta3 i j| ≤ _
    rw [show r*(P-Q)-2*(1/4)*delta3 i j = (r*P-1/2*delta3 i j)-r*Q by ring]
    linarith only [h', hP, hQ]
  have hp := riemann3_pinching_of_ricci_pinching hB (by positivity) hpin a b c d
  have hΔ (i j : Fin 3) : horizontalDelta i.succ j.succ = delta3 i j := by
    simp [horizontalDelta, delta3]
  unfold cylinderCurvatureEntry
  simp only [hΔ]
  unfold B A horizontalCurvature3 at hp
  rw [← abs_neg]
  apply le_trans _ (hp.trans (by dsimp only [δ]; linarith : 6*(2*δ) ≤ ε))
  apply le_of_eq
  congr 1
  ring

/-- Cylindrical curvature from the marked spherical end estimates. -/
theorem rescaled_curvature_cylindrical (hs : PositiveSolitonChart g f)
    (hend : IntrinsicSphericalEndEstimates C) :
    ∀ ε > 0, ∀ᶠ x in L∞, ∀ (q : ℝ) (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ (C.chart x))),
      1/2 ≤ q → BryantComparison.IsMetricOrthonormal g (C.chart x) e →
      gradFun g f (C.chart x) = q • e 0 → ∀ i j k l : Fin 4,
      |‖x‖ * metricRm04StandardAt g (C.chart x) (e i) (e j) (e k) (e l) -
        cylinderCurvatureEntry i j k l| ≤ ε := by
  exact C.rescaled_curvature_cylindrical_of_pinching hs hend.curvature hend.scalar_leading
    (C.brendleDeviation_initial_pinching hs hend)

end NormalEndChart
end BryantBlueprint
