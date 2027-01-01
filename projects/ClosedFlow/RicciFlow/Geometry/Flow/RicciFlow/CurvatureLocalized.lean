/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.CurvatureNormHeat
import RicciFlow.Analysis.Parabolic.LocalDissipation

/-!
# Quantitative localized curvature-square evolution

This is a conditional local estimate: the curvature cap on the positive
cutoff region is an explicit input, supplied later by point selection. The
initial value and cutoff error are retained, rather than assumed to vanish.
No equation outside the physical time carrier is used.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)

/-- An actual solution obeys the quantitative cutoff estimate. The curvature
cap is needed only where the cutoff is positive, and no global cap enters
the dimensional reaction coefficient. -/
theorem curvatureNormSq_localized_bound
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T ε Q A : ℝ} (hT : 0 < T) (hQ : 0 ≤ Q) (hA : 0 ≤ A)
    (hslab : Icc 0 T ⊆ D.carrier) (hreg : Ioc 0 T ⊆ D.regular)
    (cut : ParabolicCutoff (flowG S) T ε)
    (hinit : ∀ x, cut.chi 0 x ^ 2 * nablaKRm04NormSqIntrinsic S 0 0 x ≤ A)
    (hcap : ∀ t ∈ Icc 0 T, ∀ x, 0 < cut.chi t x →
      Real.sqrt (nablaKRm04NormSqIntrinsic S 0 t x) ≤ Q) :
    ∀ t ∈ Icc 0 T, ∀ x,
      cut.chi t x ^ 2 * nablaKRm04NormSqIntrinsic S 0 t x ≤
        Real.exp ((rmTowerCost (Module.finrank ℝ E) 0 * Q) * t) *
          (A + (18 * ε * Q ^ 2) * t) := by
  let u := nablaKRm04NormSqIntrinsic S 0
  let w := nablaKRm04NormSqIntrinsic S 1
  let c := rmTowerCost (Module.finrank ℝ E) 0
  have hc : 0 ≤ c := rmTowerCost_nonneg _ _
  have hbound : ∀ t ∈ Icc 0 T, ∀ x, 0 < cut.chi t x → u t x ≤ Q ^ 2 := by
    intro t ht x hx
    have hn := nablaKRm04NormSqIntrinsic_nonneg S 0 t x
    have hb := hcap t ht x hx
    have hs := Real.sq_sqrt hn
    nlinarith [Real.sqrt_nonneg (u t x)]
  have hcont : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc 0 T ×ˢ univ) := by
    simpa only [u, nablaKRm04NormSqIntrinsic, nablaKRm04Field_zero, Nat.add_zero] using
      hS.continuousOn_rmNormSq.mono (prod_mono hslab subset_rfl)
  have hdata (t : ℝ) (ht : t ∈ Icc 0 T) (hp : 0 < t) (x : M)
      (hx : 0 < cut.chi t x) :
      ∃ d, HasDerivWithinAt (fun s => u s x) d (Icc 0 T) t ∧
        d ≤ nablaKNormLap S 0 t x - 2 * w t x + (c * Q) * u t x := by
    obtain ⟨d, hd, hb⟩ := curvatureNormSq_heat_le_of_norm_le S hS (hreg ⟨hp, ht.2⟩) x
      (hcap t ht x hx)
    refine ⟨d, ?_, ?_⟩
    · simpa only [u, nablaKRm04NormSqIntrinsic, nablaKRm04Field_zero, Nat.add_zero] using
        hd.mono hslab
    · exact hb
  apply Analysis.local_dissipation_bound_of_cutoff (flowG S) hT cut u w
    (mul_nonneg hc hQ) (sq_nonneg Q) hA hcont
  · intro t ht hp x hx
    exact (hdata t ht hp x hx).choose_spec.1.differentiableWithinAt
  · intro t _ _
    exact nablaKNorm_smooth S t 0
  · exact hinit
  · exact hbound
  · intro t _ x
    exact nablaKRm04NormSqIntrinsic_nonneg S 1 t x
  · intro t ht _ x hx _
    have hg := towerNorm_grad_le S 0 t x
    have hw := nablaKRm04NormSqIntrinsic_nonneg S 1 t x
    have hb := mul_le_mul_of_nonneg_right (hbound t ht x hx) hw
    dsimp [flowG]
    nlinarith only [hg, hb]
  · intro t ht hp x hx _
    obtain ⟨d, hd, hb⟩ := hdata t ht hp x hx
    rw [parabolicOperatorWithDrift_eq, hd.derivWithin (uniqueDiffOn_Icc hT t ht),
      heatOperatorWithDrift_zero_drift]
    change d - nablaKNormLap S 0 t x ≤ -2 * w t x + (c * Q) * u t x
    linarith

end DifferentialGeometry.PDE.RicciFlow
