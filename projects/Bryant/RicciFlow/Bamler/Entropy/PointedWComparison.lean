/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.Signs
import RicciFlow.Geometry.Operator.IntrinsicHessian

/-!
# Pointed W monotonicity and comparison with finite Nash differences

These estimates use the actual kernel's Perelman dissipation and the
derivative of scale times Nash entropy. They include the earliest physical
time via within-interval derivatives. The secant estimate is the analytic
step in Bamler III `eq_WW_NN_reverse_in_proof`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Perelman dissipation makes pointed W nonincreasing in backward scale. -/
theorem pointedWEntropy_antitoneOn_scale
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier) (x : M) :
    AntitoneOn (fun τ ↦ densityWEntropy (S.family.metric (T - τ)) τ
      (fun y ↦ K x T y (T - τ))) (Ioc 0 (T - a)) := by
  have hd := fun (τ : ℝ) (hτ : τ ∈ Ioc 0 (T - a)) ↦
    pointedWEntropy_hasDerivWithinAt_scale S hS hK hg hTb
    hflow hcarrier hτ x
  dsimp only at hd
  simp only [hessianSec_eq_hessTensorAt] at hd
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc _ _)
    (fun τ hτ ↦ (hd τ hτ).continuousWithinAt)
    (fun τ hτ ↦ (hd τ (interior_subset hτ)).mono interior_subset)
  intro τ hτ
  have ht := interior_subset hτ
  apply mul_nonpos_of_nonpos_of_nonneg
  · nlinarith only [ht.1]
  · apply integral_nonneg
    intro y
    exact mul_nonneg (hK.positive (T - τ) T (by linarith only [ht.2])
      (by linarith only [ht.1]) hTb x y).le (normSq0S_nonneg _ _ _ _)

/-- The forward secant slope of scale times Nash lies below its W derivative
at the initial scale. This version keeps the exact finite differences. -/
theorem scale_pointedNashEntropy_sub_le_pointedWEntropy
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T τ L : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hτ : 0 < τ) (hτL : τ ≤ L) (hL : L ≤ T - a) (x : M) :
    L * pointedNashEntropy S.family.metric K (T - L) T x -
      τ * pointedNashEntropy S.family.metric K (T - τ) T x ≤
      (L - τ) * densityWEntropy (S.family.metric (T - τ)) τ
        (fun y ↦ K x T y (T - τ)) := by
  let W := fun v ↦ densityWEntropy (S.family.metric (T - v)) v (fun y ↦ K x T y (T - v))
  let F := fun v ↦ v * pointedNashEntropy S.family.metric K (T - v) T x - (v - τ) * W τ
  have hsub : Icc τ L ⊆ Ioc 0 (T - a) := fun _ hv ↦ ⟨hτ.trans_le hv.1, hv.2.trans hL⟩
  have hm := pointedWEntropy_antitoneOn_scale S hS hK hg hTb hflow hcarrier x
  have hd (v : ℝ) (hv : v ∈ Icc τ L) :
      HasDerivWithinAt F (W v - W τ) (Icc τ L) v := by
    have hh := (scale_pointedNashEntropy_hasDerivWithinAt S hS hK hg hTb hflow hcarrier
      (hsub hv) x).mono hsub
    convert hh.sub (((hasDerivWithinAt_id v (Icc τ L)).sub_const τ).mul_const (W τ))
      using 1 <;> first | rfl | simp only [W, one_mul]
  have hF : AntitoneOn F (Icc τ L) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun v hv ↦ (hd v hv).continuousWithinAt)
      (fun v hv ↦ (hd v (interior_subset hv)).mono interior_subset)
      (fun v hv ↦ sub_nonpos.mpr (hm (hsub ⟨le_rfl, hτL⟩)
        (hsub (interior_subset hv)) (interior_subset hv).1))
  have hh := hF ⟨le_rfl, hτL⟩ ⟨hτL, le_rfl⟩ hτL
  dsimp only [F, W] at hh
  linarith only [hh]

/-- A finite Nash drop controls the gap between Nash and W at the smaller
scale. No scalar-curvature bound or entropy lower bound is needed. -/
theorem pointedNashEntropy_sub_W_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T τ L : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hτ : 0 < τ) (hτL : τ < L) (hL : L ≤ T - a) (x : M) :
    pointedNashEntropy S.family.metric K (T - τ) T x -
      densityWEntropy (S.family.metric (T - τ)) τ (fun y ↦ K x T y (T - τ)) ≤
      L * (pointedNashEntropy S.family.metric K (T - τ) T x -
        pointedNashEntropy S.family.metric K (T - L) T x) / (L - τ) := by
  have hh := scale_pointedNashEntropy_sub_le_pointedWEntropy S hS hK hg hTb hflow
    hcarrier hτ hτL.le hL x
  apply (le_div_iff₀ (sub_pos.mpr hτL)).mpr
  nlinarith only [hh]

end RicciFlow.Bamler.Entropy
