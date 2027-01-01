/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.SmallTime
import RicciFlow.Bamler.Entropy.NashDoubling

/-! # Canonical pointed entropy signs on the physical scale interval

The zero-scale limit and positive-scale energy bound give `W ≤ N ≤ 0`.
Derivative inequalities use the within derivative at the earliest time face.
All functionals refer to the same actual metric and heat kernel.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology Manifold ContDiff

namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
  (hS : IsSolutionOn S) {a b T : ℝ} {K : KernelFunction M}
  (hK : IsEvolvingHeatKernel S.family.metric a b K)
  (hg : MetricFamilyLocallySmoothOn S.family.metric a b) (hTb : T ≤ b)
  (hflow : Ioo a T ⊆ D.regular) (hcarrier : Icc a T ⊆ D.carrier)
include hS hK hg hTb hflow hcarrier

/-- The actual pointed Nash entropy is nonpositive at every positive scale,
including the earliest-time face. -/
theorem pointedNashEntropy_nonpos {τ : ℝ} (hτ : τ ∈ Ioc 0 (T - a)) (x : M) :
    pointedNashEntropy S.family.metric K (T - τ) T x ≤ 0 := by
  have hT : T ∈ Ioc a b := ⟨by linarith [hτ.1, hτ.2], hTb⟩
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hm := pointedNashEntropy_antitoneOn_scale S hS hK hg hTb hflow hcarrier hn x
  have hl := (tendsto_pointedNashEntropy_zero hK hg hT x).mono_left
    (nhdsWithin_mono (0 : ℝ) (Ioc_subset_Ioc_right hτ.2))
  let : NeBot (𝓝[Ioc (0 : ℝ) τ] 0) := left_nhdsWithin_Ioc_neBot hτ.1
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact hm ⟨hσ.1, hσ.2.trans hτ.2⟩ hτ hσ.2

/-- Perelman's actual density W functional is at most the pointed Nash entropy
of the same kernel, including both physical time faces. -/
theorem pointedWEntropy_le_nashEntropy {τ : ℝ} (hτ : τ ∈ Ioc 0 (T - a)) (x : M) :
    densityWEntropy (S.family.metric (T - τ)) τ (fun y => K x T y (T - τ)) ≤
      pointedNashEntropy S.family.metric K (T - τ) T x := by
  have has : a ≤ T - τ := by linarith [hτ.2]
  have hst : T - τ < T := by linarith [hτ.1]
  have hu : ContMDiff I 𝓘(ℝ) ∞ (fun y => K x T y (T - τ)) :=
    (hK.smooth.contMDiff_spatial has hst hTb).comp
      (contMDiff_const.prodMk contMDiff_id)
  have he := densityWEntropy_eq (S.family.metric (T - τ)) hτ.1 hu
    (hK.positive (T - τ) T has hst hTb x) (hK.mass (T - τ) T has hst hTb x)
  have hN := densityNashEntropy_eq_pointedNashEntropy hK has hst hTb x
  simp only [sub_sub_cancel] at hN
  rw [he, hN]
  have hA := pointedPerelmanEnergy_le S hS hK hg hTb hflow hcarrier hτ
    (Nat.pos_of_ne_zero (NeZero.ne _)) x
  have hm := mul_le_mul_of_nonneg_left hA hτ.1.le
  have hc : τ * ((Module.finrank ℝ E : ℝ) / (2 * τ)) =
      (Module.finrank ℝ E : ℝ) / 2 := by field_simp [ne_of_gt hτ.1]
  rw [hc] at hm
  linarith

/-- The canonical pointed W entropy is nonpositive. -/
theorem pointedWEntropy_nonpos {τ : ℝ} (hτ : τ ∈ Ioc 0 (T - a)) (x : M) :
    densityWEntropy (S.family.metric (T - τ)) τ (fun y => K x T y (T - τ)) ≤ 0 :=
  (pointedWEntropy_le_nashEntropy S hS hK hg hTb hflow hcarrier hτ x).trans
    (pointedNashEntropy_nonpos S hS hK hg hTb hflow hcarrier hτ x)

/-- The physical within-scale derivative of pointed Nash entropy is nonpositive. -/
theorem pointedNashEntropy_derivWithin_nonpos {τ : ℝ}
    (hτ : τ ∈ Ioc 0 (T - a)) (x : M) :
    derivWithin (fun r => pointedNashEntropy S.family.metric K (T - r) T x)
      (Ioc 0 (T - a)) τ ≤ 0 := by
  have hd := pointedNashEntropy_hasDerivWithinAt_scale S hS hK hg hTb hflow hcarrier hτ x
  rw [hd.derivWithin (uniqueDiffOn_Ioc 0 (T - a) τ hτ)]
  exact sub_nonpos.mpr (pointedPerelmanEnergy_le S hS hK hg hTb hflow hcarrier hτ
    (Nat.pos_of_ne_zero (NeZero.ne _)) x)

omit [NeZero (Module.finrank ℝ E)] in
/-- A scalar lower bound at the actual earlier slice gives the sharp lower
bound for the within-scale derivative; the scalar constant may have any sign. -/
theorem le_pointedNashEntropy_derivWithin {τ Rmin : ℝ}
    (hτ : τ ∈ Ioc 0 (T - a)) (x : M)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric (T - τ)) y) :
    Rmin - (Module.finrank ℝ E : ℝ) / (2 * τ) ≤
      derivWithin (fun r => pointedNashEntropy S.family.metric K (T - r) T x)
        (Ioc 0 (T - a)) τ := by
  have hd := pointedNashEntropy_hasDerivWithinAt_scale S hS hK hg hTb hflow hcarrier hτ x
  rw [hd.derivWithin (uniqueDiffOn_Ioc 0 (T - a) τ hτ)]
  apply sub_le_sub_right
  have has : a ≤ T - τ := by linarith [hτ.2]
  have hst : T - τ < T := by linarith [hτ.1]
  exact le_densityPerelmanEnergy_of_scalar_lower (S.family.metric (T - τ)) hτ.1
    ((hK.smooth.contMDiff_spatial has hst hTb).comp
      (contMDiff_const.prodMk contMDiff_id))
    (hK.positive (T - τ) T has hst hTb x) (hK.mass (T - τ) T has hst hTb x) hR

/-- The ordinary scale derivative is nonpositive at strictly interior scales. -/
theorem pointedNashEntropy_deriv_nonpos {τ : ℝ}
    (hτ : τ ∈ Ioo 0 (T - a)) (x : M) :
    deriv (fun r => pointedNashEntropy S.family.metric K (T - r) T x) τ ≤ 0 := by
  have hd := pointedNashEntropy_hasDerivAt_scale S hS hK hTb hτ
    (hflow ⟨by linarith [hτ.2], by linarith [hτ.1]⟩) x
  rw [hd.deriv]
  exact sub_nonpos.mpr (pointedPerelmanEnergy_le S hS hK hg hTb hflow hcarrier
    ⟨hτ.1, hτ.2.le⟩ (Nat.pos_of_ne_zero (NeZero.ne _)) x)

/-- Extending canonical Nash entropy by zero preserves monotonicity on the
closed scale interval, including zero and the earliest-time face. -/
theorem antitoneOn_update_pointedNashEntropy (x : M) :
    AntitoneOn (Function.update
      (fun τ => pointedNashEntropy S.family.metric K (T - τ) T x) 0 0)
      (Icc 0 (T - a)) := by
  classical
  intro r hr s hs hrs
  by_cases hr0 : r = 0
  · subst r
    rw [Function.update_self]
    by_cases hs0 : s = 0
    · subst s
      simp only [Function.update_self, le_refl]
    · rw [Function.update_of_ne hs0]
      exact pointedNashEntropy_nonpos S hS hK hg hTb hflow hcarrier
        ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), hs.2⟩ x
  · have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
    have hspos : 0 < s := hrpos.trans_le hrs
    rw [Function.update_of_ne hr0, Function.update_of_ne hspos.ne']
    exact pointedNashEntropy_antitoneOn_scale S hS hK hg hTb hflow hcarrier
      (Nat.pos_of_ne_zero (NeZero.ne _)) x ⟨hrpos, hr.2⟩ ⟨hspos, hs.2⟩ hrs

end RicciFlow.Bamler.Entropy
