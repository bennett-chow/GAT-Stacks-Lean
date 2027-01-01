/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.ChartJetObservation
import RicciFlow.Geometry.Manifold.ParameterDerivatives
import RicciFlow.Analysis.Calculus.SpatialJetTimeDerivative
import DifferentialGeometry.Analysis.Calculus.ContinuousMapDerivative
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Time derivatives in the actual finite chart observation space

A joint C^(m+1) time family has a genuine derivative in the existing finite
product of compact-core continuous-map spaces. Its derivative is the actual
spatial observation of the ordinary time derivative. No compatible-jet
completion or strengthened all-order input regularity is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology Manifold
namespace ChartedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [I.Boundaryless] [IsManifold I ∞ M] in
private theorem time_slice_contMDiff {T : Set ℝ} {f : ℝ → M → ℝ} {m : ℕ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) m (Function.uncurry f) (T ×ˢ univ))
    {t : ℝ} (ht : t ∈ T) : ContMDiff I 𝓘(ℝ, ℝ) m (f t) := by
  rw [← contMDiffOn_univ]
  exact hf.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
    (fun _ _ => ⟨ht, mem_univ _⟩)

/-- Actual finite chart observations along a time family. The value outside the
stated time set is zero only to give a total map into the observation space. -/
def finiteChartJetCurve {ι : Type*} (K : ι → CompactPreferredChartCore I M)
    (m : ℕ) (T : Set ℝ) (f : ℝ → M → ℝ)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) m (Function.uncurry f) (T ×ˢ univ))
    (t : ℝ) : FiniteChartJetSpace K m := by
  classical
  exact if ht : t ∈ T then finiteChartJetObservation K m (f t) (time_slice_contMDiff hf ht) else 0

/-- On the stated time set the curve is the observation of the actual scalar function. -/
theorem finiteChartJetCurve_eq {ι : Type*} (K : ι → CompactPreferredChartCore I M)
    (m : ℕ) (T : Set ℝ) (f : ℝ → M → ℝ)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) m (Function.uncurry f) (T ×ˢ univ))
    {t : ℝ} (ht : t ∈ T) (hft : ContMDiff I 𝓘(ℝ, ℝ) m (f t)) :
    finiteChartJetCurve K m T f hf t = finiteChartJetObservation K m (f t) hft := by
  simp only [finiteChartJetCurve, dite_eq_left ht]

omit [I.Boundaryless] in
private theorem time_chart_contDiffOn {T : Set ℝ} {f : ℝ → M → ℝ} {m : ℕ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) m (Function.uncurry f) (T ×ˢ univ))
    (a : M) : ContDiffOn ℝ m (fun p : ℝ × E => f p.1 ((extChartAt I a).symm p.2))
      (T ×ˢ (extChartAt I a).target) := by
  have h := hf.comp (contMDiffOn_fst.prodMk
    ((contMDiffOn_extChartAt_symm (I := I) (n := m) a).comp contMDiffOn_snd
      (show MapsTo Prod.snd (T ×ˢ (extChartAt I a).target)
        (extChartAt I a).target from fun _ hp => hp.2)))
    (show MapsTo (fun p : ℝ × E => (p.1, (extChartAt I a).symm p.2))
      (T ×ˢ (extChartAt I a).target) (T ×ˢ univ) from fun _ hp => ⟨hp.1, mem_univ _⟩)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h.contDiffOn

/-- Joint finite regularity gives continuity of the actual finite observation curve. -/
theorem continuousOn_finiteChartJetCurve {ι : Type*}
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) (T : Set ℝ) (f : ℝ → M → ℝ)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) m (Function.uncurry f) (T ×ˢ univ)) :
    ContinuousOn (finiteChartJetCurve K m T f hf) T := by
  rw [continuousOn_pi]
  intro i
  rw [continuousOn_pi]
  intro q
  apply ContinuousMap.continuousOn_of_continuousOn_uncurry
  have hc := ((time_chart_contDiffOn hf (K i).center).iteratedFDeriv_snd
    (G := fun t x => f t ((extChartAt I (K i).center).symm x))
    (isOpen_extChartAt_target (K i).center) q.val (m := 0)
    (by exact_mod_cast (show 0 + q.val ≤ m by omega))).continuousOn
  have hh := hc.comp (continuousOn_fst.prodMk
    (continuous_subtype_val.comp_continuousOn continuousOn_snd))
    (show MapsTo (fun p : ℝ × (K i).carrier => (p.1, p.2.val))
      (T ×ˢ univ) (T ×ˢ (extChartAt I (K i).center).target) from
      fun _ hp => ⟨hp.1, (K i).subset_target (Subtype.property _)⟩)
  apply hh.congr
  intro p hp
  change (finiteChartJetCurve K m T f hf p.1 i q) p.2 = _
  simp only [finiteChartJetCurve, dite_eq_left hp.1, finiteChartJetObservation]
  rfl

omit [I.Boundaryless] in
/-- A joint C^(m+1) family has an actual time derivative jointly C^m on an open time slab. -/
theorem contMDiffOn_time_derivative {T : Set ℝ} (hT : IsOpen T)
    {f : ℝ → M → ℝ} (m : ℕ)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (m + 1 : ℕ)
      (Function.uncurry f) (T ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) m
      (fun p : ℝ × M => deriv (fun t => f t p.2) p.1) (T ×ˢ univ) := by
  intro p hp
  have hd := (hf.contMDiffAt ((hT.prod isOpen_univ).mem_nhds hp)).fderiv_fst
    (m := m) (by simp)
  exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contMDiff.contMDiffAt.comp
    p hd).contMDiffWithinAt

/-- The observation curve has the derivative given by the actual time derivative.
For a finite core family this is the derivative in the existing Banach space. -/
theorem hasDerivAt_finiteChartJetCurve {ι : Type*}
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) {T : Set ℝ} (hT : IsOpen T)
    (f : ℝ → M → ℝ)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (m + 1 : ℕ)
      (Function.uncurry f) (T ×ˢ univ)) {t : ℝ} (ht : t ∈ T) :
    HasDerivAt
      (finiteChartJetCurve K m T f (hf.of_le (by simp)))
      (finiteChartJetCurve K m T (fun r x => deriv (fun u => f u x) r)
        (contMDiffOn_time_derivative hT m hf) t) t := by
  let D : ℝ → M → ℝ := fun r x => deriv (fun u => f u x) r
  have hD := contMDiffOn_time_derivative hT m hf
  have hDc := continuousOn_finiteChartJetCurve K m T D hD
  apply (hasDerivAt_pi (𝕜 := ℝ) (E' := fun i => (q : Fin (m + 1)) →
    C((K i).carrier, ContinuousMultilinearMap ℝ (fun _ : Fin q.val => E) ℝ))).mpr
  intro i
  apply (hasDerivAt_pi (𝕜 := ℝ)
    (E' := fun q : Fin (m + 1) =>
      C((K i).carrier, ContinuousMultilinearMap ℝ (fun _ : Fin q.val => E) ℝ))).mpr
  intro q
  apply ContinuousMap.hasDerivAt_of_hasDerivAt_apply
    (f' := fun r => finiteChartJetCurve K m T D hD r i q)
  · exact (continuous_apply q).continuousAt.comp
      ((continuous_apply i).continuousAt.comp (hDc.continuousAt (hT.mem_nhds ht)))
  · filter_upwards [hT.mem_nhds ht] with r hr
    intro y
    have hh := RicciFlow.Analysis.Calculus.hasDerivAt_iteratedFDeriv_spatial hT
      (isOpen_extChartAt_target (K i).center) q.val
      (f := fun p : ℝ × E => f p.1 ((extChartAt I (K i).center).symm p.2))
      ((time_chart_contDiffOn hf (K i).center).of_le
        (by exact_mod_cast (show q.val + 1 ≤ m + 1 by omega)))
      hr ((K i).subset_target y.property)
    have he : (finiteChartJetCurve K m T D hD r i q) y =
        iteratedFDeriv ℝ q.val
          (fun x => deriv (fun u => f u ((extChartAt I (K i).center).symm x)) r) y.val := by
      simp only [finiteChartJetCurve, dite_eq_left hr, finiteChartJetObservation, D]
      rfl
    rw [he]
    apply hh.congr_of_eventuallyEq
    filter_upwards [hT.mem_nhds hr] with u hu
    simp only [finiteChartJetCurve, dite_eq_left hu, finiteChartJetObservation]
    rfl

end ChartedSpace
