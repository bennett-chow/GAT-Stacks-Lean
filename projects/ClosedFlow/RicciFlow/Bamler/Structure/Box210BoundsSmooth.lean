/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Entropy.NashUniformInterval
import RicciFlow.Bamler.Structure.ExponentialPotential
import RicciFlow.Geometry.Flow.RicciFlow.ScalarLowerBoundOn

/-! # The two smooth bounds on the Nash potential from a Nash floor

Bamler I, arXiv:2008.07093v3, Theorem 7.1 (`Thm_HK_Linfty_bound`) and `Lem_lower_scal`, with
Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Prop_L_infty_HK_bound` (l.1981) and
`Prop_int_ealphaf` (l.2192), as used in the proof of `Thm_NN_in_limit` (a) (l.5283–5291).

`kernelPotential_bounds_of_nashFloor`: on a compact Ricci flow over `J` with `[a, t] ⊆ J`,
`a + c ≤ s < t` and `c > 0`, a Nash floor `𝒩_{x,t}(t - s) ≥ -Y` gives, with `τ = t - s`,

* `f ≥ -(log kernelBound(n, nτ/(2c)) + Y + (n/2) log 4π)` everywhere on the slice `s`;
* `∫ e^{f/2} dν_{x,t;s} ≤ e^{(n + nτ/(2c))/2}`,

where `f = kernelPotential`. Both constants depend only on `n`, `c`, `τ` and `Y`. The scalar
curvature lower bound `R(·, s) ≥ -n/(2(s - a)) ≥ -n/(2c)` comes from `Lem_lower_scal` on `[a, s]`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.HeatKernelBootstrap
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **The scalar lower bound at a slice with past room `c`** (Bamler I, `Lem_lower_scal`):
`R(·, s) ≥ -n/(2c)` when the flow is defined on `[a, s]` and `a + c ≤ s`. -/
theorem scalar_ge_of_past_room {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J) {a s c : ℝ} (hc : 0 < c)
    (has : a + c ≤ s) (hwin : Icc a s ⊆ J) (y : M) :
    -(Module.finrank ℝ E : ℝ) / (2 * c) ≤ metricScalarAt (g s) y := by
  have has' : a < s := by linarith
  have h := (hflow.mono hwin).scalar_lower_bound_csInf ordConnected_Icc bddBelow_Icc
    (right_mem_Icc.2 has'.le) (by rw [csInf_Icc has'.le]; exact has') y
  rw [csInf_Icc has'.le] at h
  refine le_trans ?_ h
  have hn : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left hn (by positivity) (by linarith)

/-- **The two smooth bounds on the Nash potential from a Nash floor** (Bamler III,
`Prop_L_infty_HK_bound` and `Prop_int_ealphaf`). -/
theorem kernelPotential_bounds_of_nashFloor {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    {K : KernelFunction M} (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K) {a s t c Y : ℝ} (hc : 0 < c) (has : a + c ≤ s)
    (hst : s < t) (hwin : Icc a t ⊆ J) (x : M)
    (hN : -Y ≤ pointedNashEntropy g K s t x) :
    (∀ y, -(Real.log (kernelBound (Module.finrank ℝ E)
          ((Module.finrank ℝ E : ℝ) / (2 * c) * (t - s))) + Y +
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi)) ≤
        kernelPotential g K s t x y) ∧
      ∫ y, Real.exp (kernelPotential g K s t x y / 2) ∂conjugateKernelMeasure g K t x s ≤
        Real.exp (((Module.finrank ℝ E : ℝ) +
          (t - s) * ((Module.finrank ℝ E : ℝ) / (2 * c))) * (1 / 2)) := by
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hndef
  have hnpos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hn : 0 < n := by rw [hndef]; exact_mod_cast hnpos
  have hτ : 0 < t - s := sub_pos.2 hst
  have hst' : Icc s t ⊆ J := fun r hr => hwin ⟨by linarith [hr.1], hr.2⟩
  have hR : ∀ y, -n / (2 * c) ≤ metricScalarAt (g s) y := fun y =>
    scalar_ge_of_past_room hflow hc has (fun r hr => hwin ⟨hr.1, hr.2.trans hst.le⟩) y
  have hκ : max 0 (-(-n / (2 * c)) * (t - s)) = n / (2 * c) * (t - s) := by
    rw [neg_div, neg_neg]
    exact max_eq_right (by positivity)
  have hKs := hK s t hst hst'
  refine ⟨fun y => ?_, ?_⟩
  · have hle := kernel_le_entropy_normalized_on hflow hK hst hst' hnpos (-n / (2 * c)) hR x y
    rw [hκ] at hle
    set kb := kernelBound (Module.finrank ℝ E) (n / (2 * c) * (t - s)) with hkb
    have hkb0 : 0 < kb := kernelBound_pos hnpos (by positivity)
    have hpos : 0 < K x t y s := hKs.positive s t le_rfl hst le_rfl x y
    have hp : 0 < (t - s) ^ (n / 2) := Real.rpow_pos_of_pos hτ _
    have hlog := Real.log_le_log hpos hle
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_div hkb0.ne' hp.ne', Real.log_rpow hτ] at hlog
    have h4 : Real.log (4 * Real.pi * (t - s)) = Real.log (4 * Real.pi) + Real.log (t - s) :=
      Real.log_mul (by positivity) hτ.ne'
    unfold kernelPotential
    rw [← hndef, h4]
    nlinarith
  · let D := RealTimeInterval.closed s t hst.le
    let S : SolutionOn (I := I) (M := M) D := { base := { metric := g } }
    have hS : IsSolutionOn S :=
      (hflow.mono hst').isSolutionOn_of_ordConnected ordConnected_Icc hst (fun _ h => h)
    have hg : MetricFamilyLocallySmoothOn g s t :=
      metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hst'
    have h := integral_exp_kernelPotential_le S hS (fun _ h => h) hg hKs le_rfl hst le_rfl x
      (α := 1 / 2) ⟨by norm_num, le_rfl⟩ (fun y => hR y)
    have hfun : (fun y => Real.exp (kernelPotential g K s t x y / 2)) =
        fun y => Real.exp (1 / 2 * kernelPotential S.base.metric K s t x y) := by
      funext y
      congr 1
      ring
    rw [hfun]
    refine h.trans (le_of_eq ?_)
    congr 1
    ring

end RicciFlow.Bamler.Structure
