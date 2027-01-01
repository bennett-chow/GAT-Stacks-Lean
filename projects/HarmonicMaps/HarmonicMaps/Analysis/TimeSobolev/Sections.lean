/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Agmon
import DifferentialGeometry.Analysis.Integration.Lp.Curry
import DifferentialGeometry.Analysis.Integration.Measure.EuclideanCoordinates
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import DifferentialGeometry.External.DeGiorgi.SobolevSpace.Witnesses
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Continuous-section stability and original bulk convergence

Actual bulk value and derivative norms control continuous normal sections.
Bulk convergence of the original fields gives time-L2 convergence, without
assuming convergence of prescribed traces.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev.timeH1

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [CompleteSpace X] {T : ℝ}

omit [CompleteSpace X] in
private theorem section_sub (u v : timeH1 X T) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) :
    (u - v).toFun t = u.toFun t - v.toFun t := by
  have hn : (-v).toFun t = -v.toFun t := by
    simpa only [neg_one_smul] using toFun_smul (-1 : ℝ) v ht
  rw [sub_eq_add_neg, toFun_add u (-v) ht, hn, ← sub_eq_add_neg]

private theorem norm_section_sub_sq_le (hT : 0 < T) (u v : timeH1 X T)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖u.toFun t - v.toFun t‖ ^ 2 ≤
      ‖u.toFunL2 - v.toFunL2‖ ^ 2 / T +
        2 * ‖u.toFunL2 - v.toFunL2‖ * ‖u.deriv - v.deriv‖ := by
  have h := (u - v).agmon_inequality hT ht
  have hv : (u - v).toFunL2 = u.toFunL2 - v.toFunL2 :=
    (toTimeL2 X T).map_sub u v
  have hd : (u - v).deriv = u.deriv - v.deriv :=
    (timeDeriv X T).map_sub u v
  rwa [section_sub u v ht, hv, hd] at h

/-- Strong convergence of the actual L2 values and L2 derivatives implies
uniform convergence of the canonical continuous sections on the entire time
interval. No initial-trace convergence or finite-dimensional target is assumed. -/
theorem tendstoUniformlyOn_toFun_of_tendsto_L2_deriv
    {ι : Type*} {l : Filter ι} {u : ι → timeH1 X T} {v : timeH1 X T}
    (hT : 0 < T)
    (hu : Tendsto (fun i => (u i).toFunL2) l (𝓝 v.toFunL2))
    (hd : Tendsto (fun i => (u i).deriv) l (𝓝 v.deriv)) :
    TendstoUniformlyOn (fun i => (u i).toFun) v.toFun l (Icc (0 : ℝ) T) := by
  have ha : Tendsto (fun i => ‖(u i).toFunL2 - v.toFunL2‖) l (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, norm_zero] using (hu.sub (tendsto_const_nhds (x := v.toFunL2))).norm
  have hb : Tendsto (fun i => ‖(u i).deriv - v.deriv‖) l (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, norm_zero] using (hd.sub (tendsto_const_nhds (x := v.deriv))).norm
  have hbound : Tendsto (fun i => ‖(u i).toFunL2 - v.toFunL2‖ ^ 2 / T +
      2 * ‖(u i).toFunL2 - v.toFunL2‖ * ‖(u i).deriv - v.deriv‖)
      l (𝓝 (0 : ℝ)) := by
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_div,
      mul_zero, zero_add] using
      ((ha.pow 2).div_const T).add ((ha.const_mul 2).mul hb)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hsmall := hbound.eventually (gt_mem_nhds (sq_pos_of_pos hε))
  filter_upwards [hsmall] with i hi
  intro t ht
  rw [dist_comm, dist_eq_norm]
  have hpoint := norm_section_sub_sq_le hT (u i) v ht
  nlinarith [norm_nonneg ((u i).toFun t - v.toFun t)]

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev.timeH1
end

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "E'" => EuclideanSpace ℝ (Fin (d + 1))
local notation "H" => Lp ℝ 2 (volume : Measure E)

local instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
local instance : SecondCountableTopology H := Lp.SecondCountableTopology

/-- The norm of an actual time-L2 family agreeing with the literal slices is
bounded by the original full-space L2 norm. No continuity, Sobolev regularity,
or prescribed trace values are assumed. -/
theorem _root_.DifferentialGeometry.Analysis.Parabolic.TimeSobolev.norm_timeL2_le_bulk_of_ae_slices
    {f : E' → ℝ} (hf : MemLp f 2 (volume : Measure E'))
    {T : ℝ} (U : timeL2 H T)
    (hU : ∀ᵐ t ∂timeMeasure T, (U t : E → ℝ) =ᵐ[volume]
      fun y => f ((EuclideanSpace.finSuccEquivProd d).symm (t, y))) :
    ‖U‖ ≤ (eLpNorm f 2 (volume : Measure E')).toReal := by
  let e := EuclideanSpace.finSuccEquivProd d
  have he : MeasurePreserving e.toHomeomorph.toMeasurableEquiv volume
      ((volume : Measure ℝ).prod (volume : Measure E)) :=
    EuclideanSpace.measurePreserving_finSuccEquivProd d
  have hes : MeasurePreserving e.symm
      ((volume : Measure ℝ).prod (volume : Measure E)) volume := he.symm
  let fprod : ℝ × E → ℝ := fun z => f (e.symm z)
  have hprod : MemLp fprod 2 ((volume : Measure ℝ).prod (volume : Measure E)) :=
    hf.comp_measurePreserving hes
  obtain ⟨Q, hQ, hQnorm⟩ := Lp.exists_curry
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (hprod.toLp fprod)
  have hQactual : ∀ᵐ t ∂(volume : Measure ℝ), (Q t : E → ℝ) =ᵐ[volume]
      fun y => f (e.symm (t, y)) := by
    filter_upwards [hQ, Measure.ae_ae_of_ae_prod hprod.coeFn_toLp] with t ht hft
    exact ht.trans hft
  have hQr : MemLp (fun t : ℝ => Q t) 2 (timeMeasure T) :=
    (Lp.memLp Q).mono_measure Measure.restrict_le_self
  have hUQ : U = hQr.toLp (fun t : ℝ => Q t) := by
    apply Lp.ext
    filter_upwards [hU, ae_restrict_of_ae hQactual, hQr.coeFn_toLp] with t hut hqt hrt
    rw [hrt]
    exact Lp.ext (hut.trans hqt.symm)
  calc
    ‖U‖ = (eLpNorm (fun t : ℝ => Q t) 2 (timeMeasure T)).toReal := by
      rw [hUQ, Lp.norm_toLp]
    _ ≤ (eLpNorm (fun t : ℝ => Q t) 2 (volume : Measure ℝ)).toReal :=
      ENNReal.toReal_mono (Lp.eLpNorm_ne_top Q)
        (eLpNorm_mono_measure _ Measure.restrict_le_self)
    _ = ‖Q‖ := (Lp.norm_def Q).symm
    _ = ‖hprod.toLp fprod‖ := hQnorm
    _ = (eLpNorm fprod 2
        ((volume : Measure ℝ).prod (volume : Measure E))).toReal := Lp.norm_toLp _ _
    _ = (eLpNorm f 2 (volume : Measure E')).toReal := by
      congr 1
      exact eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hes
end

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "E'" => EuclideanSpace ℝ (Fin (d + 1))
local notation "H" => Lp ℝ 2 (volume : Measure E)

/-- Actual bulk L2 convergence gives strong time-L2 convergence for sections
with the corresponding a.e. slice identities. No trace convergence is assumed. -/
theorem tendsto_timeL2_of_tendsto_eLpNorm_of_ae_slices
    {ι : Type*} {l : Filter ι} {T : ℝ} {f : ι → E' → ℝ} {g : E' → ℝ}
    (hf : ∀ i, MemLp (f i) 2 (volume : Measure E'))
    (hg : MemLp g 2 (volume : Measure E'))
    {U : ι → timeL2 H T} {V : timeL2 H T}
    (hU : ∀ i, ∀ᵐ t ∂timeMeasure T, (U i t : E → ℝ) =ᵐ[volume]
      fun y => f i ((EuclideanSpace.finSuccEquivProd d).symm (t, y)))
    (hV : ∀ᵐ t ∂timeMeasure T, (V t : E → ℝ) =ᵐ[volume]
      fun y => g ((EuclideanSpace.finSuccEquivProd d).symm (t, y)))
    (hlim : Tendsto (fun i => eLpNorm (f i - g) 2 (volume : Measure E')) l (𝓝 0)) :
    Tendsto U l (𝓝 V) := by
  have hbound (i : ι) : ‖U i - V‖ ≤
      (eLpNorm (f i - g) 2 (volume : Measure E')).toReal := by
    apply norm_timeL2_le_bulk_of_ae_slices ((hf i).sub hg) (U i - V)
    filter_upwards [Lp.coeFn_sub (U i) V, hU i, hV] with t ht hut hvt
    rw [ht]
    exact (Lp.coeFn_sub (U i t) (V t)).trans (hut.sub hvt)
  have hreal : Tendsto (fun i => (eLpNorm (f i - g) 2
      (volume : Measure E')).toReal) l (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun i => norm_nonneg _) hbound hreal

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev
end
