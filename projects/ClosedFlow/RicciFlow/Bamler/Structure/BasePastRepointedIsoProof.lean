/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastBaseChangeTransportChildren

/-!
# Child 5 of (a′): the base pair is the re-pointed limit, shifted

Bamler II, arXiv:2008.09298v2, Theorem 6.40 (limit side) and Lemma 3.4; Bamler III,
arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7123–7131.

For `t₀ = -t(x)` the base pair `BasePast.pair R x hR` is almost always isometric to the
re-pointed limit `(R_{< t(x)}, ν_x)` shifted by `t₀`, with common times `(-∞, 0)`; the top time
`0` of the base pair is the only missing time.

* At `s < 0` the slice of the base pair is the whole shifted slice of `R`
  (`BasePast.kernel_support_eq_univ`), so the slice maps are the support inclusions
  (`ofConjugateHeatFlowSupportSliceIsometry`). With `t₀ = -t(x)` the shifted slices of `R` and
  of `R_{< t(x)}` are the same type and carry the same kernels, so the kernel equation is
  `ofConjugateHeatFlowSupport_map_kernel`.
* Both distinguished probabilities are the backward kernel of `x`, shifted
  (`conjugateHeatKernelOfGreatest_probability`, `parabolicRescale_kernel_apply`, and the time
  relabelling `kernel_sliceCongr`).
* The slice maps undo `BasePast.sliceIso`: both are re-wraps of the identity of `R_t`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped NNReal
universe u
namespace RicciFlow.Bamler.Structure

namespace BasePastRepointed

/-- Relabelling the time of the starting point does not change the backward kernel. -/
theorem kernel_sliceCongr {I : Set ℝ} (F : MetricFlow.{u} I) {s t t' : I} (h : t = t')
    (hst' : s ≤ t') (y : F.Slice t) :
    F.kernel s t' hst' (F.sliceCongr h y) = F.kernel s t (hst'.trans_eq h.symm) y := by
  subst h
  rfl

/-- A point of a time restriction is unchanged by relabelling its time along an equality of
values. -/
theorem spaceTime_restrict_mk_sliceCongr {I J : Set ℝ} (F : MetricFlow.{u} I) (hJI : J ⊆ I)
    (a b : J) (hab : (a : ℝ) = b) (h : (⟨b, hJI b.2⟩ : I) = ⟨a, hJI a.2⟩)
    (v : F.Slice ⟨b, hJI b.2⟩) :
    (⟨a, F.sliceCongr h v⟩ : (F.restrict hJI).SpaceTime) = ⟨b, v⟩ := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  change a = b at hab
  subst hab
  rfl

end BasePastRepointed

open BasePastRepointed

/-- **Child 5 of (a′), proved**: the base pair is almost always isometric to the re-pointed
limit `R_{< t(x)}` shifted by `t₀ = -t(x)`, at every time `s < 0`, by the inverse of
`BasePast.sliceIso`. See `BasePastRepointedIsoStatement`. -/
theorem basePastRepointedIso : BasePastRepointedIsoStatement.{u} := by
  intro R x hR t₀ hx
  obtain rfl : t₀ = -(x.time : ℝ) := by linarith
  have hxle : (x.time : ℝ) ≤ 0 := BasePast.time_nonpos R x hR
  have hsub : Iio (0 : ℝ) ⊆
      parabolicTimes (R.times ∩ Iio (x.time : ℝ)) 1 (-(x.time : ℝ)) := by
    intro s hs
    have hs' : s < 0 := hs
    rw [RowTransport.mem_parabolicTimes_one_iff]
    exact ⟨hR.symm.subset (mem_Iic.mpr (by linarith)), mem_Iio.mpr (by linarith)⟩
  have hfull : ∀ s : Iio (0 : ℝ),
      ((BasePast.kernel R x hR).probability ⟨s, Iio_subset_Iic_self s.2⟩ :
        Measure ((BasePast.flow R x hR).Slice ⟨s, Iio_subset_Iic_self s.2⟩)).support = univ :=
    fun s => BasePast.kernel_support_eq_univ R x hR _ s.2
  refine ⟨{ times := Iio 0
            subset_left := Iio_subset_Iic_self
            subset_right := hsub
            null_left := measure_mono_null
              (fun s (hs : s ∈ Iic (0 : ℝ) \ Iio 0) =>
                (le_antisymm hs.1 (not_lt.mp hs.2) : s = 0)) (measure_singleton 0)
            null_right := measure_mono_null (t := ∅)
              (fun s (hs : s ∈ parabolicTimes (R.times ∩ Iio (x.time : ℝ)) 1 (-(x.time : ℝ)) \
                Iio 0) => (hs.2 (by
                  have h := (RowTransport.mem_parabolicTimes_one_iff.mp hs.1).2
                  rw [mem_Iio] at h ⊢
                  linarith)).elim) measure_empty
            iso :=
              { slice := fun s => ofConjugateHeatFlowSupportSliceIsometry
                  (BasePast.kernel R x hR) ⟨s, Iio_subset_Iic_self s.2⟩ (hfull s)
                map_kernel := fun s r hsr y => ofConjugateHeatFlowSupport_map_kernel
                  (BasePast.kernel R x hR) ⟨s, Iio_subset_Iic_self s.2⟩
                  ⟨r, Iio_subset_Iic_self r.2⟩ hsr y }
            map_probability := ?_ }, fun s hs => hs, ?_⟩
  · intro s
    have hs : (s : ℝ) < 0 := s.2
    let s₁ : parabolicTimes R.times 1 (-(x.time : ℝ)) :=
      ⟨s, BasePast.iic_subset R x hR (Iio_subset_Iic_self s.2)⟩
    let z₁ : parabolicTimes R.times 1 (-(x.time : ℝ)) :=
      ⟨0, BasePast.iic_subset R x hR isGreatest_Iic.1⟩
    have hsz : s₁ ≤ z₁ := hs.le
    have h1 := ofConjugateHeatFlowSupport_map_probability (BasePast.kernel R x hR)
      ⟨s, Iio_subset_Iic_self s.2⟩
    have h2 := (BasePast.flow R x hR).conjugateHeatKernelOfGreatest_probability isGreatest_Iic
      (BasePast.pole R x hR) ⟨s, Iio_subset_Iic_self s.2⟩
    have h3 := R.flow.parabolicRescale_kernel_apply 1 (-(x.time : ℝ)) hsz
      (R.flow.sliceCongr (BasePast.preTime_zero R x hR).symm x.point)
    rw [kernel_sliceCongr R.flow (BasePast.preTime_zero R x hR).symm] at h3
    exact h1.trans (h2.trans h3)
  · intro t t' ht hlt hε v
    have hval : ((parabolicPreTime (⟨t', hsub hε⟩ :
        parabolicTimes (R.times ∩ Iio (x.time : ℝ)) 1 (-(x.time : ℝ)))) : ℝ) = t := by
      rw [coe_parabolicPreTime, NNReal.coe_one, one_pow, div_one, ht]
      ring
    exact spaceTime_restrict_mk_sliceCongr R.flow inter_subset_left _ ⟨t, t.2, hlt⟩ hval _ v

end RicciFlow.Bamler.Structure
