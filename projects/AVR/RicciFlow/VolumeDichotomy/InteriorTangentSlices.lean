/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CMZInteriorRescaling
import RicciFlow.VolumeDichotomy.TangentGoodSourceGeometry

/-! Actual simultaneous choice of a negative tangent time and original good
slices. The choices retain the genuine correspondence and native kernels;
no smooth comparison or volume hypothesis is among the selection data. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Bundle Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- A retained tangent time whose original physical source slices all have
local dimension four. The actual source-to-tangent correspondence is kept. -/
structure SelectedInteriorTangentSlices {h b : ℝ} (Q : MetricFlowPair.{u} (Iic h))
    (hfull : Q.times = Iic h) (hb : b < h)
    (z : (closedLimitInteriorPast Q hfull hb).Slice ⟨0, by simp⟩)
    (T : MetricFlowPair.{u} (Iic (0 : ℝ))) (scale : ℕ → ℝ≥0) [∀ n, NeZero (scale n)] where
  subseq : ℕ → ℕ
  strict : StrictMono subseq
  time : ℝ
  negative : time < 0
  mem_times : ∀ o, time ∈ (interiorTangentSourceFamily Q hfull hb z T scale subseq o).times
  native_mem_times : ∀ n, time ∈
    ((closedLimitInteriorPast Q hfull hb).rescaledPointedPair
      ⟨0, by simp⟩ z (scale (subseq n))).times
  physical_good : ∀ n, ∀ x : (closedLimitStrictPast Q hfull).Slice
      (interiorRescaledPhysicalTime Q hfull hb z (scale (subseq n))
        ⟨time,native_mem_times n⟩),
    (closedLimitStrictPast Q hfull).HasLocalDimension
      ⟨interiorRescaledPhysicalTime Q hfull hb z (scale (subseq n))
        ⟨time,native_mem_times n⟩,x⟩ 4
  physical_tendsto : Tendsto (fun n => b+time/(scale (subseq n) : ℝ)^2) atTop (𝓝 b)
  correspondence : Correspondence.{u, u}
    (fun o => (interiorTangentSourceFamily Q hfull hb z T scale subseq o).flow) (Iic 0)
  complete : ∀ t, CompleteSpace (correspondence.Space t)
  separable : ∀ t, SeparableSpace (correspondence.Space t)
  convergence : ConvergesWithinOnCompacts
    (interiorTangentSourceFamily Q hfull hb z T scale subseq) correspondence {time}

/-- Native tangent convergence and a.e. original good times produce all the
selection data, including complete and separable comparison slices. -/
theorem exists_selectedInteriorTangentSlices
    {h b : ℝ} (Q : MetricFlowPair.{u} (Iic h)) (hfull : Q.times = Iic h) (hb : b < h)
    (z : (closedLimitInteriorPast Q hfull hb).Slice ⟨0, by simp⟩)
    (T : MetricFlowPair.{u} (Iic (0 : ℝ))) (hT : T.times = Iic 0)
    (scale : ℕ → ℝ≥0) [∀ n, NeZero (scale n)]
    (hscale : Tendsto (fun n => (scale n : ℝ)) atTop atTop)
    (htangent : (closedLimitInteriorPast Q hfull hb).IsTangentFlowAlong
      ⟨0, by simp⟩ z T scale)
    (hgood : ∀ᵐ t : ℝ, ∀ ht : t < h,
      ∀ x : (closedLimitStrictPast Q hfull).Slice ⟨t,ht⟩,
        (closedLimitStrictPast Q hfull).HasLocalDimension ⟨⟨t,ht⟩,x⟩ 4) :
    Nonempty (SelectedInteriorTangentSlices Q hfull hb z T scale) := by
  let good : Set ℝ := {t | ∀ ht : t < h,
    ∀ x : (closedLimitStrictPast Q hfull).Slice ⟨t,ht⟩,
      (closedLimitStrictPast Q hfull).HasLocalDimension ⟨⟨t,ht⟩,x⟩ 4}
  have hgoodnull : volume (Iio h \ good) = 0 := by
    apply measure_mono_null _ (ae_iff.mp hgood)
    intro t ht
    exact ht.2
  obtain ⟨C,hCc,hCs,κ,hκ,s,-,hs,hmem,hgoodκ,htime,hconv⟩ :=
    exists_physical_good_tangent_time hb (closedLimitInteriorPast Q hfull hb)
      z T hT scale hscale htangent good hgoodnull
  refine ⟨{
    subseq := κ
    strict := hκ
    time := s
    negative := hs
    mem_times := hmem
    native_mem_times := fun n => hmem (some n)
    physical_good := ?_
    physical_tendsto := htime
    correspondence := C.reindex (Option.map κ)
    complete := hCc
    separable := hCs
    convergence := hconv }⟩
  intro n x
  have hi := hgoodκ n
  have he := interiorRescaledPhysicalTime_coe Q hfull hb z (scale (κ n))
    ⟨s,hmem (some n)⟩
  rw [← he] at hi
  exact hi _ x

namespace SelectedInteriorTangentSlices
variable {h b : ℝ} {Q : MetricFlowPair.{u} (Iic h)} {hfull : Q.times = Iic h} {hb : b < h}
  {z : (closedLimitInteriorPast Q hfull hb).Slice ⟨0, by simp⟩}
  {T : MetricFlowPair.{u} (Iic (0 : ℝ))} {scale : ℕ → ℝ≥0} [∀ n, NeZero (scale n)]
  (S : SelectedInteriorTangentSlices Q hfull hb z T scale)

/-- The genuine normalized source family selected above. -/
abbrev family := interiorTangentSourceFamily Q hfull hb z T scale S.subseq

/-- Its physical source times in the original strict-past flow. -/
def physicalTime (n : ℕ) : Iio h :=
  interiorRescaledPhysicalTime Q hfull hb z (scale (S.subseq n))
    ⟨S.time,S.native_mem_times n⟩

/-- The actual complete unscaled source models, produced from intrinsicness. -/
def original (hint : ∀ t, (closedLimitStrictPast Q hfull).IsIntrinsicAt t) (n : ℕ) :=
  interiorOriginalSourceRealization Q hfull hb z (scale (S.subseq n))
    ⟨S.time,S.native_mem_times n⟩ (S.physical_good n) (hint _)

/-- The same actual source models with metric multiplied by the native c². -/
def normalized (hint : ∀ t, (closedLimitStrictPast Q hfull).IsIntrinsicAt t) (n : ℕ) :=
  interiorScaledSourceRealization Q hfull hb z (scale (S.subseq n))
    ⟨S.time,S.native_mem_times n⟩ (S.physical_good n) (hint _)

end SelectedInteriorTangentSlices
end RicciFlow.VolumeDichotomy
