/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.InteriorTangentSlices
import RicciFlow.VolumeDichotomy.ClosedTangentPresentedExistence

/-! # Retained interior times in the prescribed closed tangent correspondence -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry Bamler Bamler.MetricFlow
open Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Topology ENNReal NNReal Manifold ContDiff
universe u
namespace RicciFlow.VolumeDichotomy

/-- Select a single good physical time and a strict sequence inside the specified comparison.
Its embeddings are literally the corresponding reindexed embeddings. -/
theorem exists_selected_slices_on_prescribed_correspondence
    {h b : ℝ} (Q : MetricFlowPair.{u} (Iic h)) (hfull : Q.times = Iic h) (hb : b < h)
    (z : (closedLimitInteriorPast Q hfull hb).Slice ⟨0, by simp⟩)
    (T : MetricFlowPair.{u} (Iic (0 : ℝ))) (hT : T.times = Iic 0)
    (scale : ℕ → ℝ≥0) [∀ n, NeZero (scale n)]
    (hscale : Tendsto (fun n => (scale n : ℝ)) atTop atTop)
    (C : Correspondence.{u, u}
      (fun o => (standardTangentFamily (closedLimitInteriorPast Q hfull hb) z T scale o).flow)
      (Iic 0)) (hCc : ∀ t, CompleteSpace (C.Space t)) (hCs : ∀ t, SeparableSpace (C.Space t))
    (conv : ConvergesWithinOnCompacts
      (standardTangentFamily (closedLimitInteriorPast Q hfull hb) z T scale) C ∅)
    (hgood : ∀ᵐ t : ℝ, ∀ ht : t < h,
      ∀ x : (closedLimitStrictPast Q hfull).Slice ⟨t,ht⟩,
        (closedLimitStrictPast Q hfull).HasLocalDimension ⟨⟨t,ht⟩,x⟩ 4) :
    ∃ S : SelectedInteriorTangentSlices Q hfull hb z T scale,
      S.time ∈ Ioo (-2 : ℝ) (-1) ∧ S.correspondence = C.reindex (Option.map S.subseq) := by
  let good : Set ℝ := {t | ∀ ht : t < h,
    ∀ x : (closedLimitStrictPast Q hfull).Slice ⟨t,ht⟩,
      (closedLimitStrictPast Q hfull).HasLocalDimension ⟨⟨t,ht⟩,x⟩ 4}
  have hgoodnull : volume (Iio h \ good) = 0 := by
    apply measure_mono_null _ (ae_iff.mp hgood)
    intro t ht
    exact ht.2
  let G := closedLimitInteriorPast Q hfull hb
  obtain ⟨κ,hκ,s,hsi,hs,havoid,hconv⟩ := exists_negative_retained_parabolic_good_time
    (standardTangentFamily G z T scale) C ordConnected_Iic conv
    (fun _ => Iio h) (fun _ => good) scale (fun n => -((scale n : ℝ)^2*b))
    (fun _ => hgoodnull) (by norm_num : (-2 : ℝ) < -1) (by norm_num : (-1 : ℝ) ≤ 0)
    (fun _ ht => ht.2.le.trans (by norm_num))
  have hmem (o : Option ℕ) : s ∈ (standardTangentFamily G z T scale (o.map κ)).times := by
    cases o with
    | none => change s ∈ T.times; rw [hT]; exact hs.le
    | some n => exact standardTangentFamily_source_mem_times G z T scale hs (κ n)
  have hgoodκ (n : ℕ) : b+s/(scale (κ n) : ℝ)^2 ∈ good := by
    have hdom : s ∈ parabolicTimes (Iio h) (scale (κ n)) (-((scale (κ n) : ℝ)^2*b)) := by
      change (s-(-((scale (κ n) : ℝ)^2*b)))/(scale (κ n) : ℝ)^2 < h
      rw [normalizedPast_old_time]
      have hd := div_neg_of_neg_of_pos hs (sq_scale_pos (c := scale (κ n)))
      linarith
    simpa only [normalizedPast_old_time] using havoid (κ n) hdom
  have htime : Tendsto (fun n => b+s/(scale (κ n) : ℝ)^2) atTop (𝓝 b) := by
    have hp : Tendsto (fun n => (scale (κ n) : ℝ)^2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp (hscale.comp hκ.tendsto_atTop)
    simpa only [add_zero] using tendsto_const_nhds.add (hp.const_div_atTop s)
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
    convergence := hconv },hsi,rfl⟩
  intro n x
  have hi := hgoodκ n
  have he := interiorRescaledPhysicalTime_coe Q hfull hb z (scale (κ n))
    ⟨s,hmem (some n)⟩
  rw [← he] at hi
  exact hi _ x

namespace ClosedInteriorPresentedTangent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h b L : ℝ} {Q : MetricFlowPair.{u} (Iic h)} {full : Q.times = Iic h} {hb : b < h}
  {z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩}

/-- Keep the ambient slice spaces and embeddings from the original closed tangent
presentation when choosing a retained negative time. The heterogeneous equality only
accounts for the two representations of the same rescaled source family. -/
theorem exists_retained_slices_on_presentation
    (X : ClosedInteriorPresentedTangent (E := E) (N := N) Q full hb z L)
    (good : ∀ᵐ t : ℝ, ∀ ht : t < h, ∀ x : (closedLimitStrictPast Q full).Slice ⟨t,ht⟩,
      (closedLimitStrictPast Q full).HasLocalDimension ⟨⟨t,ht⟩,x⟩ 4) :
    letI := X.scale_nonzero
    ∃ S : SelectedInteriorTangentSlices Q full hb z X.tangent X.scale,
      S.time ∈ Ioo (-2 : ℝ) (-1) ∧
        HEq S.correspondence (X.comparison.reindex (Option.map S.subseq)) := by
  let := X.scale_nonzero
  let G := closedLimitInteriorPast Q full hb
  let original := varyingFamily (fun n => closedTangentSourcePair G z (X.scale n)) X.tangent
  let F (o : Option ℕ) : MetricFlowPair.{u} (Iic 0) :=
    equalAmbientPair (original o) (by cases o <;> rfl)
  have originalConv : ConvergesWithinOnCompacts F X.comparison ∅ :=
    convergesWithinOnCompacts_equalAmbient original X.comparison (fun o => by cases o <;> rfl)
      X.converges
  have transport (K : Option ℕ → MetricFlowPair.{u} (Iic 0)) (eq : F = K) :
      ∃ C : Correspondence.{u, u} (fun o => (K o).flow) (Iic 0),
        (∀ κ : ℕ → ℕ, HEq (C.reindex (Option.map κ)) (X.comparison.reindex (Option.map κ))) ∧
        (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, SeparableSpace (C.Space t)) ∧
        ConvergesWithinOnCompacts K C ∅ := by
    subst K
    exact ⟨X.comparison,fun _ => HEq.rfl,X.complete,X.separable,originalConv⟩
  have family : F = standardTangentFamily G z X.tangent X.scale := by
    funext o
    cases o <;> rfl
  obtain ⟨C,same,complete,sep,conv⟩ := transport _ family
  obtain ⟨S,band,selected⟩ := exists_selected_slices_on_prescribed_correspondence Q full hb z
    X.tangent X.all_times X.scale X.scale_tendsto C complete sep conv good
  exact ⟨S,band,(heq_of_eq selected).trans (same S.subseq)⟩

end ClosedInteriorPresentedTangent
end RicciFlow.VolumeDichotomy
