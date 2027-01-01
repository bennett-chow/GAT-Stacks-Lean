/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCompleteSliceKernelOnCommonTrajectories
import RicciFlow.VolumeDichotomy.ClosedSolitonModelFromCoherentRegularHeat
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientAtlas
import RicciFlow.VolumeDichotomy.TangentRetainedRegularity

/-! # The prescribed negative tangent action from the two physical kernel densities -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold Topology NNReal ENNReal ContDiff
universe u v
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- The normalized tangent model at physical age one, with the original kernels at
every pole. For each pair of earlier times the two distinguished laws live on a
single trajectory space. Equality of the age-squared ordinary and distinguished
densities there is only tested at dense later poles and strictly positive lags. -/
theorem original_soliton_model_from_regular_trajectory_densities (full : Q.times = Iic 0) :
    let T := Q.times ∩ Iio (0 : ℝ)
    let S := P.originalOpenPairs none
    let o (s : T) : S.times := ⟨s,s.2.2,s.2.1⟩
    let n := 4
    let i (s : T) := SliceManifold.toSlice (F := S.flow) (n := n) (o s).2
    let F := tangentNegativeFlow Q
    let ord : S.times.OrdConnected := (P.originalOpenPairs_times full none).symm ▸ ordConnected_Iio
    let d := nonterminalDensity ord S.conjugate
    let base : T := ⟨-1,full.ge (mem_Iic.mpr (by norm_num)),by norm_num⟩
    ∀ (D : (s t : T) → F.Slice s ≃ F.Slice t)
      (_ : ∀ s t x y, dist (D s t x) (D s t y) =
        ((solitonScale t : ℝ) / solitonScale s) * dist x y)
      (_ : ∀ r s t x, D s t (D r s x) = D r t x)
      (U : T → T → Type v) [∀ s a, MeasurableSpace (U s a)] (law : ∀ s a, Measure (U s a))
      (e : ∀ s a, U s a → SliceManifold S.flow (o s) n)
      (j : ∀ s a, U s a → SliceManifold S.flow (o a) n)
      (_ : ∀ s a, Measurable (e s a)) (_ : ∀ s a, Measurable (j s a))
      (_ : ∀ s a, (law s a).map (i s ∘ e s a) = (S.conjugate.probability (o s) : Measure _))
      (_ : ∀ s a, (law s a).map (i a ∘ j s a) = (S.conjugate.probability (o a) : Measure _))
      (_ : ∀ s a, ∀ᵐ z ∂law s a, D s a (i s (e s a z)) = i a (j s a z))
      (V : (t : T) → Set (F.Slice t)) (_ : ∀ t, Dense (V t)),
      (∀ (s t a b : T) (_st : s < t) (_ab : a < b), (a : ℝ)*t = s*b → ∀ x ∈ V t,
        let p : S.flow.SpaceTime := ⟨o t,x⟩
        let q : S.flow.SpaceTime := ⟨o b,D t b x⟩
        ∀ᵐ z ∂law s a,
          ((t : ℝ)-s)^2*S.flow.regularPartHeatKernel p (e s a z : S.flow.regularPart) =
            ((b : ℝ)-a)^2*S.flow.regularPartHeatKernel q (j s a z : S.flow.regularPart) ∧
          ((t : ℝ)-s)^2*d (e s a z : S.flow.regularPart) =
            ((b : ℝ)-a)^2*d (j s a z : S.flow.regularPart)) →
      ∃ (hT : IsSolitonTimes T)
        (A : SolitonModel hT F (tangentNegativeConjugate Q) (NormalizedSlice hT F base)),
        ∀ t x, A.phi t x = NormalizedSlice.mk hT F base (D t base x) := by
  intro T S o n i F ord d base D scale comp U inst law e j me mj src dst hit V dense compare
  have neg : T = Iio 0 := inter_eq_right.mpr (Iio_subset_Iic_self.trans full.ge)
  have hT : IsSolitonTimes T := neg.symm ▸ ⟨ordConnected_Iio,isLUB_Iio,by simp⟩
  have time : S.times = Iio 0 := P.originalOpenPairs_times full none
  have non : S.times.Nontrivial := ⟨-2,time.ge (by norm_num),-1,time.ge (by norm_num),by norm_num⟩
  have past (t : ℝ) (ht : t ∈ S.times) : ∃ r ∈ S.times, r < t :=
    ⟨t-1,time.ge ((sub_one_lt t).trans (time.le ht)),sub_one_lt t⟩
  have op : IsOpen S.times := time.symm ▸ isOpen_Iio
  have inside (t : T) : (t : ℝ) ∈ interior S.times := op.interior_eq.symm ▸ (o t).2
  have cont (s a : T) : Continuous (D s a) := (LipschitzWith.of_dist_le_mul
    (K := solitonScale a / solitonScale s) fun x y => (scale s a x y).le).continuous
  refine ⟨hT,?_⟩
  refine closedSolitonModel_of_coherent_regular_heat hT F (tangentNegativeConjugate Q) base D
    scale comp ?_ V dense ?_
  · intro t
    let transport : S.flow.Slice (o t) → S.flow.Slice (o base) := D t base
    have mt : Measurable transport := (cont t base).measurable
    let : BorelSpace (SliceManifold S.flow (o t) n) := borelSpace_borelOf _
    have mi : Measurable (i t ∘ e t base) :=
      (SliceManifold.measurableEmbedding_toSlice (F := S.flow) (n := n)
        ord non (o t).2).measurable.comp (me t base)
    calc
      _ = ((law t base).map (i t ∘ e t base)).map transport :=
        congrArg (Measure.map transport) (src t base).symm
      _ = (law t base).map (transport ∘ (i t ∘ e t base)) := Measure.map_map mt mi
      _ = (law t base).map (i base ∘ j t base) := Measure.map_congr (hit t base)
      _ = _ := dst t base
  · intro s t a b st ab ratio x hx
    apply complete_slice_kernel_transport_on_common_trajectories S ord non past
      ⟨o t,x⟩ ⟨o b,D t b x⟩ (o s) (o a) (inside s) (inside a) st ab n (law s a)
      (e s a) (j s a) (me s a) (mj s a) (D s a) (cont s a).measurable
      (src s a) (dst s a) (hit s a)
    filter_upwards [compare s t a b st ab ratio x hx] with z hz
    have ps : 0 < (t : ℝ)-s := sub_pos.mpr st
    have pa : 0 < (b : ℝ)-a := sub_pos.mpr ab
    refine ⟨((b : ℝ)-a)^2 / ((t : ℝ)-s)^2,by positivity,?_,?_⟩
    · rw [div_mul_eq_mul_div,eq_div_iff (sq_pos_of_pos ps).ne',mul_comm]
      exact hz.1
    · rw [div_mul_eq_mul_div,eq_div_iff (sq_pos_of_pos ps).ne',mul_comm]
      exact hz.2

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
