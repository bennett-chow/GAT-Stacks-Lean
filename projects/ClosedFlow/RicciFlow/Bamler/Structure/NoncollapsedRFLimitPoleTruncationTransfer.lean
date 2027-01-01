/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitPoleTruncationCorrespondence
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitPoleTruncationLimit

/-! # Point convergence in the truncated correspondence at a pole, and the radius limit

Bamler III, arXiv:2009.03243v2, `subsec_setup_limit` (l.4471–4480), the last clause of the
truncation at a pole: points converging within the truncated correspondence `ℭ` to a point `z`
of `𝒳'` before `T` converge within `𝔉 ∘ ψ` to its image `ι z`
(`poleTrunc_pointConvergesWithin`), so the truncated row radii converge to `R₀ (ι z)`.

On a compact interval `[a, b]` of the strict past of `z` the two ambient time sets agree, both
truncations agree with the untruncated ones, and the transported embeddings are the original
embeddings composed with the flow isometries `poleIso`, which carry backward kernels to backward
kernels (`FlowIsometry.map_kernelProbability`); the exceptional sets are unchanged.

The correspondence child `NoncollapsedRFLimitPoleTruncationCorrespondenceStatement` follows
(`noncollapsedRFLimitPoleTruncationCorrespondence`), and so does the headline
(`noncollapsedRFLimitPoleTruncation`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open MeasureTheory.ProbabilityMeasure
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace RicciFlow.Bamler.Structure

open NoncollapsedRFLimit

/-- Push-forwards of probability measures compose. -/
theorem poleTrunc_map_comp {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : ProbabilityMeasure α) {f : α → β} {g : β → γ}
    (hf : Measurable f) (hg : Measurable g) : (μ.map f).map g = μ.map (g ∘ f) :=
  Subtype.ext (Measure.map_map hg hf)

/-- `rowCutIso` carries the backward kernels of the truncated row to the backward kernels of
the support flow of the row, from any point at any time of the truncated interval. -/
theorem NoncollapsedRFLimit.rowCutIso_map_kernelProbability {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ}
    {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (m : ℕ) {T : ℝ}
    (hT : T ∈ limitTimes (L.toSmoothSeq.T m)) {S : Set ℝ}
    (h1 : S ⊆ (L.truncInterval m T hT).carrier) (s : S) (T'' : (L.truncInterval m T hT).carrier)
    (hle : (⟨s, h1 s.2⟩ : (L.truncInterval m T hT).carrier) ≤ T'') (p : L.toSmoothSeq.M m) :
    ((metricFlowOfRicciFlowOn (truncInterval_ordConnected hT) (truncSolution_isRicciFlowOn hT)
        (truncSolution_isKernel hT)).kernelProbability ⟨s, h1 s.2⟩ T'' hle p).map
        ((L.rowCutIso m hT h1).slice s) =
      (L.toSmoothSeq.pair m).flow.kernelProbability ⟨s, (h1 s.2).1⟩ ⟨T'', T''.2.1⟩ hle
        ((L.truncRowIso m hT).slice T'' p) :=
  (congrArg (ProbabilityMeasure.map _) (funext fun _ => Subtype.ext rfl)).trans
    ((L.truncRowIso m hT).map_kernelProbability ⟨s, h1 s.2⟩ T'' hle p)

section Transfer

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
  (ψ : ℕ → ℕ)
  (X : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit (o.map ψ)).flow.SpaceTime)
  (hdom : ∀ i, ((X none).time : ℝ) ∈ limitTimes (L.toSmoothSeq.T (ψ i)))
  (hXt : ∀ i, ((X (some i)).time : ℝ) = (X none).time)
  (Finf : MetricFlow.{0} (L.limit.times ∩ Iic ((X none).time : ℝ)))
  (e : FlowIsometry (Finf.restrict (pastTimes_Iio_subset_Iic ((X none).time : ℝ)))
      (L.flow.restrict (inter_subset_left :
        L.limit.times ∩ Iio ((X none).time : ℝ) ⊆ L.limit.times)))

/-- The points of `𝔉 ∘ ψ` corresponding to points of the truncated family: `e` on `𝒳'` before
`T`, and the support inclusion on the truncated rows. -/
def poleLift (T' : ∀ o, poleDomains L ψ ((X none).time) hdom o)
    (x' : ∀ o, (poleFull L ψ ((X none).time) hdom Finf o).Slice (T' o))
    (hz : (T' none : ℝ) < (X none).time) :
    ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit (o.map ψ)).flow.SpaceTime
  | none => ⟨⟨T' none, (T' none).2.1⟩, e.slice ⟨T' none, (T' none).2.1, hz⟩ (x' none)⟩
  | some i => ⟨⟨T' (some i), (T' (some i)).2.1⟩,
      (L.truncRowIso (ψ i) (hdom i)).slice (T' (some i)) (x' (some i))⟩

/-- **Points converging within the truncated correspondence to a point before `T` converge
within `𝔉 ∘ ψ`** to their images under `poleLift`. -/
theorem poleTrunc_pointConvergesWithin (T' : ∀ o, poleDomains L ψ ((X none).time) hdom o)
    (x' : ∀ o, (poleFull L ψ ((X none).time) hdom Finf o).Slice (T' o))
    (hc : (poleTruncCorrespondence L ψ X hdom hXt Finf e).PointConvergesWithin T' x' ∅)
    (hz : (T' none : ℝ) < (X none).time) :
    (L.C.reindex (Option.map ψ)).PointConvergesWithin
      (fun o => (poleLift L ψ X hdom Finf e T' x' hz o).time)
      (fun o => (poleLift L ψ X hdom Finf e T' x' hz o).point) ∅ := by
  obtain ⟨hT, hK⟩ := (pointConvergesWithin_iff _ _ _ _).1 hc
  refine (pointConvergesWithin_iff _ _ _ _).2 ⟨hT, fun a b hab => ?_⟩
  have hIcc : ∀ s ∈ Icc a b, s ∈ L.limit.times ∧ s < (T' none : ℝ) :=
    fun s hs => ⟨(hab hs).1, (hab hs).2⟩
  have hTle : ∀ s ∈ Icc a b, s ≤ ((X none).time : ℝ) :=
    fun s hs => ((hIcc s hs).2.trans hz).le
  have hab' : Icc a b ⊆ poleDomains L ψ ((X none).time) hdom none ∩ Iio (T' none : ℝ) :=
    fun s hs => ⟨⟨(hIcc s hs).1, hTle s hs⟩, (hIcc s hs).2⟩
  obtain ⟨-, -, E, hE, hgood, hvol, hW⟩ := hK a b hab'
  refine ⟨fun s hs => (notMem_empty s hs.1).elim,
    Eventually.of_forall fun _ s hs => (notMem_empty s hs.1).elim, E,
    fun k => ⟨(hE k).1, fun s hs => ⟨L.limit.subset ((hE k).2 hs).1.1, ((hE k).2 hs).2⟩⟩, ?_,
    hvol, fun ε hε => ?_⟩
  · filter_upwards [hgood] with k ⟨_, heq, hsub⟩
    refine ⟨fun s hs => (notMem_empty s hs.1.1).elim, ?_, fun s hs => ?_⟩
    · ext s
      have h := Set.ext_iff.1 heq s
      constructor
      · rintro ⟨⟨-, h3, h4⟩, h5⟩
        exact ⟨⟨⟨(hIcc s h4).1, (hIcc s h4).2⟩, h3, h4⟩, h5⟩
      · rintro ⟨⟨-, h3, h4⟩, h5⟩
        obtain ⟨⟨⟨⟨h1, -⟩, h2⟩, -⟩, -⟩ := h.2 ⟨⟨⟨⟨(hIcc s h4).1, hTle s h4⟩, (hIcc s h4).2⟩,
          ⟨(hIcc s h4).1, hTle s h4⟩, h4⟩, h5⟩
        exact ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
    · obtain ⟨⟨-, hA, h4⟩, h5⟩ := hs
      obtain ⟨⟨⟨⟨h6, -⟩, -⟩, -⟩, ⟨⟨h7, -⟩, -⟩, -⟩ := hsub ⟨⟨⟨⟨(hIcc s h4).1, hTle s h4⟩,
        (hIcc s h4).2⟩, ⟨(hIcc s h4).1, hTle s h4⟩, h4⟩, h5⟩
      exact ⟨⟨h6, hA, h4⟩, ⟨h7, hA, h4⟩⟩
  · filter_upwards [hW ε hε] with k hk s hsk hs0 hsc hsE
    have hs4 : s ∈ Icc a b := hsc.1.2.2
    have hsT := hTle s hs4
    have hsk' : s ∈ poleDomains L ψ ((X none).time) hdom (some k) ∩ Iio (T' (some k) : ℝ) :=
      ⟨⟨hsk.1, hsT⟩, hsk.2⟩
    have hs0' : s ∈ poleDomains L ψ ((X none).time) hdom none ∩ Iio (T' none : ℝ) :=
      ⟨⟨hs0.1, hsT⟩, hs0.2⟩
    have hlt : s < ((X (some k)).time : ℝ) :=
      (lt_of_lt_of_le hsk.2 (T' (some k)).2.2).trans_eq (hXt k).symm
    have hA : s ∈ (L.limit.times ∩ Iic ((X none).time : ℝ)) ∩ Icc a b := ⟨⟨hs0.1, hsT⟩, hs4⟩
    have hsc' : s ∈ ((poleTruncCorrespondence L ψ X hdom hXt Finf e).restrictTime
        (inter_subset_left : (L.limit.times ∩ Iic ((X none).time : ℝ)) ∩ Icc a b ⊆
          L.limit.times ∩ Iic ((X none).time : ℝ))).commonTimes (some k) none :=
      ⟨⟨⟨⟨hsc.1.1, hsk.1, hlt⟩, hs0.1, hsT⟩, hA⟩,
        ⟨⟨⟨hsc.2.1, hs0.1, hs0.2.trans hz⟩, hs0.1, hsT⟩, hA⟩⟩
    refine Eq.trans_le ?_ (hk s hsk' hs0' hsc' hsE)
    refine congrArg₂ wassersteinOnePrimal ?_ ?_
    · refine (congrArg (fun m => ProbabilityMeasure.map m _)
        (L.rowCutIso_map_kernelProbability (ψ k) (hdom k) (poleCut_subset hdom hXt (some k))
          ⟨s, hsk.1, hlt⟩ (T' (some k)) (le_of_lt hsk.2) (x' (some k))).symm).trans ?_
      exact poleTrunc_map_comp _ ((L.rowCutIso (ψ k) (hdom k) _).measurable_slice _)
        (L.C.measurable_embedding (some (ψ k)) ⟨s, hsc.1.1⟩)
    · refine (congrArg (fun m => ProbabilityMeasure.map m _)
        (e.map_kernelProbability ⟨s, hs0.1, hs0.2.trans hz⟩ ⟨T' none, (T' none).2.1, hz⟩
          (le_of_lt hs0.2) (x' none)).symm).trans ?_
      exact poleTrunc_map_comp _ (e.measurable_slice _)
        (L.C.measurable_embedding none ⟨s, hsc.2.1⟩)

end Transfer

/-- **The correspondence child.** `ℭ` is `poleTruncCorrespondence`: the pole kernels converge
within it (`poleTruncCorrespondence_tendsto`), and points converging within it to `z` before `T`
converge within `𝔉 ∘ ψ` to `e z` (`poleTrunc_pointConvergesWithin`), where the truncated row
radii converge to `R₀ (e z)` (`IsTruncSubseqRadius`). -/
theorem noncollapsedRFLimitPoleTruncationCorrespondence :
    NoncollapsedRFLimitPoleTruncationCorrespondenceStatement := by
  intro n _ Y₀ τ₀ Tinf L x₁ ψ hψ X hX hXc hdom hXt R₀ hR₀ Finf pinf e he
  subst hX
  intro D S F μ ν domains full
  refine ⟨poleTruncCorrespondence L ψ X hdom hXt Finf e, ?_, ?_⟩
  · intro a b hab
    exact poleTruncCorrespondence_tendsto L ψ hψ X hXc hdom hXt Finf pinf e he a b hab
  · intro z hz t x hc
    have h := hR₀ _ hz (poleTrunc_pointConvergesWithin L ψ X hdom hXt Finf e _ _ hc hz)
    exact h.congr fun i => (L.curvatureRadius_truncSolution (ψ i) _ (hdom i) (x i) (t i)).symm

/-- **The truncation at a pole** (`subsec_setup_limit`, l.4471–4480). -/
theorem noncollapsedRFLimitPoleTruncation : NoncollapsedRFLimitPoleTruncationStatement :=
  noncollapsedRFLimitPoleTruncation_of_children noncollapsedRFLimitPoleTruncationLimit
    noncollapsedRFLimitPoleTruncationCorrespondence

end RicciFlow.Bamler.Structure
