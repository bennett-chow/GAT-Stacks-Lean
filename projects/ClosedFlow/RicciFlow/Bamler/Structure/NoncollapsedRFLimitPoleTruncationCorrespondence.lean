/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitPoleTruncation

/-! # The truncated correspondence at a pole: tools

Bamler III, arXiv:2009.03243v2, `subsec_setup_limit` (l.4471–4480); Bamler II,
arXiv:2003.07708v2, Theorem 6.18 (ii).

* `Correspondence.ofRestrictFlows`: a correspondence of restrictions of flows, read as a
  correspondence of the flows themselves, with all data unchanged; its distance is the distance
  of the restricted conjugate flows (`fDistanceWithin_ofRestrictFlows`).
* `NoncollapsedRFLimit.truncRowIso`: the truncated row flow is flow isometric to the support
  flow of the row over the truncated interval (the supports are all of `M`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open scoped Manifold ContDiff NNReal ENNReal Topology

universe u v w

namespace Bamler.MetricFlow.Correspondence

variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {S : ι → Set ℝ}
  {A : Set ℝ}

/-- A correspondence of the restrictions `(F i)|_{S i}`, read as a correspondence of the flows
`F i`, with the same ambient slices, embedding times and embeddings. -/
def ofRestrictFlows (hS : ∀ i, S i ⊆ I i)
    (C : Correspondence.{u, v} (fun i => (F i).restrict (hS i)) A) :
    Correspondence.{u, v} F A where
  Space := C.Space
  metric := C.metric
  times := C.times
  subset_domain i := (C.subset_domain i).trans (hS i)
  subset_ambient := C.subset_ambient
  embedding i t := C.embedding i t
  isometry_embedding i t := C.isometry_embedding i t

/-- Restricting the ambient times commutes with `ofRestrictFlows`. -/
theorem ofRestrictFlows_restrictTime (hS : ∀ i, S i ⊆ I i)
    (C : Correspondence.{u, v} (fun i => (F i).restrict (hS i)) A) {B : Set ℝ} (hBA : B ⊆ A) :
    (ofRestrictFlows hS C).restrictTime hBA = ofRestrictFlows hS (C.restrictTime hBA) :=
  rfl

/-- **The distance in `ofRestrictFlows`** is the distance of the restricted conjugate flows in
the original correspondence: every comparison is the same data in both. -/
theorem fDistanceWithin_ofRestrictFlows (hS : ∀ i, S i ⊆ I i)
    (C : Correspondence.{u, v} (fun i => (F i).restrict (hS i)) A) (i j : ι)
    (μ : (F i).ConjugateHeatFlow) (ν : (F j).ConjugateHeatFlow) (J : Set ℝ) :
    (ofRestrictFlows hS C).fDistanceWithin i j μ ν J =
      C.fDistanceWithin i j (μ.restrict (F i) (hS i)) (ν.restrict (F j) (hS j)) J := by
  unfold fDistanceWithin
  refine iInf_congr fun r => iInf_congr_Prop ⟨fun ⟨D⟩ => ⟨?_⟩, fun ⟨D⟩ => ⟨?_⟩⟩ fun _ => rfl
  · exact ⟨D.positive, D.exceptional, D.measurable_exceptional, D.exceptional_subset, D.retained,
      D.defined, D.coupling, D.isCoupling, D.volume_le, D.kernel_cost_le⟩
  · exact ⟨D.positive, D.exceptional, D.measurable_exceptional, D.exceptional_subset, D.retained,
      D.defined, D.coupling, D.isCoupling, D.volume_le, D.kernel_cost_le⟩


/-- **Adding a null set of ambient times without embeddings does not increase the distance.**
For two truncations of the same correspondence, over ambient sets `B ⊇ K` and `B' ⊇ K'` with
`K' ⊆ K` and `K \ K'` null, every comparison over `K'` is a comparison over `K` of the same
radius, with the extra times exceptional. -/
theorem fDistanceWithin_truncate_restrictTime_le (C : Correspondence.{u, v} F A)
    (hS : ∀ i, S i ⊆ I i) {B B' K K' : Set ℝ} (hB : B ⊆ A) (hB' : B' ⊆ A) (hK : K ⊆ B)
    (hK' : K' ⊆ B') (hK'K : K' ⊆ K) (hnull : volume (K \ K') = 0) (i j : ι)
    (μ : ((F i).restrict (hS i)).ConjugateHeatFlow)
    (ν : ((F j).restrict (hS j)).ConjugateHeatFlow) :
    ((C.truncate S hS hB).restrictTime hK).fDistanceWithin i j μ ν ∅ ≤
      ((C.truncate S hS hB').restrictTime hK').fDistanceWithin i j μ ν ∅ := by
  refine le_fDistanceWithin fun r D => fDistanceWithin_le_of_comparison ?_
  have hgood : ∀ t ∈ K \ (D.exceptional ∪ (K \ K')), t ∈ K' \ D.exceptional := fun t ht =>
    ⟨not_not.1 fun h => ht.2 (Or.inr ⟨ht.1, h⟩), fun h => ht.2 (Or.inl h)⟩
  exact {
    positive := D.positive
    exceptional := D.exceptional ∪ (K \ K')
    measurable_exceptional := D.measurable_exceptional.union (NullMeasurableSet.of_null hnull)
    exceptional_subset := union_subset (D.exceptional_subset.trans hK'K) sdiff_subset
    retained := empty_subset _
    defined := fun t ht => by
      have hc := D.defined (hgood t ht)
      exact ⟨⟨⟨hc.1.1.1, hK ht.1⟩, ht.1⟩, ⟨⟨hc.2.1.1, hK ht.1⟩, ht.1⟩⟩
    coupling := fun t => D.coupling ⟨t, hgood t t.2⟩
    isCoupling := fun t => D.isCoupling ⟨t, hgood t t.2⟩
    volume_le := by
      calc volume (D.exceptional ∪ (K \ K'))
          ≤ volume D.exceptional + volume (K \ K') := measure_union_le _ _
        _ = volume D.exceptional := by rw [hnull, add_zero]
        _ ≤ _ := D.volume_le
    kernel_cost_le := fun s t hst =>
      D.kernel_cost_le ⟨s, hgood s s.2⟩ ⟨t, hgood t t.2⟩ hst }

end Bamler.MetricFlow.Correspondence

namespace RicciFlow.Bamler.Structure

namespace NoncollapsedRFLimit

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)

/-- The truncated row flow and the row flow restricted to the truncated interval are the same
flow (the same Riemannian slices and heat kernel). -/
def truncRowFlowIso (m : ℕ) {T : ℝ} (hT : T ∈ limitTimes (L.toSmoothSeq.T m)) :
    FlowIsometry (metricFlowOfRicciFlowOn (truncInterval_ordConnected hT)
        (truncSolution_isRicciFlowOn hT) (truncSolution_isKernel hT))
      ((L.toSmoothSeq.rowFlow m).restrict (inter_subset_left :
        (L.truncInterval m T hT).carrier ⊆ limitTimes (L.toSmoothSeq.T m))) where
  slice t :=
    { toEquiv := Equiv.refl _
      isometry_toFun := fun x y =>
        (metricFlowOfRicciFlowOn_edist (M := L.toSmoothSeq.M m) (limitTimes_ordConnected _)
          (L.toSmoothSeq.isRicciFlowOn m) (L.toSmoothSeq.isKernel m) ⟨t, t.2.1⟩ x y).trans
        (metricFlowOfRicciFlowOn_edist (M := L.toSmoothSeq.M m) (truncInterval_ordConnected hT)
          (truncSolution_isRicciFlowOn hT) (truncSolution_isKernel hT) t x y).symm }
  map_kernel s t hst x := by
    have h1 := metricFlowOfRicciFlowOn_kernel (M := L.toSmoothSeq.M m)
      (truncInterval_ordConnected hT) (truncSolution_isRicciFlowOn hT)
      (truncSolution_isKernel hT) hst x
    have h2 := metricFlowOfRicciFlowOn_kernel (M := L.toSmoothSeq.M m)
      (limitTimes_ordConnected _) (L.toSmoothSeq.isRicciFlowOn m)
      (L.toSmoothSeq.isKernel m) (s := ⟨s, s.2.1⟩) (t := ⟨t, t.2.1⟩) hst x
    exact Measure.map_id.trans (h1.trans h2.symm)

/-- **The truncated row flow is flow isometric to the support flow of the row** over the
truncated interval: the support slices of the row conjugate flow are all of `M`. -/
def truncRowIso (m : ℕ) {T : ℝ} (hT : T ∈ limitTimes (L.toSmoothSeq.T m)) :
    FlowIsometry (metricFlowOfRicciFlowOn (truncInterval_ordConnected hT)
        (truncSolution_isRicciFlowOn hT) (truncSolution_isKernel hT))
      ((L.toSmoothSeq.pair m).flow.restrict (inter_subset_left :
        (L.truncInterval m T hT).carrier ⊆ limitTimes (L.toSmoothSeq.T m))) :=
  (L.truncRowFlowIso m hT).trans (ofConjugateHeatFlowSupportFlowIsometry (L.toSmoothSeq.μ m)
    inter_subset_left fun t => L.row_support_eq_univ m ⟨t, t.2.1⟩).symm

theorem truncRowIso_slice_val (m : ℕ) {T : ℝ} (hT : T ∈ limitTimes (L.toSmoothSeq.T m))
    (t : (L.truncInterval m T hT).carrier) (x : L.toSmoothSeq.M m) :
    ((L.truncRowIso m hT).slice t x).val = x :=
  rfl

/-- The truncated row flow and the row flow agree on every set of times of the truncated
interval. -/
def truncRowFlowIsoOn (m : ℕ) {T : ℝ} (hT : T ∈ limitTimes (L.toSmoothSeq.T m)) {S : Set ℝ}
    (h1 : S ⊆ (L.truncInterval m T hT).carrier) :
    FlowIsometry ((metricFlowOfRicciFlowOn (truncInterval_ordConnected hT)
        (truncSolution_isRicciFlowOn hT) (truncSolution_isKernel hT)).restrict h1)
      ((L.toSmoothSeq.rowFlow m).restrict (h1.trans inter_subset_left)) where
  slice t :=
    { toEquiv := Equiv.refl _
      isometry_toFun := fun x y =>
        (metricFlowOfRicciFlowOn_edist (M := L.toSmoothSeq.M m) (limitTimes_ordConnected _)
          (L.toSmoothSeq.isRicciFlowOn m) (L.toSmoothSeq.isKernel m) ⟨t, (h1 t.2).1⟩ x y).trans
        (metricFlowOfRicciFlowOn_edist (M := L.toSmoothSeq.M m) (truncInterval_ordConnected hT)
          (truncSolution_isRicciFlowOn hT) (truncSolution_isKernel hT) ⟨t, h1 t.2⟩ x y).symm }
  map_kernel s t hst x := by
    have h1' := metricFlowOfRicciFlowOn_kernel (M := L.toSmoothSeq.M m)
      (truncInterval_ordConnected hT) (truncSolution_isRicciFlowOn hT)
      (truncSolution_isKernel hT) (s := ⟨s, h1 s.2⟩) (t := ⟨t, h1 t.2⟩) hst x
    have h2 := metricFlowOfRicciFlowOn_kernel (M := L.toSmoothSeq.M m)
      (limitTimes_ordConnected _) (L.toSmoothSeq.isRicciFlowOn m)
      (L.toSmoothSeq.isKernel m) (s := ⟨s, (h1 s.2).1⟩) (t := ⟨t, (h1 t.2).1⟩) hst x
    exact Measure.map_id.trans (h1'.trans h2.symm)

/-- **The truncated row is flow isometric to the support flow of the row** on every set of
times of the truncated interval. -/
def rowCutIso (m : ℕ) {T : ℝ} (hT : T ∈ limitTimes (L.toSmoothSeq.T m)) {S : Set ℝ}
    (h1 : S ⊆ (L.truncInterval m T hT).carrier) :
    FlowIsometry ((metricFlowOfRicciFlowOn (truncInterval_ordConnected hT)
        (truncSolution_isRicciFlowOn hT) (truncSolution_isKernel hT)).restrict h1)
      ((L.toSmoothSeq.pair m).flow.restrict (h1.trans inter_subset_left)) :=
  (L.truncRowFlowIsoOn m hT h1).trans (ofConjugateHeatFlowSupportFlowIsometry (L.toSmoothSeq.μ m)
    (h1.trans inter_subset_left) fun t => L.row_support_eq_univ m ⟨t, (h1 t.2).1⟩).symm

/-- **`rowCutIso` carries the kernel of the pole of a truncated row to the backward kernel of
the same point in the support flow of the row.** -/
theorem rowCutIso_map (m : ℕ) {T : ℝ} (hT : T ∈ limitTimes (L.toSmoothSeq.T m)) {S : Set ℝ}
    (h1 : S ⊆ (L.truncInterval m T hT).carrier) (x : L.toSmoothSeq.M m)
    (Y : (L.toSmoothSeq.pair m).flow.SpaceTime) (hY : (Y.time : ℝ) = T)
    (hYx : Y.point.val = x) (hle : ∀ s ∈ S, s ≤ Y.time) :
    (L.rowCutIso m hT h1).mapConjugateHeatFlow
        (((metricFlowOfRicciFlowOn (truncInterval_ordConnected hT)
          (truncSolution_isRicciFlowOn hT)
          (truncSolution_isKernel hT)).conjugateHeatKernelOfGreatest
            (truncInterval_isGreatest hT) x).restrict _ h1) =
      (L.toSmoothSeq.pair m).flow.kernelFlowFrom Y.time Y.point (h1.trans inter_subset_left)
        hle := by
  refine ConjugateHeatFlow.ext _ fun s => Subtype.ext ?_
  have emb := ConjugateHeatFlow.restrictSupport_measurableEmbedding (L.toSmoothSeq.μ m)
    ⟨s, (h1 s.2).1⟩
  have hR := (ofConjugateHeatFlowSupport_map_kernel (L.toSmoothSeq.μ m) ⟨s, (h1 s.2).1⟩ Y.time
    (hle s s.2) Y.point).trans (metricFlowOfRicciFlowOn_kernel (M := L.toSmoothSeq.M m)
      (limitTimes_ordConnected _) (L.toSmoothSeq.isRicciFlowOn m)
      (L.toSmoothSeq.isKernel m) (s := ⟨s, (h1 s.2).1⟩) (hle s s.2) Y.point.val)
  have hK := (conjugateHeatKernelOfGreatest_probability (metricFlowOfRicciFlowOn
    (truncInterval_ordConnected hT) (truncSolution_isRicciFlowOn hT) (truncSolution_isKernel hT))
    (truncInterval_isGreatest hT) x
    ⟨s, h1 s.2⟩).trans (metricFlowOfRicciFlowOn_kernel (M := L.toSmoothSeq.M m)
      (truncInterval_ordConnected hT) (truncSolution_isRicciFlowOn hT)
      (truncSolution_isKernel hT) (s := ⟨s, h1 s.2⟩) (t := ⟨T, hT, mem_Iic.2 le_rfl⟩)
      (mem_Iic.1 (h1 s.2).2) x)
  rw [hY, hYx] at hR
  have hL : Measure.map Subtype.val (Measure.map ((L.rowCutIso m hT h1).slice s)
      (((metricFlowOfRicciFlowOn (truncInterval_ordConnected hT)
          (truncSolution_isRicciFlowOn hT)
          (truncSolution_isKernel hT)).conjugateHeatKernelOfGreatest
            (truncInterval_isGreatest hT) x).probability ⟨s, h1 s.2⟩).toMeasure) =
      conjugateKernelMeasure (L.toSmoothSeq.g m) (L.K m) T x s :=
    (Measure.ext fun B hB => (Measure.map_apply emb.measurable hB).trans
      ((Measure.map_apply ((L.rowCutIso m hT h1).slice s).continuous.measurable
        (emb.measurable hB)).trans rfl)).trans hK
  exact (emb.comap_map _).symm.trans
    ((congrArg (Measure.comap Subtype.val) (hL.trans hR.symm)).trans (emb.comap_map _))

end NoncollapsedRFLimit

/-! ## The truncated correspondence -/

open NoncollapsedRFLimit

section Construction

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
  (ψ : ℕ → ℕ)
  (X : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit (o.map ψ)).flow.SpaceTime)

/-- The cutoffs: the open pasts of the row points and of the limit point. -/
def poleCut (o : Option ℕ) : Set ℝ :=
  (pairFamily L.toSmoothSeq Tinf L.limit (o.map ψ)).times ∩ Iio ((X o).time : ℝ)

/-- The time domains of the truncated family. -/
def poleDomains (T : ℝ) (hdom : ∀ i, T ∈ limitTimes (L.toSmoothSeq.T (ψ i))) :
    Option ℕ → Set ℝ :=
  fun o => o.elim (L.limit.times ∩ Iic T) (fun i => (L.truncInterval (ψ i) T (hdom i)).carrier)

/-- The truncated family: `𝒳'` and the truncated rows. -/
def poleFull (T : ℝ) (hdom : ∀ i, T ∈ limitTimes (L.toSmoothSeq.T (ψ i)))
    (Finf : MetricFlow.{0} (L.limit.times ∩ Iic T)) :
    ∀ o, MetricFlow.{0} (poleDomains L ψ T hdom o) := fun o => match o with
  | none => Finf
  | some i => metricFlowOfRicciFlowOn (truncInterval_ordConnected (hdom i))
      (truncSolution_isRicciFlowOn (hdom i)) (truncSolution_isKernel (hdom i))

variable {L ψ X} in
theorem poleCut_subset (hdom : ∀ i, ((X none).time : ℝ) ∈ limitTimes (L.toSmoothSeq.T (ψ i)))
    (hXt : ∀ i, ((X (some i)).time : ℝ) = (X none).time) :
    ∀ o, poleCut L ψ X o ⊆ poleDomains L ψ ((X none).time) hdom o
  | none => fun _ ht => ⟨ht.1, mem_Iic.2 (le_of_lt ht.2)⟩
  | some i => fun _ ht => ⟨ht.1, mem_Iic.2 ((le_of_lt ht.2).trans (hXt i).le)⟩

/-- The flow isometries of the truncated family onto the truncated `𝔉 ∘ ψ` family: `e` for the
limit and `truncRowIso` for the rows. -/
def poleIso (hdom : ∀ i, ((X none).time : ℝ) ∈ limitTimes (L.toSmoothSeq.T (ψ i)))
    (hXt : ∀ i, ((X (some i)).time : ℝ) = (X none).time)
    (Finf : MetricFlow.{0} (L.limit.times ∩ Iic ((X none).time : ℝ)))
    (e : FlowIsometry (Finf.restrict (pastTimes_Iio_subset_Iic ((X none).time : ℝ)))
      (L.flow.restrict (inter_subset_left :
        L.limit.times ∩ Iio ((X none).time : ℝ) ⊆ L.limit.times))) :
    ∀ o, FlowIsometry ((poleFull L ψ ((X none).time) hdom Finf o).restrict
        (poleCut_subset hdom hXt o))
      ((pairFamily L.toSmoothSeq Tinf L.limit (o.map ψ)).flow.restrict
        (inter_subset_left : poleCut L ψ X o ⊆ _))
  | none => e
  | some i => L.rowCutIso (ψ i) (hdom i) (poleCut_subset hdom hXt (some i))

/-- **The truncated correspondence** `ℭ`: `𝔉 ∘ ψ` truncated at the open pasts of the poles over
the ambient times `≤ T`, transported along `poleIso`, read as a correspondence of the full
truncated family. -/
def poleTruncCorrespondence
    (hdom : ∀ i, ((X none).time : ℝ) ∈ limitTimes (L.toSmoothSeq.T (ψ i)))
    (hXt : ∀ i, ((X (some i)).time : ℝ) = (X none).time)
    (Finf : MetricFlow.{0} (L.limit.times ∩ Iic ((X none).time : ℝ)))
    (e : FlowIsometry (Finf.restrict (pastTimes_Iio_subset_Iic ((X none).time : ℝ)))
      (L.flow.restrict (inter_subset_left :
        L.limit.times ∩ Iio ((X none).time : ℝ) ⊆ L.limit.times))) :
    Correspondence.{0, 0} (poleFull L ψ ((X none).time) hdom Finf)
      (L.limit.times ∩ Iic ((X none).time : ℝ)) :=
  ofRestrictFlows (poleCut_subset hdom hXt)
    (((L.C.reindex (Option.map ψ)).truncate (poleCut L ψ X) (fun _ => inter_subset_left)
      (fun _ ht => L.limit.subset ht.1)).transportFlowIsometry
      (poleIso L ψ X hdom hXt Finf e))

end Construction

/-- Backward kernels of the support flow of a row from equal points at equal times agree. -/
theorem NoncollapsedRFLimit.pair_kernelProbability_congr {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ}
    {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (m : ℕ)
    (t₁ t₂ : limitTimes (L.toSmoothSeq.T m)) (ht : t₁ = t₂)
    (p₁ : (L.toSmoothSeq.pair m).flow.Slice t₁) (p₂ : (L.toSmoothSeq.pair m).flow.Slice t₂)
    (hp : p₁.val = p₂.val) (s : limitTimes (L.toSmoothSeq.T m)) (h₁ : s ≤ t₁) (h₂ : s ≤ t₂) :
    (L.toSmoothSeq.pair m).flow.kernelProbability s t₁ h₁ p₁ =
      (L.toSmoothSeq.pair m).flow.kernelProbability s t₂ h₂ p₂ := by
  subst ht
  have : p₁ = p₂ := Subtype.ext hp
  subst this
  rfl

section Kernels

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
  (ψ : ℕ → ℕ)
  (X : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit (o.map ψ)).flow.SpaceTime)
  (hdom : ∀ i, ((X none).time : ℝ) ∈ limitTimes (L.toSmoothSeq.T (ψ i)))
  (hXt : ∀ i, ((X (some i)).time : ℝ) = (X none).time)
  (Finf : MetricFlow.{0} (L.limit.times ∩ Iic ((X none).time : ℝ)))
  (e : FlowIsometry (Finf.restrict (pastTimes_Iio_subset_Iic ((X none).time : ℝ)))
      (L.flow.restrict (inter_subset_left :
        L.limit.times ∩ Iio ((X none).time : ℝ) ⊆ L.limit.times)))

/-- The pole kernel of the `i`-th truncated row, `ν_{x_i, T}`. -/
def rowPoleKernel (i : ℕ) : (poleFull L ψ ((X none).time) hdom Finf (some i)).ConjugateHeatFlow :=
  MetricFlow.conjugateHeatKernelOfGreatest (metricFlowOfRicciFlowOn
    (truncInterval_ordConnected (hdom i)) (truncSolution_isRicciFlowOn (hdom i))
    (truncSolution_isKernel (hdom i))) (truncInterval_isGreatest (hdom i)) (X (some i)).point.val

/-- Before `T`, the row pole kernel is the backward kernel of the row point. -/
theorem rowPoleKernel_restrict (i : ℕ) :
    (rowPoleKernel L ψ X hdom Finf i).restrict (poleFull L ψ ((X none).time) hdom Finf (some i))
        (poleCut_subset hdom hXt (some i)) =
      (poleFull L ψ ((X none).time) hdom Finf (some i)).kernelFlowFrom
        ⟨((X none).time : ℝ), (truncInterval_isGreatest (hdom i)).1⟩ (X (some i)).point.val
        (poleCut_subset hdom hXt (some i))
        (fun _ hs => mem_Iic.1 (poleCut_subset hdom hXt (some i) hs).2) :=
  ConjugateHeatFlow.ext _ fun _ =>
    Subtype.ext (conjugateHeatKernelOfGreatest_probability _
      (truncInterval_isGreatest (hdom i)) _ _)

/-- **`poleIso` carries the row pole kernels to the backward kernels of the row points.** -/
theorem poleIso_some_map (i : ℕ) :
    (poleIso L ψ X hdom hXt Finf e (some i)).mapConjugateHeatFlow
        ((rowPoleKernel L ψ X hdom Finf i).restrict
          (poleFull L ψ ((X none).time) hdom Finf (some i)) (poleCut_subset hdom hXt (some i))) =
      (pairFamily L.toSmoothSeq Tinf L.limit ((some i).map ψ)).flow.kernelFlowFrom
        (X (some i)).time (X (some i)).point inter_subset_left (fun _ hs => hs.2.le) := by
  exact L.rowCutIso_map (ψ i) (hdom i) (poleCut_subset hdom hXt (some i)) _ (X (some i))
    (hXt i) rfl _

/-- The distance within the truncated correspondence of the pole kernels is the distance within
`𝔉 ∘ ψ`, truncated at the open pasts over the times `≤ T`, of the backward kernels of the poles. -/
theorem poleTrunc_fDistanceWithin_eq (pinf : Finf.Slice ⟨(X none).time,
      (L.isGreatest_pastTimes (X none)).1⟩)
    (he : e.mapConjugateHeatFlow ((Finf.conjugateHeatKernelOfGreatest
        (L.isGreatest_pastTimes (X none)) pinf).restrict Finf
          (pastTimes_Iio_subset_Iic ((X none).time : ℝ))) =
      L.flow.kernelFlowFrom (X none).time (X none).point inter_subset_left
        (fun _ hs => hs.2.le))
    {K : Set ℝ} (hK : K ⊆ L.limit.times ∩ Iic ((X none).time : ℝ)) (i : ℕ) :
    ((poleTruncCorrespondence L ψ X hdom hXt Finf e).restrictTime hK).fDistanceWithin (some i)
        none (rowPoleKernel L ψ X hdom Finf i)
        (Finf.conjugateHeatKernelOfGreatest (L.isGreatest_pastTimes (X none)) pinf) ∅ =
      ((((L.C.reindex (Option.map ψ)).truncate (poleCut L ψ X) (fun _ => inter_subset_left)
        (fun _ ht => L.limit.subset ht.1 :
          L.limit.times ∩ Iic ((X none).time : ℝ) ⊆ limitTimes Tinf))).restrictTime
          hK).fDistanceWithin (some i) none
        ((pairFamily L.toSmoothSeq Tinf L.limit ((some i).map ψ)).flow.kernelFlowFrom
          (X (some i)).time (X (some i)).point inter_subset_left (fun _ hs => hs.2.le))
        (L.flow.kernelFlowFrom (X none).time (X none).point inter_subset_left
          (fun _ hs => hs.2.le)) ∅ := by
  let C₁ := (L.C.reindex (Option.map ψ)).truncate (poleCut L ψ X) (fun _ => inter_subset_left)
    (fun _ ht => L.limit.subset ht.1 :
      L.limit.times ∩ Iic ((X none).time : ℝ) ⊆ limitTimes Tinf)
  let eG := poleIso L ψ X hdom hXt Finf e
  exact (fDistanceWithin_ofRestrictFlows (poleCut_subset hdom hXt)
      ((C₁.transportFlowIsometry eG).restrictTime hK) (some i) none _ _ ∅).trans
    ((fDistanceWithin_restrictTime_transportFlowIsometry C₁ eG hK (some i) none _ _ ∅).trans
      (congrArg₂ (fun α β => (C₁.restrictTime hK).fDistanceWithin (some i) none α β ∅)
        (poleIso_some_map L ψ X hdom hXt Finf e i) he))

end Kernels

/-- **The pole kernels converge within the truncated correspondence** on every compact
`[a, b]` of `(-T_∞, 0) ∩ (-∞, T]`: by `tendsto_fDistanceWithin_truncate_poleKernel` in
`𝔉 ∘ ψ` truncated at the open pasts, transport along `poleIso` (which carries the pole kernels
to the pole kernels), and the null new ambient time `T`. -/
theorem poleTruncCorrespondence_tendsto {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (ψ : ℕ → ℕ) (hψ : StrictMono ψ)
    (X : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit (o.map ψ)).flow.SpaceTime)
    (hXc : (L.C.reindex (Option.map ψ)).PointConvergesWithin (fun o => (X o).time)
      (fun o => (X o).point) ∅)
    (hdom : ∀ i, ((X none).time : ℝ) ∈ limitTimes (L.toSmoothSeq.T (ψ i)))
    (hXt : ∀ i, ((X (some i)).time : ℝ) = (X none).time)
    (Finf : MetricFlow.{0} (L.limit.times ∩ Iic ((X none).time : ℝ)))
    (pinf : Finf.Slice ⟨(X none).time, (L.isGreatest_pastTimes (X none)).1⟩)
    (e : FlowIsometry (Finf.restrict (pastTimes_Iio_subset_Iic ((X none).time : ℝ)))
      (L.flow.restrict (inter_subset_left :
        L.limit.times ∩ Iio ((X none).time : ℝ) ⊆ L.limit.times)))
    (he : e.mapConjugateHeatFlow ((Finf.conjugateHeatKernelOfGreatest
        (L.isGreatest_pastTimes (X none)) pinf).restrict Finf
          (pastTimes_Iio_subset_Iic ((X none).time : ℝ))) =
      L.flow.kernelFlowFrom (X none).time (X none).point inter_subset_left
        (fun _ hs => hs.2.le))
    (a b : ℝ) (hab : Icc a b ⊆ L.limit.times ∩ Iic ((X none).time : ℝ)) :
    Tendsto (fun i => ((poleTruncCorrespondence L ψ X hdom hXt Finf e).restrictTime
        (inter_subset_left : (L.limit.times ∩ Iic ((X none).time : ℝ)) ∩ Icc a b ⊆
          L.limit.times ∩ Iic ((X none).time : ℝ))).fDistanceWithin (some i) none
        (rowPoleKernel L ψ X hdom Finf i)
        (Finf.conjugateHeatKernelOfGreatest (L.isGreatest_pastTimes (X none)) pinf) ∅)
      atTop (𝓝 0) := by
  have hTL : ((X none).time : ℝ) ∈ limitTimes Tinf := L.limit.subset (X none).time.2
  obtain ⟨T₁, hT₁, hT₁T⟩ := limitTimes_leftOpen Tinf _ hTL
  have hlem := tendsto_fDistanceWithin_truncate_poleKernel (L.converges.comp_strictMono hψ)
    (L.pairs_index_ordConnected none) L.hConcentrated (fun o => (X o).time)
    (fun o => (X o).point) hXc (T₁ := T₁) hT₁T
    (fun s hs => L.fullyDefined ((limitTimes_ordConnected Tinf).out hT₁ hTL
      ⟨hs.1.le, hs.2.le⟩))
    (fun t ht => L.limit.subset (hab ht).1)
  have hK'K : (limitTimes Tinf ∩ (L.limit.times ∩ Iio ((X none).time : ℝ))) ∩ Icc a b ⊆
      (L.limit.times ∩ Iic ((X none).time : ℝ)) ∩ Icc a b :=
    fun t ht => ⟨⟨ht.1.2.1, mem_Iic.2 (le_of_lt ht.1.2.2)⟩, ht.2⟩
  have hnull : volume (((L.limit.times ∩ Iic ((X none).time : ℝ)) ∩ Icc a b) \
      ((limitTimes Tinf ∩ (L.limit.times ∩ Iio ((X none).time : ℝ))) ∩ Icc a b)) = 0 := by
    refine measure_mono_null (fun t ht => ?_) (measure_singleton ((X none).time : ℝ))
    by_contra hne
    exact ht.2 ⟨⟨L.limit.subset ht.1.1.1, ht.1.1.1,
      lt_of_le_of_ne (mem_Iic.1 ht.1.1.2) hne⟩, ht.1.2⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlem (fun _ => zero_le)
    (fun i => ?_)
  rw [poleTrunc_fDistanceWithin_eq L ψ X hdom hXt Finf e pinf he inter_subset_left i]
  exact fDistanceWithin_truncate_restrictTime_le (L.C.reindex (Option.map ψ))
    (fun _ => inter_subset_left) _ inter_subset_left inter_subset_left inter_subset_left hK'K
    hnull (some i) none _ _

end RicciFlow.Bamler.Structure
