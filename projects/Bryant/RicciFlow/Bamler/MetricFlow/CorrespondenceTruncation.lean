/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondencePast
/-! # Correspondences of truncated flows
Restrict every flow of a correspondence to an arbitrary truncation of its time domain and the
ambient time set to a subset, with the original ambient slices and embeddings (the restriction
`C|_{I∞_* ∩ I''}` of journal Theorem 6.18). A comparison in the past correspondence of a time
`T` between flows agreeing with given flows on the truncations transports to a comparison in the
truncated correspondence, whose exceptional set gains exactly the ambient times after `T`.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set
open scoped ENNReal
universe u v w
noncomputable section
namespace Bamler.MetricFlow.Correspondence
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A : Set ℝ}

/-- The correspondence of the restrictions of all flows to truncations `S i`, over an ambient
time subset `B`, with the original ambient slices and embeddings. -/
def truncate (C : Correspondence.{u, v} F A) (S : ι → Set ℝ) (hS : ∀ i, S i ⊆ I i)
    {B : Set ℝ} (hB : B ⊆ A) :
    Correspondence.{u, v} (fun i => (F i).restrict (hS i)) B where
  Space t := C.Space ⟨t, hB t.2⟩
  metric _ := C.metric _
  times i := C.times i ∩ S i ∩ B
  subset_domain _ _ h := h.1.2
  subset_ambient _ _ h := h.2
  embedding i t x := C.embedding i ⟨t, t.2.1.1⟩ x
  isometry_embedding i t := C.isometry_embedding i ⟨t, t.2.1.1⟩

@[simp] theorem truncate_times (C : Correspondence.{u, v} F A) (S : ι → Set ℝ)
    (hS : ∀ i, S i ⊆ I i) {B : Set ℝ} (hB : B ⊆ A) (i : ι) :
    (C.truncate S hS hB).times i = C.times i ∩ S i ∩ B := rfl

/-- The truncated correspondence uses the original embeddings. -/
theorem truncate_embedding (C : Correspondence.{u, v} F A) (S : ι → Set ℝ)
    (hS : ∀ i, S i ⊆ I i) {B : Set ℝ} (hB : B ⊆ A) (i : ι) (t : (C.truncate S hS hB).times i) :
    (C.truncate S hS hB).embedding i t = C.embedding i ⟨t, t.2.1.1⟩ := rfl

/-- Transport a comparison in the past correspondence of `T`, between conjugate heat flows
agreeing with given flows on the truncations, to a comparison in the truncated correspondence.
Comparison times not after `T` lie in the truncations; the new exceptional set is the old one
inside the new ambient together with the new ambient times after `T`, and the radius grows by
any `δ` whose square bounds the volume of those later times. The couplings are unchanged. Only
the two parts of the new exceptional set need to be null-measurable, not the ambient set. -/
def AdmissibleComparison.toTruncate (C : Correspondence.{u, v} F A) (S : ι → Set ℝ)
    (hS : ∀ i, S i ⊆ I i) {B : Set ℝ} (hB : B ⊆ A) {T : ℝ} {i j : ι}
    {ν₁ : ((F i).restrict (inter_subset_left : I i ∩ Iic T ⊆ I i)).ConjugateHeatFlow}
    {ν₂ : ((F j).restrict (inter_subset_left : I j ∩ Iic T ⊆ I j)).ConjugateHeatFlow}
    {μ₁ : ((F i).restrict (hS i)).ConjugateHeatFlow}
    {μ₂ : ((F j).restrict (hS j)).ConjugateHeatFlow}
    (h₁ : ∀ s (hs : s ∈ S i) (hs' : s ∈ I i ∩ Iic T),
      ν₁.probability ⟨s, hs'⟩ = μ₁.probability ⟨s, hs⟩)
    (h₂ : ∀ s (hs : s ∈ S j) (hs' : s ∈ I j ∩ Iic T),
      ν₂.probability ⟨s, hs'⟩ = μ₂.probability ⟨s, hs⟩)
    (hdown : ∀ s ∈ B, s ≤ T → (s ∈ C.times i → s ∈ S i) ∧ (s ∈ C.times j → s ∈ S j))
    {J₁ J₂ : Set ℝ} {r δ : ℝ} (D : (C.past T).AdmissibleComparison i j ν₁ ν₂ J₁ r)
    (hEm : NullMeasurableSet (D.exceptional ∩ B) volume)
    (hTm : NullMeasurableSet (B ∩ Ioi T) volume)
    (hδ : 0 ≤ δ) (hvol : volume (B ∩ Ioi T) ≤ ENNReal.ofReal (δ ^ 2))
    (hJ : J₂ ⊆ J₁ ∩ B) :
    (C.truncate S hS hB).AdmissibleComparison i j μ₁ μ₂ J₂ (r + δ) := by
  classical
  have hgood (t : ℝ) (ht : t ∈ B \ (D.exceptional ∩ B ∪ B ∩ Ioi T)) :
      t ∈ (A ∩ Iic T) \ D.exceptional := by
    have hT : t ≤ T := not_lt.mp fun h => ht.2 (Or.inr ⟨ht.1, h⟩)
    exact ⟨⟨hB ht.1, hT⟩, fun he => ht.2 (Or.inl ⟨he, ht.1⟩)⟩
  have hdef (t : ℝ) (ht : t ∈ B \ (D.exceptional ∩ B ∪ B ∩ Ioi T)) :
      t ∈ (C.truncate S hS hB).commonTimes i j := by
    have hc := D.defined (hgood t ht)
    have hT : t ≤ T := (hgood t ht).1.2
    exact ⟨⟨⟨hc.1.1, (hdown t ht.1 hT).1 hc.1.1⟩, ht.1⟩,
      ⟨⟨hc.2.1, (hdown t ht.1 hT).2 hc.2.1⟩, ht.1⟩⟩
  exact {
    positive := add_pos_of_pos_of_nonneg D.positive hδ
    exceptional := D.exceptional ∩ B ∪ B ∩ Ioi T
    measurable_exceptional := hEm.union hTm
    exceptional_subset := union_subset inter_subset_right inter_subset_left
    retained := fun t ht => by
      obtain ⟨htJ, htB⟩ := hJ ht
      have hr := D.retained htJ
      refine ⟨htB, ?_⟩
      rintro (he | he)
      · exact hr.2 he.1
      · exact not_lt.mpr (mem_Iic.mp hr.1.2) (mem_Ioi.mp he.2)
    defined := hdef
    coupling := fun t => D.coupling ⟨t, hgood t t.2⟩
    isCoupling := fun t => by
      have hc := D.isCoupling ⟨t, hgood t t.2⟩
      have hd := hdef t t.2
      rwa [h₁ t hd.1.1.2 _, h₂ t hd.2.1.2 _] at hc
    volume_le := by
      calc volume (D.exceptional ∩ B ∪ B ∩ Ioi T)
          ≤ volume (D.exceptional ∩ B) + volume (B ∩ Ioi T) := measure_union_le _ _
        _ ≤ ENNReal.ofReal (r ^ 2) + ENNReal.ofReal (δ ^ 2) :=
          add_le_add ((measure_mono inter_subset_left).trans D.volume_le) hvol
        _ = ENNReal.ofReal (r ^ 2 + δ ^ 2) := (ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)).symm
        _ ≤ ENNReal.ofReal ((r + δ) ^ 2) :=
          ENNReal.ofReal_le_ofReal (by nlinarith [D.positive])
    kernel_cost_le := fun s t hst =>
      (D.kernel_cost_le ⟨s, hgood s s.2⟩ ⟨t, hgood t t.2⟩ hst).trans
        (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hδ)) }
end Bamler.MetricFlow.Correspondence
