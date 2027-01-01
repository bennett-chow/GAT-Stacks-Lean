/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.GaussianReduction
import RicciFlow.Bamler.MetricFlow.GaussianQuantileCalculus
import RicciFlow.Bamler.MetricFlow.ForwardHeat
import RicciFlow.Bamler.MetricFlow.Support
import RicciFlow.Probability.Kernel.Integral

/-!
# The ghost-point extension of a metric flow

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 9.12
(TeX l.4969–4990) and Claim 9.12.1 in its proof: the base-time step (TeX l.5076–5080) asserts
that heat flows started at a chart time `t̃` pull back to functions continuous up to `t̃`, citing
Proposition 3.40(f) (TeX l.1428), which covers left-open intervals only. Plan: scout S-GS. Flow:
the ghost-sheet flow of scout S-TI3, verified by V-TI3, in its dimension-0 form.

Given a metric flow `G` over `I` with slice diameters `≤ D` and a conjugate heat flow `m` on all
of `I`, `ghostExtension G m D hdiam` adds one ghost point `a_t` to every slice:
- `X_t = G_t ⊔ {a_t}` (`GhostSlice`), old distances truncated at `2 D` (unchanged under the
  diameter bound), and `d(a_t, x) = D` for every old point `x`;
- old rows are the rows of `G`; the ghost row at an earlier time `s < t` is `m_s`, at `s = t` the
  point mass (`ghostRow`, `ghostKernel`).

It is a metric flow (`MetricFlow.ofRestrictedGaussianLaw`): reproduction of the ghost rows is the
reproduction of `m`, and the ghost value of the Gaussian law is `Φ⁻¹(∫ Φ ∘ f dm_s)`, which by
reproduction is `Φ⁻¹(∫ Φ ∘ g dm_t)`, an average of `Φ ∘ g` over `G_t`; the ghost–old Lipschitz
bound follows from the diameter bound.

No backward row charges a ghost point (`ghostExtension_kernel_ghost_eq_zero`), so ghost points lie
outside `sliceSupport` (`ghostPoint_not_mem_sliceSupport`), conjugate heat flows over right-open
intervals give them no mass (`conjugateHeatFlow_ghost_eq_zero`), and heat flows over left-open
intervals are constant along the ghost line (`heatFlow_value_ghost_eq`).

Every theorem here is **P**: a proof about the construction, no new hypothesis.
-/

open Set Filter MeasureTheory Topology ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

/-- **The ghost slice** `X_t = G_t ⊔ {a_t}` of the ghost-sheet flow (S-TI3/V-TI3; Thm 9.12,
Claim 9.12.1, TeX l.4969–4990, l.5076–5080; plan S-GS): `none` is the ghost point, `some x` the
old point `x`. -/
def GhostSlice (α : Type u) (_D : ℝ) : Type u := Option α

namespace GhostSlice

variable {α : Type u} {D : ℝ}

/-- The ghost point `a_t` (Thm 9.12, Claim 9.12.1, TeX l.5076–5080; plan S-GS). -/
def ghost : GhostSlice α D := (none : Option α)

/-- The old-slice inclusion `G_t → X_t` (Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan S-GS). -/
def old (D : ℝ) (x : α) : GhostSlice α D := (some x : Option α)

/-- Old points are not the ghost point (Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan S-GS). -/
theorem old_ne_ghost (x : α) : (old D x : GhostSlice α D) ≠ ghost := Option.some_ne_none x

/-- The old-slice inclusion is injective (Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan S-GS). -/
theorem injective_old : Function.Injective (old D : α → GhostSlice α D) :=
  Option.some_injective α

/-- Every ghost-slice point is the ghost point or old (Thm 9.12, Claim 9.12.1, TeX l.4969–4990;
plan S-GS). -/
theorem eq_ghost_or_exists_eq_old (p : GhostSlice α D) : p = ghost ∨ ∃ x, p = old D x := by
  rcases p with _ | x
  · exact Or.inl rfl
  · exact Or.inr ⟨x, rfl⟩

/-- Old points are the non-ghost points (Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan S-GS). -/
theorem range_old : range (old D : α → GhostSlice α D) = {ghost}ᶜ := by
  ext p
  rcases p with _ | x
  · exact ⟨fun ⟨x, hx⟩ => absurd hx (old_ne_ghost x), fun h => (h rfl).elim⟩
  · exact ⟨fun _ => old_ne_ghost x, fun _ => ⟨x, rfl⟩⟩

/-- The distance of the ghost slice (S-TI3/V-TI3; Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan
S-GS): old distances truncated at `2 D`, ghost-to-old distance `D`. -/
def ghostDist [Dist α] (D : ℝ) : Option α → Option α → ℝ
  | none, none => 0
  | some x, some y => min (dist x y) (2 * D)
  | none, some _ => D
  | some _, none => D

/-- Truncation is subadditive (the triangle inequality of `ghostDist`; Thm 9.12, Claim 9.12.1, TeX
l.4969–4990; plan S-GS). -/
private theorem min_add_le_add_min {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    min (a + b) c ≤ min a c + min b c := by
  rcases le_total a c with h₁ | h₁
  · rcases le_total b c with h₂ | h₂
    · rw [min_eq_left h₁, min_eq_left h₂]
      exact min_le_left _ _
    · rw [min_eq_left h₁, min_eq_right h₂]
      linarith [min_le_right (a + b) c]
  · rw [min_eq_right h₁]
    linarith [min_le_right (a + b) c, le_min hb hc]

/-- The ghost-slice metric (S-TI3/V-TI3; Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan S-GS). -/
instance instMetricSpace [MetricSpace α] [Fact (0 < D)] : MetricSpace (GhostSlice α D) where
  dist p q := ghostDist D p q
  dist_self p := by
    have hD : (0 : ℝ) < D := Fact.out
    cases p <;> simp [ghostDist, hD.le]
  dist_comm p q := by cases p <;> cases q <;> simp [ghostDist, dist_comm]
  dist_triangle p q r := by
    have hD : (0 : ℝ) < D := Fact.out
    have hm (x y : α) : 0 ≤ min (dist x y) (2 * D) ∧ min (dist x y) (2 * D) ≤ 2 * D :=
      ⟨le_min dist_nonneg (by linarith), min_le_right _ _⟩
    rcases p with _ | x <;> rcases q with _ | y <;> rcases r with _ | z <;>
      simp only [ghostDist]
    · exact le_of_eq (add_zero 0).symm
    · linarith
    · linarith
    · linarith [(hm y z).1]
    · linarith
    · linarith [(hm x z).2]
    · linarith [(hm x y).1]
    · exact (min_le_min_right _ (dist_triangle x y z)).trans
        (min_add_le_add_min dist_nonneg dist_nonneg (by linarith))
  eq_of_dist_eq_zero {p q} h := by
    have hD : (0 : ℝ) < D := Fact.out
    rcases p with _ | x <;> rcases q with _ | y <;> simp only [ghostDist] at h
    · rfl
    · exact absurd h hD.ne'
    · exact absurd h hD.ne'
    · rcases min_eq_iff.1 h with ⟨h0, -⟩ | ⟨h0, -⟩
      · rw [dist_eq_zero.1 h0]
      · linarith

/-- The Borel structure of the ghost slice (Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan S-GS). -/
instance instMeasurableSpace [MetricSpace α] [Fact (0 < D)] :
    MeasurableSpace (GhostSlice α D) :=
  borel _

/-- The ghost slice is a Borel space (Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan S-GS). -/
instance instBorelSpace [MetricSpace α] [Fact (0 < D)] : BorelSpace (GhostSlice α D) := ⟨rfl⟩

variable [MetricSpace α] [Fact (0 < D)]

/-- The ghost point is at distance `D` from old points (Thm 9.12, Claim 9.12.1, TeX l.4969–4990;
plan S-GS). -/
theorem dist_ghost_old (x : α) : dist (ghost : GhostSlice α D) (old D x) = D := rfl

/-- Old distances are truncated at `2 D` (Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan S-GS). -/
theorem dist_old_old (x y : α) :
    dist (old D x : GhostSlice α D) (old D y) = min (dist x y) (2 * D) := rfl

/-- The old-slice inclusion is `1`-Lipschitz (Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan
S-GS). -/
theorem lipschitzWith_old : LipschitzWith 1 (old D : α → GhostSlice α D) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul, dist_old_old]
    exact min_le_left _ _

/-- The old-slice inclusion is continuous (Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan S-GS). -/
theorem continuous_old : Continuous (old D : α → GhostSlice α D) :=
  lipschitzWith_old.continuous

/-- Under the diameter bound the inclusion of the old slice is an isometry (Thm 9.12,
Claim 9.12.1, TeX l.4969–4990; plan S-GS). -/
theorem isometry_old (h : ∀ x y : α, dist x y ≤ D) : Isometry (old D : α → GhostSlice α D) :=
  Isometry.of_dist_eq fun x y => by
    rw [dist_old_old, min_eq_left]
    linarith [h x y, (Fact.out : (0 : ℝ) < D)]

/-- The old-slice inclusion is uniformly inducing (Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan
S-GS). -/
theorem isUniformInducing_old : IsUniformInducing (old D : α → GhostSlice α D) := by
  have hD : (0 : ℝ) < D := Fact.out
  refine Metric.isUniformInducing_iff.2 ⟨lipschitzWith_old.uniformContinuous, fun δ hδ =>
    ⟨min δ (2 * D), lt_min hδ (by linarith), fun {a b} hab => ?_⟩⟩
  rw [dist_old_old] at hab
  by_contra hle
  exact (min_le_min_right _ (not_lt.1 hle)).not_gt hab

/-- The ghost point is isolated: its ball of radius `D` is itself (Thm 9.12, Claim 9.12.1, TeX
l.4969–4990; plan S-GS). -/
theorem isOpen_singleton_ghost : IsOpen ({ghost} : Set (GhostSlice α D)) := by
  rw [Metric.isOpen_iff]
  rintro p rfl
  refine ⟨D, Fact.out, fun q hq => ?_⟩
  rcases q with _ | x
  · rfl
  · exact (lt_irrefl D hq).elim

/-- The old-slice inclusion is a closed embedding (Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan
S-GS). -/
theorem isClosedEmbedding_old : IsClosedEmbedding (old D : α → GhostSlice α D) :=
  ⟨(IsUniformEmbedding.mk isUniformInducing_old injective_old).isEmbedding, by
    rw [range_old]
    exact isOpen_singleton_ghost.isClosed_compl⟩

/-- The old-slice inclusion is a measurable embedding (Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan
S-GS). -/
theorem measurableEmbedding_old [MeasurableSpace α] [BorelSpace α] :
    MeasurableEmbedding (old D : α → GhostSlice α D) :=
  isClosedEmbedding_old.measurableEmbedding

/-- Ghost slices of complete slices are complete (Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan
S-GS). -/
instance instCompleteSpace [CompleteSpace α] : CompleteSpace (GhostSlice α D) := by
  refine completeSpace_of_isComplete_univ ?_
  rw [← compl_union_self ({ghost} : Set (GhostSlice α D)), ← range_old]
  exact isUniformInducing_old.isComplete_range.union isCompact_singleton.isComplete

/-- Ghost slices of separable slices are separable (Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan
S-GS). -/
instance instSeparableSpace [TopologicalSpace.SeparableSpace α] :
    TopologicalSpace.SeparableSpace (GhostSlice α D) := by
  rw [← TopologicalSpace.isSeparable_univ_iff,
    ← compl_union_self ({ghost} : Set (GhostSlice α D)), ← range_old]
  exact (TopologicalSpace.isSeparable_range continuous_old).union
    (countable_singleton _).isSeparable

/-- Pushforwards do not charge the ghost point (Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan
S-GS). -/
theorem map_old_apply_ghost [MeasurableSpace α] [BorelSpace α] (μ : Measure α) :
    μ.map (old D) {(ghost : GhostSlice α D)} = 0 := by
  rw [measurableEmbedding_old.map_apply]
  convert measure_empty (μ := μ)
  exact eq_empty_of_forall_notMem fun x hx => old_ne_ghost x hx

end GhostSlice

open GhostSlice


section Engine

variable {I : Set ℝ} (G : MetricFlow.{u} I) (m : G.ConjugateHeatFlow) (D : ℝ) [Fact (0 < D)]

/-- **The rows of the ghost-point extension** (S-TI3/V-TI3; Thm 9.12, Claim 9.12.1, TeX
l.4969–4990, l.5076–5080; plan S-GS): old rows pushed forward; the ghost row is `m_s` (pushed
forward) for `s < t` and the point mass at `s = t`. -/
def ghostRow (s t : I) (hst : s ≤ t) (p : GhostSlice (G.Slice t) D) :
    Measure (GhostSlice (G.Slice s) D) :=
  Option.elim (p : Option (G.Slice t))
    (if (s : ℝ) < t then (m.probability s : Measure (G.Slice s)).map (GhostSlice.old D)
      else Measure.dirac GhostSlice.ghost)
    (fun x => (G.kernel s t hst x).map (GhostSlice.old D))

variable {G m D}

/-- Old rows of the ghost-point extension (Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan S-GS). -/
theorem ghostRow_old (s t : I) (hst : s ≤ t) (x : G.Slice t) :
    ghostRow G m D s t hst (old D x) = (G.kernel s t hst x).map (old D) :=
  rfl

/-- Earlier-time ghost rows are `m_s` (Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan S-GS). -/
theorem ghostRow_ghost_of_lt {s t : I} (hst : s ≤ t) (h : (s : ℝ) < t) :
    ghostRow G m D s t hst ghost = (m.probability s : Measure (G.Slice s)).map (old D) :=
  ite_eq_left h

/-- The equal-time ghost row is the point mass (Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan
S-GS). -/
theorem ghostRow_ghost_of_not_lt {s t : I} (hst : s ≤ t) (h : ¬ (s : ℝ) < t) :
    ghostRow G m D s t hst ghost = Measure.dirac ghost :=
  ite_eq_right h

/-- **No row from a later time charges the ghost point** (Thm 9.12, Claim 9.12.1, TeX
l.5076–5080; plan S-GS). -/
theorem ghostRow_apply_ghost_eq_zero {s t : I} (hst : s ≤ t) (h : (s : ℝ) < t)
    (p : GhostSlice (G.Slice t) D) : ghostRow G m D s t hst p {ghost} = 0 := by
  obtain rfl | ⟨x, rfl⟩ := eq_ghost_or_exists_eq_old p
  · rw [ghostRow_ghost_of_lt hst h]
    exact map_old_apply_ghost _
  · exact map_old_apply_ghost _

/-- Integration against the ghost row at an earlier time is integration against `m_s` (Thm 9.12,
Claim 9.12.1, TeX l.4969–4990; plan S-GS). -/
theorem integral_ghostRow_ghost {s t : I} (hst : s ≤ t) (h : (s : ℝ) < t)
    (v : GhostSlice (G.Slice s) D → ℝ) :
    ∫ y, v y ∂ghostRow G m D s t hst ghost =
      ∫ y, v (old D y) ∂(m.probability s : Measure (G.Slice s)) := by
  rw [ghostRow_ghost_of_lt hst h]
  exact measurableEmbedding_old.integral_map _

variable (G m D)

/-- The rows of the ghost-point extension depend measurably on the point (Thm 9.12,
Claim 9.12.1, TeX l.4969–4990; plan S-GS). -/
theorem measurable_ghostRow (s t : I) (hst : s ≤ t) : Measurable (ghostRow G m D s t hst) := by
  have h : ghostRow G m D s t hst = Function.extend (old D)
      (fun x => (G.kernel s t hst x).map (old D)) (fun _ => ghostRow G m D s t hst ghost) := by
    funext p
    obtain rfl | ⟨x, rfl⟩ := eq_ghost_or_exists_eq_old p
    · rw [Function.extend_apply']
      rintro ⟨x, hx⟩
      exact old_ne_ghost x hx
    · rw [injective_old.extend_apply]
      rfl
  rw [h]
  exact measurableEmbedding_old.measurable_extend
    ((Measure.measurable_map _ continuous_old.measurable).comp (G.kernel s t hst).measurable)
    measurable_const

/-- **The backward kernel of the ghost-point extension** (S-TI3/V-TI3; Thm 9.12, Claim 9.12.1,
TeX l.4969–4990, l.5076–5080; plan S-GS). -/
def ghostKernel (s t : I) (hst : s ≤ t) :
    Kernel (GhostSlice (G.Slice t) D) (GhostSlice (G.Slice s) D) :=
  ⟨ghostRow G m D s t hst, measurable_ghostRow G m D s t hst⟩

variable {G m D} in
/-- The kernel's rows are `ghostRow` (Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan S-GS). -/
theorem ghostKernel_apply (s t : I) (hst : s ≤ t) (p : GhostSlice (G.Slice t) D) :
    ghostKernel G m D s t hst p = ghostRow G m D s t hst p :=
  rfl

/-- Ghost-kernel rows are probability measures (Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan
S-GS). -/
instance isMarkovKernel_ghostKernel (s t : I) (hst : s ≤ t) :
    IsMarkovKernel (ghostKernel G m D s t hst) := by
  refine ⟨fun p => ?_⟩
  rw [ghostKernel_apply]
  obtain rfl | ⟨x, rfl⟩ := eq_ghost_or_exists_eq_old p
  · by_cases h : (s : ℝ) < t
    · rw [ghostRow_ghost_of_lt hst h]
      infer_instance
    · rw [ghostRow_ghost_of_not_lt hst h]
      infer_instance
  · rw [ghostRow_old]
    infer_instance

/-- Equal-time ghost-kernel rows are point masses (Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan
S-GS). -/
theorem ghostKernel_refl (t : I) : ghostKernel G m D t t le_rfl = Kernel.id := by
  ext1 p
  rw [Kernel.id_apply, ghostKernel_apply]
  obtain rfl | ⟨x, rfl⟩ := eq_ghost_or_exists_eq_old p
  · exact ghostRow_ghost_of_not_lt le_rfl (lt_irrefl _)
  · rw [ghostRow_old, G.kernel_refl, Kernel.id_apply,
      Measure.map_dirac' continuous_old.measurable]

/-- **Reproduction of the ghost kernel** (Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan S-GS): old
rows by the reproduction of `G`, ghost rows by the reproduction of `m`. -/
theorem ghostKernel_comp (r s t : I) (hrs : r ≤ s) (hst : s ≤ t) :
    (ghostKernel G m D r s hrs) ∘ₖ (ghostKernel G m D s t hst) =
      ghostKernel G m D r t (hrs.trans hst) := by
  have hmo : Measurable (old D : G.Slice s → GhostSlice (G.Slice s) D) :=
    continuous_old.measurable
  ext p A hA
  have hκ : Measurable fun q => ghostKernel G m D r s hrs q A := Kernel.measurable_coe _ hA
  have hold : ∀ y, ghostKernel G m D r s hrs (old D y) A = G.kernel r s hrs y (old D ⁻¹' A) :=
    fun y => measurableEmbedding_old.map_apply _ _
  rw [Kernel.comp_apply' _ _ _ hA, ghostKernel_apply, ghostKernel_apply]
  obtain rfl | ⟨x, rfl⟩ := eq_ghost_or_exists_eq_old p
  · by_cases hlt : (s : ℝ) < t
    · rw [ghostRow_ghost_of_lt hst hlt, lintegral_map hκ hmo,
        ghostRow_ghost_of_lt _ (lt_of_le_of_lt hrs hlt), measurableEmbedding_old.map_apply]
      simp_rw [hold]
      rw [m.reproduction r s hrs,
        Measure.bind_apply (continuous_old.measurable hA) (Kernel.aemeasurable _)]
    · have hst' : s = t := Subtype.ext (le_antisymm hst (not_lt.1 hlt))
      subst hst'
      rw [ghostRow_ghost_of_not_lt hst hlt, lintegral_dirac' _ hκ, ghostKernel_apply]
  · rw [ghostRow_old, lintegral_map hκ hmo, ghostRow_old, measurableEmbedding_old.map_apply,
      ← G.kernel_comp r s t hrs hst,
      Kernel.comp_apply' _ _ _ (continuous_old.measurable hA)]
    simp_rw [hold]

/-- `Φ ∘ h` is integrable against a finite measure (the Gaussian law; Thm 9.12, Claim 9.12.1, TeX
l.4969–4990; plan S-GS). -/
private theorem integrable_gaussianProfile_comp {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {h : X → ℝ} (hh : Measurable h) :
    Integrable (fun x => gaussianProfile (h x)) μ :=
  Integrable.of_bound (continuous_gaussianProfile.measurable.comp hh).aestronglyMeasurable 1
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;>
        linarith [(gaussianProfile_mem_Ioo (h x)).1, (gaussianProfile_mem_Ioo (h x)).2])

/-- **The restricted Gaussian law of the ghost kernel** (journal Lemma 3.3 form; Thm 9.12,
Claim 9.12.1, TeX l.4969–4990; plan S-GS): old pairs from the law of `G` applied to `f ∘ old`;
the ghost value `Φ⁻¹(∫ Φ ∘ f dm_s) = Φ⁻¹(∫ Φ ∘ g dm_t)`, within `L D` of every old value by the
diameter bound. -/
theorem restrictedGaussianLaw_ghostKernel (hdiam : ∀ t (x y : G.Slice t), dist x y ≤ D) :
    RestrictedGaussianLaw (ghostKernel G m D) := by
  intro s t hst T hT f hf
  have hfo : LipschitzWith (NNReal.sqrt T)⁻¹ (fun y => f (old D y)) :=
    (hf.comp lipschitzWith_old).weaken (by rw [mul_one])
  obtain ⟨g₀, hg₀, hg₀eq⟩ := G.restrictedGaussianLaw s t hst T hT _ hfo
  set L : ℝ≥0 := (NNReal.sqrt (Real.toNNReal ((t : ℝ) - s) + T))⁻¹ with hL
  have hfm : Measurable fun y => f (old D y) := (hf.continuous.comp continuous_old).measurable
  set c : ℝ := ∫ y, gaussianProfile (f (old D y)) ∂(m.probability s : Measure (G.Slice s))
    with hcdef
  have hc : c ∈ Ioo (0 : ℝ) 1 := integral_gaussianProfile_mem_Ioo _ hfm
  have hg₀m : Measurable g₀ := hg₀.continuous.measurable
  have hcm : c = ∫ x, gaussianProfile (g₀ x) ∂(m.probability t : Measure (G.Slice t)) := by
    have h1 := Measure.integral_kernel_comp (m.probability t : Measure (G.Slice t))
      (G.kernel s t hst.le) (fun y => gaussianProfile (f (old D y)))
      (by rw [← m.reproduction s t hst.le]; exact integrable_gaussianProfile_comp _ hfm)
    rw [← m.reproduction s t hst.le] at h1
    rw [hcdef, h1]
    exact integral_congr_ae (ae_of_all _ fun x => hg₀eq x)
  have hle (y x : G.Slice t) : |g₀ x - g₀ y| ≤ L * D := by
    have h := hg₀.dist_le_mul x y
    rw [Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hdiam t x y) L.coe_nonneg)
  have hint := integrable_gaussianProfile_comp (m.probability t : Measure (G.Slice t)) hg₀m
  have hq := gaussianProfile_gaussianQuantileReal hc
  have hlo (y : G.Slice t) : g₀ y - L * D ≤ gaussianQuantileReal c := by
    refine strictMono_gaussianProfile.le_iff_le.1 ?_
    rw [hq, hcm]
    calc gaussianProfile (g₀ y - L * D)
        = ∫ _, gaussianProfile (g₀ y - L * D) ∂(m.probability t : Measure (G.Slice t)) := by
          simp
      _ ≤ _ := integral_mono (integrable_const _) hint fun x =>
          strictMono_gaussianProfile.monotone (by linarith [(abs_le.1 (hle y x)).1])
  have hhi (y : G.Slice t) : gaussianQuantileReal c ≤ g₀ y + L * D := by
    refine strictMono_gaussianProfile.le_iff_le.1 ?_
    rw [hq, hcm]
    calc _ ≤ ∫ _, gaussianProfile (g₀ y + L * D) ∂(m.probability t : Measure (G.Slice t)) :=
          integral_mono hint (integrable_const _) fun x =>
            strictMono_gaussianProfile.monotone (by linarith [(abs_le.1 (hle y x)).2])
      _ = gaussianProfile (g₀ y + L * D) := by simp
  refine ⟨fun p => Option.elim p (gaussianQuantileReal c) g₀,
    LipschitzWith.of_dist_le_mul fun p q => ?_, fun p => ?_⟩
  · obtain rfl | ⟨x, rfl⟩ := eq_ghost_or_exists_eq_old p <;>
      obtain rfl | ⟨y, rfl⟩ := eq_ghost_or_exists_eq_old q
    · rw [dist_self, dist_self, mul_zero]
    · change dist (gaussianQuantileReal c) (g₀ y) ≤ L * D
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [hlo y, hhi y]
    · change dist (g₀ x) (gaussianQuantileReal c) ≤ L * D
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [hlo x, hhi x]
    · change dist (g₀ x) (g₀ y) ≤ L * min (dist x y) (2 * D)
      rw [min_eq_left (by linarith [hdiam t x y, (Fact.out : (0 : ℝ) < D)])]
      exact hg₀.dist_le_mul x y
  · rw [ghostKernel_apply]
    obtain rfl | ⟨x, rfl⟩ := eq_ghost_or_exists_eq_old p
    · rw [ghostRow_ghost_of_lt _ hst, measurableEmbedding_old.integral_map]
      exact hq.symm
    · rw [ghostRow_old, measurableEmbedding_old.integral_map]
      exact hg₀eq x

variable (hdiam : ∀ t (x y : G.Slice t), dist x y ≤ D)

/-- **The ghost-point extension** of a metric flow `G` with slice diameters `≤ D` along a
conjugate heat flow `m` on all of `I` (the ghost-sheet flow of S-TI3/V-TI3 in dimension `0`;
Thm 9.12, Claim 9.12.1, TeX l.4969–4990, l.5076–5080; plan S-GS). -/
def ghostExtension : MetricFlow.{u} I :=
  MetricFlow.ofRestrictedGaussianLaw (fun t => GhostSlice (G.Slice t) D) (ghostKernel G m D)
    (ghostKernel_refl G m D) (ghostKernel_comp G m D)
    (restrictedGaussianLaw_ghostKernel G m D hdiam)

/-- The slices of the ghost-point extension (Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan S-GS). -/
theorem ghostExtension_slice (t : I) :
    (ghostExtension G m D hdiam).Slice t = GhostSlice (G.Slice t) D :=
  rfl

/-- Kernels of the ghost-point extension (Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan S-GS). -/
theorem ghostExtension_kernel (s t : I) (hst : s ≤ t) :
    (ghostExtension G m D hdiam).kernel s t hst = ghostKernel G m D s t hst :=
  rfl

/-- **The ghost point `a_t`** of the ghost-point extension (S-TI3/V-TI3; Thm 9.12,
Claim 9.12.1, TeX l.5076–5080; plan S-GS). -/
def ghostPoint (t : I) : (ghostExtension G m D hdiam).Slice t :=
  (GhostSlice.ghost : GhostSlice (G.Slice t) D)

/-- **No backward row charges a ghost point** (Thm 9.12, Claim 9.12.1, TeX l.5076–5080; plan
S-GS). -/
theorem ghostExtension_kernel_ghost_eq_zero (s t : I) (hst : s < t)
    (x : (ghostExtension G m D hdiam).Slice t) :
    (ghostExtension G m D hdiam).kernel s t hst.le x {ghostPoint G m D hdiam s} = 0 :=
  ghostRow_apply_ghost_eq_zero hst.le hst x

/-- **Ghost points lie outside the intrinsic support** `sliceSupport` whenever a later time
exists (Thm 9.12, Claim 9.12.1, TeX l.5076–5080; plan S-GS). -/
theorem ghostPoint_not_mem_sliceSupport (s : I) (hs : ∃ t : I, s < t) :
    ghostPoint G m D hdiam s ∉ (ghostExtension G m D hdiam).sliceSupport s := by
  obtain ⟨t, hst⟩ := hs
  rw [sliceSupport_eq_kernel_support _ s t hst (ghostPoint G m D hdiam t)]
  intro hmem
  have h := (Measure.mem_support_iff_forall _).1 hmem {ghostPoint G m D hdiam s}
    (isOpen_singleton_ghost.mem_nhds rfl)
  rw [ghostExtension_kernel_ghost_eq_zero G m D hdiam s t hst] at h
  exact lt_irrefl _ h

/-- **Heat flows over intervals without a least element are constant on the ghost line** (the
Definition 9.11 (4) input of the ghost chart; Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan
S-GS): `u_t(a_t) = ∫ u_s ∘ old dm_s` for every earlier `s`. -/
theorem heatFlow_value_ghost_eq {J : Set ℝ} (hJ : J ⊆ I) (hJl : ∀ t ∈ J, ∃ s ∈ J, s < t)
    (u : ((ghostExtension G m D hdiam).restrict hJ).HeatFlow) (t t' : J) :
    u.value t (ghostPoint G m D hdiam ⟨t, hJ t.2⟩) =
      u.value t' (ghostPoint G m D hdiam ⟨t', hJ t'.2⟩) := by
  have key (s r : J) (hsr : (s : ℝ) < r) : u.value r (ghostPoint G m D hdiam ⟨r, hJ r.2⟩) =
      ∫ y, u.value s (old D y) ∂(m.probability ⟨s, hJ s.2⟩ : Measure (G.Slice ⟨s, hJ s.2⟩)) := by
    exact (u.reproduction s r hsr.le _).trans (integral_ghostRow_ghost (G := G) (m := m)
      (s := ⟨s, hJ s.2⟩) (t := ⟨r, hJ r.2⟩) hsr.le hsr _)
  have hmin : min (t : ℝ) t' ∈ J := by
    rcases le_total (t : ℝ) t' with h | h
    · rw [min_eq_left h]
      exact t.2
    · rw [min_eq_right h]
      exact t'.2
  obtain ⟨s, hs, hst⟩ := hJl _ hmin
  rw [key ⟨s, hs⟩ t (lt_of_lt_of_le hst (min_le_left _ _)),
    key ⟨s, hs⟩ t' (lt_of_lt_of_le hst (min_le_right _ _))]

/-- **Conjugate heat flows over intervals without a greatest element give ghost points no mass**
(the Definition 9.11 (5) input of the ghost chart; Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan
S-GS). -/
theorem conjugateHeatFlow_ghost_eq_zero {J : Set ℝ} (hJ : J ⊆ I)
    (hJr : ∀ s ∈ J, ∃ t ∈ J, s < t)
    (μ : ((ghostExtension G m D hdiam).restrict hJ).ConjugateHeatFlow) (s : J) :
    (μ.probability s : Measure (((ghostExtension G m D hdiam).restrict hJ).Slice s))
      {ghostPoint G m D hdiam ⟨s, hJ s.2⟩} = 0 := by
  obtain ⟨t, ht, hst⟩ := hJr s s.2
  rw [μ.reproduction s ⟨t, ht⟩ hst.le]
  refine (Measure.bind_apply (measurableSet_singleton _) (Kernel.aemeasurable _)).trans ?_
  exact (lintegral_congr fun x => ghostRow_apply_ghost_eq_zero (G := G) (m := m)
    (s := ⟨s, hJ s.2⟩) (t := ⟨t, hJ ht⟩) hst.le hst x).trans lintegral_zero

end Engine

end Bamler.MetricFlow

end
