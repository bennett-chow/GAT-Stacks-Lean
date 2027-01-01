/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Static
import RicciFlow.Bamler.MetricFlow.Soliton

/-!
# Static cones

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023,
Definition 3.46 (p. 1159); arXiv 2008.09298v2, the definition "Static cone", display (3.13).
Both editions read the same.

A metric flow `𝒳` over an interval `I` with `sup I = 0`, `0 ∉ I` is a *static cone* if it has a
static model `(X, d, (ν'_{x;τ}))` (Definition 3.40) whose space `(X, d)` is a metric cone with
vertex `x₀`, such that for every `λ ∈ (0, 1]` the radial dilation `ψ_λ` satisfies
`(ψ_λ)_* ν'_{x;τ} = ν'_{ψ_λ(x); λ²τ}` (3.13).

## Formalization choices

- **Cones.** `RadialDilations X` records the vertex and the radial dilations `ψ_λ`, `λ ≥ 0`, of a
  metric cone `C(X')`, `ψ_λ[r, x'] = [λr, x']`: an action of `(ℝ≥0, ·)` with `ψ_1 = id`,
  `d(ψ_λ x, ψ_λ y) = λ d(x, y)`, and radial orbits `d(ψ_a x, ψ_b x) = |a - b| d(x₀, x)`.
  Every Euclidean cone carries this structure. The cone metric itself (its law of cosines) and
  the cross-section `X'` are not formalized; the source uses only the dilations.
- **Display (3.13)** is required, as printed, for `λ ∈ (0, 1]` and every time difference `τ`
  with `λ²τ ∈ I - I`. For soliton times this second condition always holds
  (`IsSolitonTimes.sq_mul_mem_sub`), so the field is not vacuous. Negative differences carry no
  condition in Definition 3.40; requiring (3.13) there does not shrink the class of static cones
  (`StaticConeModel.ofNonneg`).
- **Scales `λ > 1`.** The source notes that (3.13) also holds for `λ > 1` when `I = ℝ_-`. It holds
  for every `I` whenever both elapsed times are time differences
  (`StaticConeModel.map_dilate_measure_of_pos`).
- `IsStaticCone F` asks for soliton times and a static cone model in the universe of the slices.
  `StaticConeModel.isStaticCone` shows that a model in any universe suffices.

## The extended model kernel

Over soliton times the differences `I - I` may be bounded, e.g. `(-1, 1)` for `I = (-1, 0)`. The
dilations extend the model measures to every elapsed time `τ ≥ 0` (`coneKernel`):
`ν̃'_{y;τ} := (ψ_{1/c})_* ν'_{ψ_c(y); c²τ}` for any scale `c > 0` with `c²τ ∈ I - I`.
- It does not depend on `c` (`coneKernel_apply_of_scale`), by (3.13).
- It agrees with `ν'` on differences (`coneKernel_of_mem`).
- It satisfies (3.13) at every scale `λ > 0` (`map_dilate_coneKernel`).
- It satisfies the semigroup law at all elapsed times (`coneKernel_comp`).

Proposition 3.47 is in `StaticConeSoliton.lean`.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal Pointwise

universe u v w

noncomputable section

namespace Bamler

/-- The **radial dilations of a metric cone** with a vertex, the structure used by journal
Definition 3.46: a vertex `x₀` and dilations `ψ_λ`, `λ ≥ 0`, forming an action of `(ℝ≥0, ·)` by
maps multiplying distances by `λ`, whose orbits are the rays from the vertex. For a Euclidean cone
`C(X')` these are `ψ_λ[r, x'] = [λr, x']`. -/
structure RadialDilations (X : Type*) [MetricSpace X] where
  /-- The vertex `x₀`. -/
  vertex : X
  /-- The radial dilation `ψ_λ`. -/
  dilate : ℝ≥0 → X → X
  /-- `ψ_1 = id`. -/
  dilate_one : ∀ x, dilate 1 x = x
  /-- `ψ_{ab} = ψ_a ∘ ψ_b`. -/
  dilate_mul : ∀ a b x, dilate (a * b) x = dilate a (dilate b x)
  /-- `ψ_λ` multiplies distances by `λ`. -/
  dist_dilate : ∀ a x y, dist (dilate a x) (dilate a y) = a * dist x y
  /-- The orbit `λ ↦ ψ_λ(x)` is the ray from the vertex through `x`, at speed `d(x₀, x)`. -/
  dist_dilate_dilate : ∀ a b x, dist (dilate a x) (dilate b x) = |(a : ℝ) - b| * dist vertex x

namespace RadialDilations

variable {X : Type*} [MetricSpace X] (D : RadialDilations X)

/-- The vertex is fixed: `ψ_λ(x₀) = x₀`. -/
@[simp] theorem dilate_vertex (a : ℝ≥0) : D.dilate a D.vertex = D.vertex := by
  have h := D.dist_dilate_dilate a 1 D.vertex
  rw [dist_self, mul_zero, D.dilate_one] at h
  exact dist_eq_zero.mp h

/-- `ψ_0` collapses the cone to its vertex. -/
theorem dilate_zero (x : X) : D.dilate 0 x = D.vertex := by
  have h := D.dist_dilate 0 x D.vertex
  rw [NNReal.coe_zero, zero_mul, D.dilate_vertex] at h
  exact dist_eq_zero.mp h

theorem dist_vertex_dilate (a : ℝ≥0) (x : X) :
    dist D.vertex (D.dilate a x) = a * dist D.vertex x := by
  rw [← D.dist_dilate a D.vertex x, D.dilate_vertex]

theorem dilate_comm (a b : ℝ≥0) (x : X) : D.dilate a (D.dilate b x) = D.dilate b (D.dilate a x) :=
  by rw [← D.dilate_mul, mul_comm, D.dilate_mul]

theorem dilate_inv_dilate {a : ℝ≥0} (ha : a ≠ 0) (x : X) : D.dilate a⁻¹ (D.dilate a x) = x := by
  rw [← D.dilate_mul, inv_mul_cancel₀ ha, D.dilate_one]

theorem dilate_dilate_inv {a : ℝ≥0} (ha : a ≠ 0) (x : X) : D.dilate a (D.dilate a⁻¹ x) = x := by
  rw [← D.dilate_mul, mul_inv_cancel₀ ha, D.dilate_one]

theorem lipschitzWith_dilate (a : ℝ≥0) : LipschitzWith a (D.dilate a) :=
  LipschitzWith.of_dist_le_mul fun x y => (D.dist_dilate a x y).le

theorem continuous_dilate (a : ℝ≥0) : Continuous (D.dilate a) :=
  (D.lipschitzWith_dilate a).continuous

/-- For `λ ≠ 0`, the dilation `ψ_λ` is a homeomorphism with inverse `ψ_{1/λ}`. -/
def dilateHomeomorph {a : ℝ≥0} (ha : a ≠ 0) : X ≃ₜ X where
  toFun := D.dilate a
  invFun := D.dilate a⁻¹
  left_inv := D.dilate_inv_dilate ha
  right_inv := D.dilate_dilate_inv ha
  continuous_toFun := D.continuous_dilate a
  continuous_invFun := D.continuous_dilate a⁻¹

@[simp] theorem coe_dilateHomeomorph {a : ℝ≥0} (ha : a ≠ 0) :
    ⇑(D.dilateHomeomorph ha) = D.dilate a := rfl

section Measure

variable [MeasurableSpace X] [BorelSpace X]

theorem measurable_dilate (a : ℝ≥0) : Measurable (D.dilate a) :=
  (D.continuous_dilate a).measurable

omit [BorelSpace X] in
theorem map_dilate_one (m : Measure X) : m.map (D.dilate 1) = m := by
  have h : D.dilate 1 = id := funext D.dilate_one
  rw [h, Measure.map_id]

theorem map_dilate_map_dilate (m : Measure X) (a b : ℝ≥0) :
    (m.map (D.dilate b)).map (D.dilate a) = m.map (D.dilate (a * b)) := by
  rw [Measure.map_map (D.measurable_dilate a) (D.measurable_dilate b)]
  congr 1
  funext x
  exact (D.dilate_mul a b x).symm

/-- Pushforward by `ψ_λ`, `λ ≠ 0`, is injective on measures. -/
theorem map_dilate_injective {a : ℝ≥0} (ha : a ≠ 0) {m₁ m₂ : Measure X}
    (h : m₁.map (D.dilate a) = m₂.map (D.dilate a)) : m₁ = m₂ := by
  have he : ⇑(D.dilateHomeomorph ha).toMeasurableEquiv = D.dilate a := rfl
  rw [← (D.dilateHomeomorph ha).toMeasurableEquiv.map_symm_map (μ := m₁),
    ← (D.dilateHomeomorph ha).toMeasurableEquiv.map_symm_map (μ := m₂), he, h]

end Measure

/-- Transport of radial dilations along an isometric equivalence. -/
def transport {Y : Type*} [MetricSpace Y] (e : X ≃ᵢ Y) : RadialDilations Y where
  vertex := e D.vertex
  dilate a y := e (D.dilate a (e.symm y))
  dilate_one y := by simp [D.dilate_one]
  dilate_mul a b y := by simp [D.dilate_mul]
  dist_dilate a y z := by rw [e.dist_eq, D.dist_dilate, e.symm.dist_eq]
  dist_dilate_dilate a b y := by
    rw [e.dist_eq, D.dist_dilate_dilate, ← e.dist_eq D.vertex, e.apply_symm_apply]

@[simp] theorem transport_vertex {Y : Type*} [MetricSpace Y] (e : X ≃ᵢ Y) :
    (D.transport e).vertex = e D.vertex := rfl

@[simp] theorem transport_dilate {Y : Type*} [MetricSpace Y] (e : X ≃ᵢ Y) (a : ℝ≥0) (y : Y) :
    (D.transport e).dilate a y = e (D.dilate a (e.symm y)) := rfl

/-- The radial dilations `ψ_λ(x) = λ x` of a real normed space, with vertex `0`. A Euclidean space
`ℝⁿ` is the metric cone over the round sphere `Sⁿ⁻¹`. -/
def ofNormedSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : RadialDilations E where
  vertex := 0
  dilate a x := (a : ℝ) • x
  dilate_one x := by simp
  dilate_mul a b x := by simp [mul_smul]
  dist_dilate a x y := by rw [dist_smul₀, Real.norm_of_nonneg (NNReal.coe_nonneg a)]
  dist_dilate_dilate a b x := by
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, dist_zero_left]

@[simp] theorem ofNormedSpace_vertex (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (ofNormedSpace E).vertex = 0 := rfl

@[simp] theorem ofNormedSpace_dilate (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ≥0) (x : E) : (ofNormedSpace E).dilate a x = (a : ℝ) • x := rfl

end RadialDilations

namespace IsSolitonTimes

variable {I : Set ℝ} (hI : IsSolitonTimes I)
include hI

/-- Nonnegative numbers below a time difference are time differences. -/
theorem mem_sub_of_nonneg_of_le {σ τ : ℝ} (hτ : τ ∈ I - I) (hσ0 : 0 ≤ σ) (hστ : σ ≤ τ) :
    σ ∈ I - I :=
  hI.ordConnected.left_mem_sub_of_add_mem_sub hσ0 (sub_nonneg.mpr hστ) (by rwa [add_sub_cancel])

/-- Time differences are stable under the scalings `τ ↦ λ²τ`, `λ ∈ [0, 1]`; in particular the
display (3.13) is never vacuous. -/
theorem sq_mul_mem_sub {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {τ : ℝ} (hτ : τ ∈ I - I) :
    c ^ 2 * τ ∈ I - I := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_sub.mp hτ
  have hc2 : c ^ 2 ≤ 1 := pow_le_one₀ hc0 hc1
  have hc2' : 0 ≤ c ^ 2 := sq_nonneg c
  refine Set.mem_sub.mpr ⟨b + c ^ 2 * (a - b), hI.ordConnected.uIcc_subset hb ha ?_, b, hb,
    by ring⟩
  rcases le_total b a with hab | hab
  · rw [Set.uIcc_of_le hab]
    exact ⟨by nlinarith, by nlinarith⟩
  · rw [Set.uIcc_of_ge hab]
    exact ⟨by nlinarith, by nlinarith⟩

/-- Soliton time sets have a positive time difference. -/
theorem exists_pos_mem_sub : ∃ τ₀, 0 < τ₀ ∧ τ₀ ∈ I - I := by
  obtain ⟨t, ht⟩ := hI.nonempty
  have h0 := hI.neg ht
  exact ⟨-t / 2, by linarith,
    Set.mem_sub.mpr ⟨t / 2, hI.Ico_subset ht ⟨by linarith, by linarith⟩, t, ht, by ring⟩⟩

/-- Every elapsed time `τ ≥ 0` is brought into the time differences by some scale `c > 0`. -/
theorem exists_coneScale {τ : ℝ} (hτ : 0 ≤ τ) : ∃ c : ℝ≥0, 0 < c ∧ (c : ℝ) ^ 2 * τ ∈ I - I := by
  obtain ⟨τ₀, h0, hm⟩ := hI.exists_pos_mem_sub
  have hpos : 0 < τ₀ / (τ₀ + τ) := div_pos h0 (by linarith)
  have hc2 : ((NNReal.sqrt (Real.toNNReal (τ₀ / (τ₀ + τ))) : ℝ)) ^ 2 = τ₀ / (τ₀ + τ) := by
    rw [← NNReal.coe_pow, NNReal.sq_sqrt, Real.coe_toNNReal _ hpos.le]
  refine ⟨NNReal.sqrt (Real.toNNReal (τ₀ / (τ₀ + τ))),
    NNReal.sqrt_pos.mpr (Real.toNNReal_pos.mpr hpos), hI.mem_sub_of_nonneg_of_le hm ?_ ?_⟩
  · rw [hc2]
    positivity
  · rw [hc2, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith

/-- A chosen scale `c > 0` with `c²τ ∈ I - I`, for an elapsed time `τ ≥ 0`. -/
def coneScale {τ : ℝ} (hτ : 0 ≤ τ) : ℝ≥0 := Classical.choose (hI.exists_coneScale hτ)

theorem coneScale_pos {τ : ℝ} (hτ : 0 ≤ τ) : 0 < hI.coneScale hτ :=
  (Classical.choose_spec (hI.exists_coneScale hτ)).1

theorem sq_coneScale_mul_mem_sub {τ : ℝ} (hτ : 0 ≤ τ) :
    (hI.coneScale hτ : ℝ) ^ 2 * τ ∈ I - I :=
  (Classical.choose_spec (hI.exists_coneScale hτ)).2

end IsSolitonTimes

namespace MetricFlow

variable {I : Set ℝ}

/-- A **static cone model** of a metric flow (journal Definition 3.46): a static model
`(X, d, (ν'_{x;τ}))` (Definition 3.40), radial dilations `ψ_λ` of `(X, d)` about a vertex `x₀`,
and display (3.13): `(ψ_λ)_* ν'_{x;τ} = ν'_{ψ_λ(x); λ²τ}` for `λ ∈ (0, 1]`, at every time
difference `τ` with `λ²τ ∈ I - I`. -/
structure StaticConeModel (F : MetricFlow.{u} I) (X : Type v) [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] extends StaticModel F X where
  /-- The vertex and radial dilations of the cone `(X, d)`. -/
  cone : RadialDilations X
  /-- Display (3.13): `(ψ_λ)_* ν'_{x;τ} = ν'_{ψ_λ(x); λ²τ}` for `λ ∈ (0, 1]`. -/
  map_dilate_measure : ∀ (c : ℝ≥0), 0 < c → c ≤ 1 → ∀ (τ : ℝ) (hτ : τ ∈ I - I)
    (hcτ : (c : ℝ) ^ 2 * τ ∈ I - I) (x : X),
    (measure τ hτ x : Measure X).map (cone.dilate c) =
      (measure ((c : ℝ) ^ 2 * τ) hcτ (cone.dilate c x) : Measure X)

/-- A metric flow is a **static cone** (journal Definition 3.46) if its times form a soliton time
set (an interval with `sup I = 0`, `0 ∉ I`) and it has a static cone model. The model space is
taken in the universe of the slices; `StaticConeModel.isStaticCone` shows that a model in any
universe suffices. -/
def IsStaticCone (F : MetricFlow.{u} I) : Prop :=
  IsSolitonTimes I ∧ ∃ (X : Type u) (_ : MetricSpace X) (_ : MeasurableSpace X)
    (_ : BorelSpace X), Nonempty (StaticConeModel F X)

namespace StaticConeModel

variable {F : MetricFlow.{u} I} {X : Type v} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (S : StaticConeModel F X)

/-- Display (3.13) with the elapsed times given by an equation. -/
theorem map_dilate_measure_of_eq {c : ℝ≥0} (hc0 : 0 < c) (hc1 : c ≤ 1) {τ σ : ℝ}
    (hτ : τ ∈ I - I) (hσ : σ ∈ I - I) (h : (c : ℝ) ^ 2 * τ = σ) (x : X) :
    (S.measure τ hτ x : Measure X).map (S.cone.dilate c) =
      (S.measure σ hσ (S.cone.dilate c x) : Measure X) := by
  subst h
  exact S.map_dilate_measure c hc0 hc1 τ hτ hσ x

/-- **Display (3.13) at every scale `λ > 0`**, whenever both elapsed times are time differences.
The source notes the case `λ > 1` for `I = ℝ_-`; it holds for every `I`, since `ψ_λ = ψ_{1/λ}⁻¹`.
-/
theorem map_dilate_measure_of_pos {c : ℝ≥0} (hc : 0 < c) {τ σ : ℝ} (hτ : τ ∈ I - I)
    (hσ : σ ∈ I - I) (h : (c : ℝ) ^ 2 * τ = σ) (x : X) :
    (S.measure τ hτ x : Measure X).map (S.cone.dilate c) =
      (S.measure σ hσ (S.cone.dilate c x) : Measure X) := by
  rcases le_total c 1 with hc1 | hc1
  · exact S.map_dilate_measure_of_eq hc hc1 hτ hσ h x
  · have hd1 : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
    have hc' : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hc.ne'
    have hστ : ((c⁻¹ : ℝ≥0) : ℝ) ^ 2 * σ = τ := by
      rw [← h, NNReal.coe_inv, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc', one_pow, one_mul]
    have h' := S.map_dilate_measure_of_eq (inv_pos.mpr hc) hd1 hσ hτ hστ (S.cone.dilate c x)
    rw [S.cone.dilate_inv_dilate hc.ne'] at h'
    rw [← h', S.cone.map_dilate_map_dilate, mul_inv_cancel₀ hc.ne', S.cone.map_dilate_one]

/-! ### Transport and the static-cone predicate -/

/-- Transport of a static cone model along an isometric equivalence of model spaces. -/
def transport {Y : Type w} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] (e : X ≃ᵢ Y) :
    StaticConeModel F Y where
  toStaticModel := S.toStaticModel.transport e
  cone := S.cone.transport e
  map_dilate_measure c hc0 hc1 τ hτ hcτ y := by
    simp only [StaticModel.transport_measure, ProbabilityMeasure.toMeasure_map,
      RadialDilations.transport_dilate, e.symm_apply_apply]
    rw [← S.map_dilate_measure c hc0 hc1 τ hτ hcτ,
      Measure.map_map ((S.cone.transport e).measurable_dilate c) e.continuous.measurable,
      Measure.map_map e.continuous.measurable (S.cone.measurable_dilate c)]
    congr 1
    funext z
    simp

@[simp] theorem transport_cone {Y : Type w} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : X ≃ᵢ Y) : (S.transport e).cone = S.cone.transport e := rfl

@[simp] theorem transport_toStaticModel {Y : Type w} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (e : X ≃ᵢ Y) :
    (S.transport e).toStaticModel = S.toStaticModel.transport e := rfl

include S in
/-- A static cone model in any universe makes a flow over soliton times a static cone. -/
theorem isStaticCone (hI : IsSolitonTimes I) : F.IsStaticCone := by
  obtain ⟨t₀, ht₀⟩ := hI.nonempty
  exact ⟨hI, F.Slice ⟨t₀, ht₀⟩, inferInstance, inferInstance, inferInstance,
    ⟨S.transport (S.slice ⟨t₀, ht₀⟩).symm⟩⟩

/-! ### The extended model kernel -/

/-- The extended model measure does not depend on the scale: for `a, b > 0` with `a²τ` and `b²τ`
time differences, `(ψ_{1/a})_* ν'_{ψ_a(y); a²τ} = (ψ_{1/b})_* ν'_{ψ_b(y); b²τ}`. This is where
(3.13) enters. -/
theorem map_dilate_inv_measure_eq {τ : ℝ} {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b)
    (haτ : (a : ℝ) ^ 2 * τ ∈ I - I) (hbτ : (b : ℝ) ^ 2 * τ ∈ I - I) (y : X) :
    (S.measure _ haτ (S.cone.dilate a y) : Measure X).map (S.cone.dilate a⁻¹) =
      (S.measure _ hbτ (S.cone.dilate b y) : Measure X).map (S.cone.dilate b⁻¹) := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hb ha hbτ haτ (le_of_not_ge hab)).symm
  have hb' : b ≠ 0 := hb.ne'
  have hr0 : 0 < a * b⁻¹ := mul_pos ha (inv_pos.mpr hb)
  have hr1 : a * b⁻¹ ≤ 1 := by rwa [mul_inv_le_iff₀ hb, one_mul]
  have hy : S.cone.dilate (a * b⁻¹) (S.cone.dilate b y) = S.cone.dilate a y := by
    rw [← S.cone.dilate_mul, mul_assoc, inv_mul_cancel₀ hb', mul_one]
  have hτr : ((a * b⁻¹ : ℝ≥0) : ℝ) ^ 2 * ((b : ℝ) ^ 2 * τ) = (a : ℝ) ^ 2 * τ := by
    have hb'' : (b : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hb'
    rw [NNReal.coe_mul, NNReal.coe_inv]
    field_simp
  have h := S.map_dilate_measure_of_eq hr0 hr1 hbτ haτ hτr (S.cone.dilate b y)
  rw [hy] at h
  rw [← h, S.cone.map_dilate_map_dilate, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

variable (hI : IsSolitonTimes I)

/-- The **extended model kernel** `ν̃'_{·;τ}` at an elapsed time `τ ≥ 0`:
`ν̃'_{y;τ} = (ψ_{1/c})_* ν'_{ψ_c(y); c²τ}` at the chosen scale `c = hI.coneScale hτ`. By
`coneKernel_apply_of_scale` every scale `c > 0` with `c²τ ∈ I - I` gives the same kernel. -/
def coneKernel (τ : ℝ) (hτ : 0 ≤ τ) : Kernel X X :=
  ((S.kernel ((hI.coneScale hτ : ℝ) ^ 2 * τ) (hI.sq_coneScale_mul_mem_sub hτ)
      (mul_nonneg (sq_nonneg _) hτ)).comap (S.cone.dilate (hI.coneScale hτ))
      (S.cone.measurable_dilate _)).map (S.cone.dilate (hI.coneScale hτ)⁻¹)

instance (τ : ℝ) (hτ : 0 ≤ τ) : IsMarkovKernel (S.coneKernel hI τ hτ) :=
  Kernel.IsMarkovKernel.map _ (S.cone.measurable_dilate _)

/-- The extended model kernel at any admissible scale. -/
theorem coneKernel_apply_of_scale {τ : ℝ} (hτ : 0 ≤ τ) {c : ℝ≥0} (hc : 0 < c) {σ : ℝ}
    (hσ : σ ∈ I - I) (hcσ : (c : ℝ) ^ 2 * τ = σ) (y : X) :
    S.coneKernel hI τ hτ y =
      (S.measure σ hσ (S.cone.dilate c y) : Measure X).map (S.cone.dilate c⁻¹) := by
  subst hcσ
  rw [coneKernel, Kernel.map_apply _ (S.cone.measurable_dilate _), Kernel.comap_apply,
    StaticModel.kernel_apply]
  exact S.map_dilate_inv_measure_eq (hI.coneScale_pos hτ) hc _ hσ y

/-- The extended model kernel depends only on the value of the elapsed time. -/
theorem coneKernel_congr {τ τ' : ℝ} (h : τ = τ') {hτ : 0 ≤ τ} {hτ' : 0 ≤ τ'} :
    S.coneKernel hI τ hτ = S.coneKernel hI τ' hτ' := by
  subst h
  rfl

/-- On time differences the extended model kernel is the model kernel `ν'`. -/
theorem coneKernel_of_mem {τ : ℝ} (hτ : 0 ≤ τ) (hτI : τ ∈ I - I) (y : X) :
    S.coneKernel hI τ hτ y = S.measure τ hτI y := by
  rw [S.coneKernel_apply_of_scale hI hτ one_pos hτI (by simp), inv_one, S.cone.map_dilate_one,
    S.cone.dilate_one]

/-- On time differences the extended model kernel is the model kernel `ν'`, as kernels. -/
theorem coneKernel_eq_kernel {τ : ℝ} (hτ : 0 ≤ τ) (hτI : τ ∈ I - I) :
    S.coneKernel hI τ hτ = S.kernel τ hτI hτ := by
  ext1 y
  rw [S.coneKernel_of_mem hI hτ hτI, StaticModel.kernel_apply]

/-- **Display (3.13) for the extended kernel at every scale `λ > 0`**:
`(ψ_λ)_* ν̃'_{y;τ} = ν̃'_{ψ_λ(y); λ²τ}`. -/
theorem map_dilate_coneKernel {c : ℝ≥0} (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    (hcτ : 0 ≤ (c : ℝ) ^ 2 * τ) (y : X) :
    (S.coneKernel hI τ hτ y).map (S.cone.dilate c) =
      S.coneKernel hI ((c : ℝ) ^ 2 * τ) hcτ (S.cone.dilate c y) := by
  have hb := hI.coneScale_pos hτ
  have hbτ := hI.sq_coneScale_mul_mem_sub hτ
  have hb' : (hI.coneScale hτ : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hb.ne'
  have hc' : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hc.ne'
  rw [S.coneKernel_apply_of_scale hI hτ hb hbτ rfl y, S.cone.map_dilate_map_dilate,
    S.coneKernel_apply_of_scale hI hcτ (c := hI.coneScale hτ * c⁻¹)
      (mul_pos hb (inv_pos.mpr hc)) hbτ (by rw [NNReal.coe_mul, NNReal.coe_inv]; field_simp),
    ← S.cone.dilate_mul, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one, mul_inv, inv_inv, mul_comm]

/-- **Semigroup law for the extended kernel** at all elapsed times:
`ν̃'_{·;τ₁} ∘ ν̃'_{·;τ₂} = ν̃'_{·;τ₁+τ₂}`. -/
theorem coneKernel_comp {τ₁ τ₂ : ℝ} (h₁ : 0 ≤ τ₁) (h₂ : 0 ≤ τ₂) :
    S.coneKernel hI τ₁ h₁ ∘ₖ S.coneKernel hI τ₂ h₂ =
      S.coneKernel hI (τ₁ + τ₂) (add_nonneg h₁ h₂) := by
  have := hI.ordConnected
  have h₁₂ := add_nonneg h₁ h₂
  have hc := hI.coneScale_pos h₁₂
  have hcτ := hI.sq_coneScale_mul_mem_sub h₁₂
  set c := hI.coneScale h₁₂
  have hsplit : (c : ℝ) ^ 2 * τ₁ + (c : ℝ) ^ 2 * τ₂ = (c : ℝ) ^ 2 * (τ₁ + τ₂) := by ring
  have hc₁0 : 0 ≤ (c : ℝ) ^ 2 * τ₁ := mul_nonneg (sq_nonneg _) h₁
  have hc₂0 : 0 ≤ (c : ℝ) ^ 2 * τ₂ := mul_nonneg (sq_nonneg _) h₂
  have hsum : (c : ℝ) ^ 2 * τ₁ + (c : ℝ) ^ 2 * τ₂ ∈ I - I := hsplit ▸ hcτ
  have hc₁ := hI.ordConnected.left_mem_sub_of_add_mem_sub hc₁0 hc₂0 hsum
  have hc₂ := hI.ordConnected.right_mem_sub_of_add_mem_sub hc₁0 hc₂0 hsum
  ext y E hE
  have hpre : MeasurableSet (S.cone.dilate c⁻¹ ⁻¹' E) := S.cone.measurable_dilate _ hE
  rw [Kernel.comp_apply' _ _ _ hE, S.coneKernel_apply_of_scale hI h₂ hc hc₂ rfl y,
    lintegral_map (Kernel.measurable_coe _ hE) (S.cone.measurable_dilate _)]
  simp_rw [S.coneKernel_apply_of_scale hI h₁ hc hc₁ rfl, S.cone.dilate_dilate_inv hc.ne',
    Measure.map_apply (S.cone.measurable_dilate _) hE]
  rw [S.coneKernel_apply_of_scale hI h₁₂ hc hsum hsplit.symm y,
    Measure.map_apply (S.cone.measurable_dilate _) hE]
  have hk := S.kernel_comp_of_ordConnected hc₁0 hc₂0 hsum
  have hk' := congrArg (fun κ : Kernel X X => κ (S.cone.dilate c y) (S.cone.dilate c⁻¹ ⁻¹' E)) hk
  simp only [Kernel.comp_apply' _ _ _ hpre, StaticModel.kernel_apply] at hk'
  exact hk'

end StaticConeModel

/-! ### Negative time differences are immaterial -/

namespace StaticModel

variable {F : MetricFlow.{u} I} {X : Type v} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The static model with its measures at negative time differences replaced by point masses.
Definition 3.40 puts no condition on those measures. -/
def diracNeg (S : StaticModel F X) : StaticModel F X where
  slice := S.slice
  measure τ hτ x := if 0 ≤ τ then S.measure τ hτ x else (Measure.dirac x).toProbabilityMeasure
  map_kernel s t hst x := by
    have h : (0 : ℝ) ≤ t - s := sub_nonneg.mpr hst
    simp only [h, ↓reduceIte]
    exact S.map_kernel s t hst x

theorem diracNeg_measure_of_nonneg (S : StaticModel F X) {τ : ℝ} (hτ : τ ∈ I - I) (h : 0 ≤ τ)
    (x : X) : S.diracNeg.measure τ hτ x = S.measure τ hτ x := by
  simp [diracNeg, h]

end StaticModel

namespace StaticConeModel

variable {F : MetricFlow.{u} I} {X : Type v} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A static cone model from a static model and radial dilations satisfying (3.13) at nonnegative
time differences only: the measures at negative differences are replaced by point masses, which
satisfy (3.13). So quantifying (3.13) over all of `I - I`, as printed, does not shrink the class
of static cones. -/
def ofNonneg (S : StaticModel F X) (D : RadialDilations X)
    (h : ∀ (c : ℝ≥0), 0 < c → c ≤ 1 → ∀ (τ : ℝ) (hτ : τ ∈ I - I)
      (hcτ : (c : ℝ) ^ 2 * τ ∈ I - I), 0 ≤ τ → ∀ x : X,
      (S.measure τ hτ x : Measure X).map (D.dilate c) =
        (S.measure ((c : ℝ) ^ 2 * τ) hcτ (D.dilate c x) : Measure X)) :
    StaticConeModel F X where
  toStaticModel := S.diracNeg
  cone := D
  map_dilate_measure c hc0 hc1 τ hτ hcτ x := by
    by_cases h0 : 0 ≤ τ
    · rw [S.diracNeg_measure_of_nonneg hτ h0,
        S.diracNeg_measure_of_nonneg hcτ (mul_nonneg (sq_nonneg _) h0)]
      exact h c hc0 hc1 τ hτ hcτ h0 x
    · have h0' : ¬ 0 ≤ (c : ℝ) ^ 2 * τ := not_le.mpr
        (mul_neg_of_pos_of_neg (pow_pos (NNReal.coe_pos.mpr hc0) 2) (lt_of_not_ge h0))
      simp only [StaticModel.diracNeg, h0, h0', ↓reduceIte, Measure.toProbabilityMeasure]
      exact Measure.map_dirac' (D.measurable_dilate c) x

@[simp] theorem ofNonneg_cone (S : StaticModel F X) (D : RadialDilations X) (h) :
    (ofNonneg S D h).cone = D := rfl

@[simp] theorem ofNonneg_slice (S : StaticModel F X) (D : RadialDilations X) (h) (t : I) :
    (ofNonneg S D h).slice t = S.slice t := rfl

theorem ofNonneg_measure (S : StaticModel F X) (D : RadialDilations X) (h) {τ : ℝ}
    (hτ : τ ∈ I - I) (h0 : 0 ≤ τ) (x : X) :
    (ofNonneg S D h).measure τ hτ x = S.measure τ hτ x :=
  S.diracNeg_measure_of_nonneg hτ h0 x

end StaticConeModel

/-- A static cone is static. -/
theorem IsStaticCone.isStatic {F : MetricFlow.{u} I} (h : F.IsStaticCone) : F.IsStatic := by
  obtain ⟨-, X, _, _, _, ⟨S⟩⟩ := h
  exact ⟨X, inferInstance, inferInstance, inferInstance, ⟨S.toStaticModel⟩⟩

end MetricFlow

end Bamler
