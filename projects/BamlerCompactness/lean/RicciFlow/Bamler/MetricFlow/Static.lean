/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Topology.Order.IntervalDifferences
import RicciFlow.Bamler.MetricFlow.FlowIsometry
import RicciFlow.Bamler.MetricFlow.ParabolicRescaling
import RicciFlow.Bamler.MetricFlow.CollapseExample

/-!
# Static metric flows

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023,
Definition 3.40 (p. 1157); arXiv 2008.09298v2, the definition "Static metric flows". Both
editions read the same.

A *static model* of a metric flow `𝒳` over `I` consists of:
- a metric space `(X, d)`;
- isometries `φ_t : 𝒳_t → X`;
- probability measures `ν'_{y;τ}` on `X`, for `y ∈ X` and every time difference `τ` with
  `I ∩ (τ + I) ≠ ∅`.

They must satisfy `(φ_s)_* ν_{x;s} = ν'_{φ_t(x); t - s}` for all `s ≤ t` in `I` and `x ∈ 𝒳_t`.

Conventions:
- **Slice maps** are isometric equivalences `𝒳_t ≃ᵢ X`, so they stay surjective.
- **Time differences** form Mathlib's pointwise difference set `I - I`, which is the source's
  `{τ | I ∩ (τ + I) ≠ ∅}`. Negative differences belong to the index set, but no equation
  constrains them, so the model measures there are free data.
- **Measurability** is not assumed. At nonnegative differences it is proved, giving Markov kernels
  `S.kernel τ`. These satisfy the identity law, and the semigroup law wherever the required times
  coexist.

Consequences proved here:
- static models restrict to subsets of times and translate with the flow;
- two flows with a common model are flow isometric, so a static flow is flow isometric to its
  time translates over their common times;
- every flow over the empty time set is static;
- the instantaneous-collapse flows are static.

**Scope.** There is no existence statement: a static model is not assumed to come from, or to
produce, a metric flow. Metric solitons, static cones, completion and isometry extension are not
treated.
-/

open MeasureTheory ProbabilityTheory Set
open scoped Pointwise

universe u v w

noncomputable section

namespace Bamler.MetricFlow

variable {I : Set ℝ}

/-- A static model of a metric flow (journal Definition 3.40). It consists of slice isometric
equivalences `φ_t : 𝒳_t ≃ᵢ X` and probability measures `ν'_{y;τ}` for every time difference
`τ ∈ I - I`, satisfying `(φ_s)_* ν_{x;s} = ν'_{φ_t(x); t - s}`. -/
structure StaticModel (F : MetricFlow.{u} I) (X : Type v) [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] where
  /-- The slice isometries `φ_t`. -/
  slice : ∀ t, F.Slice t ≃ᵢ X
  /-- The model measures `ν'_{y;τ}`, indexed by the time differences `τ ∈ I - I`. -/
  measure : ∀ τ ∈ I - I, X → ProbabilityMeasure X
  /-- The kernel equation `(φ_s)_* ν_{x;s} = ν'_{φ_t(x); t - s}`. -/
  map_kernel : ∀ (s t : I) (hst : s ≤ t) (x : F.Slice t),
    (F.kernel s t hst x).map (slice s) =
      (measure ((t : ℝ) - s) (sub_mem_sub t.2 s.2) (slice t x) : Measure X)

/-- A metric flow is static (journal Definition 3.40) if it admits a static model. The model space
is taken in the universe of the slices; `StaticModel.isStatic` shows that a model in any universe
suffices. -/
def IsStatic (F : MetricFlow.{u} I) : Prop :=
  ∃ (X : Type u) (_ : MetricSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X),
    Nonempty (StaticModel F X)

namespace StaticModel

variable {F : MetricFlow.{u} I} {X : Type v} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (S : StaticModel F X)

theorem measurable_slice (t : I) : Measurable (S.slice t) :=
  (S.slice t).continuous.measurable

/-- The model measures depend only on the value of the time difference. -/
theorem congr_measure {τ τ' : ℝ} (h : τ = τ') {hτ : τ ∈ I - I} {hτ' : τ' ∈ I - I} :
    S.measure τ hτ = S.measure τ' hτ' := by
  subst h
  rfl

/-- The model measure at a difference of two times is the transported flow kernel. -/
theorem measure_sub_apply (s t : I) (hst : s ≤ t) (y : X) :
    (S.measure ((t : ℝ) - s) (sub_mem_sub t.2 s.2) y : Measure X) =
      (F.kernel s t hst ((S.slice t).symm y)).map (S.slice s) := by
  rw [S.map_kernel, IsometryEquiv.apply_symm_apply]

/-- Flow kernels over equal time differences agree after transport to the model space. -/
theorem map_kernel_eq_of_sub_eq {s t s' t' : I} (hst : s ≤ t) (hst' : s' ≤ t')
    (h : (t : ℝ) - s = t' - s') {x : F.Slice t} {x' : F.Slice t'}
    (hx : S.slice t x = S.slice t' x') :
    (F.kernel s t hst x).map (S.slice s) = (F.kernel s' t' hst' x').map (S.slice s') := by
  rw [S.map_kernel, S.map_kernel, hx, S.congr_measure h]

/-- The model kernel `ν'_{·;τ}` at a nonnegative time difference, as a kernel on `X`.
Measurability follows from the kernel equation at any pair of times realizing `τ`. -/
def kernel (τ : ℝ) (hτ : τ ∈ I - I) (hτ0 : 0 ≤ τ) : Kernel X X where
  toFun y := S.measure τ hτ y
  measurable' := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_sub.mp hτ
    have hba : (⟨b, hb⟩ : I) ≤ ⟨a, ha⟩ := Subtype.mk_le_mk.mpr (sub_nonneg.mp hτ0)
    have heq : (fun y => (S.measure (a - b) hτ y : Measure X)) =
        ((F.kernel ⟨b, hb⟩ ⟨a, ha⟩ hba).map (S.slice ⟨b, hb⟩)).comap (S.slice ⟨a, ha⟩).symm
          (S.slice _).symm.continuous.measurable := by
      funext y
      rw [Kernel.comap_apply, Kernel.map_apply _ (S.measurable_slice _)]
      exact S.measure_sub_apply ⟨b, hb⟩ ⟨a, ha⟩ hba y
    rw [heq]
    exact Kernel.measurable _

@[simp] theorem kernel_apply (τ : ℝ) (hτ : τ ∈ I - I) (hτ0 : 0 ≤ τ) (y : X) :
    S.kernel τ hτ hτ0 y = S.measure τ hτ y := rfl

instance (τ : ℝ) (hτ : τ ∈ I - I) (hτ0 : 0 ≤ τ) : IsMarkovKernel (S.kernel τ hτ hτ0) :=
  ⟨fun y => by rw [kernel_apply]; infer_instance⟩

/-- The model kernels depend only on the value of the time difference. -/
theorem kernel_congr {τ τ' : ℝ} (h : τ = τ') {hτ : τ ∈ I - I} {hτ' : τ' ∈ I - I}
    {hτ0 : 0 ≤ τ} {hτ0' : 0 ≤ τ'} : S.kernel τ hτ hτ0 = S.kernel τ' hτ' hτ0' := by
  subst h
  rfl

/-- The model kernel at `φ_t(x)` is the transported flow kernel at `x`. -/
theorem kernel_slice_apply (s t : I) (hst : s ≤ t) (x : F.Slice t) :
    S.kernel ((t : ℝ) - s) (sub_mem_sub t.2 s.2) (sub_nonneg.mpr hst) (S.slice t x) =
      (F.kernel s t hst x).map (S.slice s) :=
  (S.map_kernel s t hst x).symm

/-- The kernel equation in Markov-kernel form: `(φ_s)_* ν_{·;s} = ν'_{φ_t(·); t - s}`. -/
theorem map_kernel_eq_comap (s t : I) (hst : s ≤ t) :
    (F.kernel s t hst).map (S.slice s) =
      (S.kernel ((t : ℝ) - s) (sub_mem_sub t.2 s.2) (sub_nonneg.mpr hst)).comap (S.slice t)
        (S.measurable_slice t) := by
  ext1 x
  rw [Kernel.map_apply _ (S.measurable_slice s), Kernel.comap_apply, kernel_slice_apply]

/-- Identity law: `ν'_{y;0} = δ_y`. The difference `0` occurs exactly when `I` is nonempty. -/
theorem kernel_zero (h0 : (0 : ℝ) ∈ I - I) : S.kernel 0 h0 le_rfl = Kernel.id := by
  obtain ⟨a, ha, -, -, -⟩ := Set.mem_sub.mp h0
  set t : I := ⟨a, ha⟩
  ext1 y
  obtain ⟨x, rfl⟩ := (S.slice t).surjective y
  rw [S.kernel_congr (sub_self (t : ℝ)).symm (hτ' := sub_mem_sub t.2 t.2)
      (hτ0' := sub_nonneg.mpr le_rfl), S.kernel_slice_apply t t le_rfl, F.kernel_refl,
    Kernel.id_apply, Kernel.id_apply, Measure.map_dirac' (S.measurable_slice t)]

/-- Semigroup law for three coexisting times `r ≤ s ≤ t`:
`ν'_{·;s-r} ∘ ν'_{·;t-s} = ν'_{·;t-r}`. -/
theorem kernel_comp (r s t : I) (hrs : r ≤ s) (hst : s ≤ t) :
    S.kernel ((s : ℝ) - r) (sub_mem_sub s.2 r.2) (sub_nonneg.mpr hrs) ∘ₖ
        S.kernel ((t : ℝ) - s) (sub_mem_sub t.2 s.2) (sub_nonneg.mpr hst) =
      S.kernel ((t : ℝ) - r) (sub_mem_sub t.2 r.2) (sub_nonneg.mpr (hrs.trans hst)) := by
  ext y E hE
  obtain ⟨x, rfl⟩ := (S.slice t).surjective y
  rw [Kernel.comp_apply' _ _ _ hE, S.kernel_slice_apply s t hst,
    lintegral_map (Kernel.measurable_coe _ hE) (S.measurable_slice s)]
  simp_rw [S.kernel_slice_apply r s hrs, Measure.map_apply (S.measurable_slice r) hE]
  rw [S.kernel_slice_apply r t (hrs.trans hst), Measure.map_apply (S.measurable_slice r) hE,
    ← Kernel.comp_apply' _ _ _ (S.measurable_slice r hE), F.kernel_comp]

/-- Semigroup law in time differences, on an interval of times:
`ν'_{·;τ₁} ∘ ν'_{·;τ₂} = ν'_{·;τ₁+τ₂}` whenever `τ₁ + τ₂` is a time difference. -/
theorem kernel_comp_of_ordConnected [I.OrdConnected] {τ₁ τ₂ : ℝ} (h₁ : 0 ≤ τ₁) (h₂ : 0 ≤ τ₂)
    (h : τ₁ + τ₂ ∈ I - I) :
    S.kernel τ₁ (Set.OrdConnected.left_mem_sub_of_add_mem_sub inferInstance h₁ h₂ h) h₁ ∘ₖ
        S.kernel τ₂ (Set.OrdConnected.right_mem_sub_of_add_mem_sub inferInstance h₁ h₂ h) h₂ =
      S.kernel (τ₁ + τ₂) h (add_nonneg h₁ h₂) := by
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_sub.mp h
  have hm : b + τ₁ ∈ I :=
    Set.OrdConnected.out inferInstance hb ha ⟨by linarith, by linarith⟩
  have hc := S.kernel_comp ⟨b, hb⟩ ⟨b + τ₁, hm⟩ ⟨a, ha⟩ (show b ≤ b + τ₁ by linarith)
    (show b + τ₁ ≤ a by linarith)
  rw [S.kernel_congr (show (b + τ₁ : ℝ) - b = τ₁ by ring),
    S.kernel_congr (show (a : ℝ) - (b + τ₁) = τ₂ by linarith),
    S.kernel_congr (show (a : ℝ) - b = τ₁ + τ₂ by linarith)] at hc
  exact hc

/-! ### Restriction and time translation -/

/-- The static model of a restriction: same model space and slice maps, with model measures on
the smaller difference set `J - J`. -/
def restrict {J : Set ℝ} (hJI : J ⊆ I) : StaticModel (F.restrict hJI) X where
  slice t := S.slice ⟨t, hJI t.2⟩
  measure τ hτ := S.measure τ (sub_subset_sub hJI hJI hτ)
  map_kernel _ _ hst x := S.map_kernel _ _ hst x

@[simp] theorem restrict_slice {J : Set ℝ} (hJI : J ⊆ I) (t : J) :
    (S.restrict hJI).slice t = S.slice ⟨t, hJI t.2⟩ := rfl

@[simp] theorem restrict_measure {J : Set ℝ} (hJI : J ⊆ I) (τ : ℝ) (hτ : τ ∈ J - J) :
    (S.restrict hJI).measure τ hτ = S.measure τ (sub_subset_sub hJI hJI hτ) := rfl

theorem restrict_kernel {J : Set ℝ} (hJI : J ⊆ I) (τ : ℝ) (hτ : τ ∈ J - J) (hτ0 : 0 ≤ τ) :
    (S.restrict hJI).kernel τ hτ hτ0 = S.kernel τ (sub_subset_sub hJI hJI hτ) hτ0 := rfl

/-- Time translation leaves the time differences unchanged. -/
theorem _root_.Bamler.MetricFlow.parabolicTimes_one_sub_self (I : Set ℝ) (t₀ : ℝ) :
    parabolicTimes I 1 t₀ - parabolicTimes I 1 t₀ = I - I := by
  ext τ
  simp only [Set.mem_sub, parabolicTimes, Set.mem_preimage, NNReal.coe_one, one_pow, div_one]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a - t₀, ha, b - t₀, hb, by ring⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a + t₀, by simpa using ha, b + t₀, by simpa using hb, by ring⟩

/-- The static model of the time translate `𝒳_{· - t₀}` (journal Lemma 3.4 at scale one): same
model space and model measures. -/
def timeShift (t₀ : ℝ) : StaticModel (F.parabolicRescale 1 t₀) X where
  slice t' := (ScaledMetric.isometryEquivOne _).symm.trans (S.slice (parabolicPreTime t'))
  measure τ hτ := S.measure τ ((parabolicTimes_one_sub_self I t₀).subset hτ)
  map_kernel s' t' h x := by
    obtain ⟨x, rfl⟩ := (F.parabolicRescaleEquiv 1 t₀ t').surjective x
    rw [parabolicRescale_kernel_apply]
    erw [Measure.map_map
      ((ScaledMetric.isometryEquivOne _).symm.trans
        (S.slice (parabolicPreTime s'))).continuous.measurable
      (MeasurableEquiv.measurable _)]
    change (F.kernel _ _ _ x).map (S.slice (parabolicPreTime s')) = _
    have hτ : ((parabolicPreTime t' : I) : ℝ) - parabolicPreTime s' = (t' : ℝ) - s' := by
      rw [sub_parabolicTimes]
      simp
    rw [S.map_kernel, S.congr_measure hτ]
    rfl

@[simp] theorem timeShift_measure (t₀ : ℝ) (τ : ℝ)
    (hτ : τ ∈ parabolicTimes I 1 t₀ - parabolicTimes I 1 t₀) :
    (S.timeShift t₀).measure τ hτ =
      S.measure τ ((parabolicTimes_one_sub_self I t₀).subset hτ) := rfl

theorem timeShift_kernel (t₀ : ℝ) (τ : ℝ)
    (hτ : τ ∈ parabolicTimes I 1 t₀ - parabolicTimes I 1 t₀) (hτ0 : 0 ≤ τ) :
    (S.timeShift t₀).kernel τ hτ hτ0 =
      S.kernel τ ((parabolicTimes_one_sub_self I t₀).subset hτ) hτ0 := rfl

/-! ### Flow isometries -/

/-- Two flows over the same times with static models on a common model space, and equal model
measures at every nonnegative difference, are flow isometric through `φ'_t⁻¹ ∘ φ_t`. -/
def flowIsometry {G : MetricFlow.{u} I} (S' : StaticModel G X)
    (h : ∀ τ (hτ : τ ∈ I - I), 0 ≤ τ → S.measure τ hτ = S'.measure τ hτ) : FlowIsometry F G where
  slice t := (S.slice t).trans (S'.slice t).symm
  map_kernel s t hst x := by
    have hG := S'.map_kernel s t hst ((S'.slice t).symm (S.slice t x))
    rw [IsometryEquiv.apply_symm_apply, ← h _ _ (sub_nonneg.mpr hst),
      ← S.map_kernel s t hst x] at hG
    calc (F.kernel s t hst x).map ((S.slice s).trans (S'.slice s).symm)
        = ((F.kernel s t hst x).map (S.slice s)).map (S'.slice s).symm := by
          rw [Measure.map_map (S'.slice s).symm.continuous.measurable (S.measurable_slice s)]
          rfl
      _ = G.kernel s t hst ((S'.slice t).symm (S.slice t x)) := by
          rw [← hG, Measure.map_map (S'.slice s).symm.continuous.measurable
            (S'.measurable_slice s), IsometryEquiv.symm_comp_self, Measure.map_id]

@[simp] theorem flowIsometry_slice {G : MetricFlow.{u} I} (S' : StaticModel G X)
    (h : ∀ τ (hτ : τ ∈ I - I), 0 ≤ τ → S.measure τ hτ = S'.measure τ hτ) (t : I) :
    (S.flowIsometry S' h).slice t = (S.slice t).trans (S'.slice t).symm := rfl

/-- Static flows are invariant under time translation: a flow with a static model and its
translate by `t₀` are flow isometric over their common times. -/
def timeShiftFlowIsometry (t₀ : ℝ) :
    FlowIsometryOver F (F.parabolicRescale 1 t₀) (inter_subset_left (t := parabolicTimes I 1 t₀))
      inter_subset_right :=
  (S.restrict inter_subset_left).flowIsometry ((S.timeShift t₀).restrict inter_subset_right)
    fun _ _ _ => rfl

/-! ### Change of model space and the static predicate -/

/-- Transport a static model along an isometric equivalence of model spaces. Static models are
therefore not unique (journal Remark 3.41). -/
def transport {Y : Type w} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] (e : X ≃ᵢ Y) :
    StaticModel F Y where
  slice t := (S.slice t).trans e
  measure τ hτ y := (S.measure τ hτ (e.symm y)).map e
  map_kernel s t hst x := by
    change _ = ((S.measure _ _ (e.symm (e (S.slice t x)))).map e : Measure Y)
    rw [e.symm_apply_apply, ProbabilityMeasure.toMeasure_map, ← S.map_kernel,
      Measure.map_map e.continuous.measurable (S.measurable_slice s)]
    rfl

@[simp] theorem transport_slice {Y : Type w} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : X ≃ᵢ Y) (t : I) : (S.transport e).slice t = (S.slice t).trans e := rfl

@[simp] theorem transport_measure {Y : Type w} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (e : X ≃ᵢ Y) (τ : ℝ) (hτ : τ ∈ I - I) (y : Y) :
    (S.transport e).measure τ hτ y = (S.measure τ hτ (e.symm y)).map e := rfl

/-- Over the empty time set every metric space is a static model: there are no slices and no
time differences. -/
def ofIsEmpty [IsEmpty I] (F : MetricFlow.{u} I) (X : Type v) [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] : StaticModel F X where
  slice t := isEmptyElim t
  measure τ hτ := False.elim (by
    obtain ⟨a, ha, -⟩ := Set.mem_sub.mp hτ
    exact isEmptyElim (⟨a, ha⟩ : I))
  map_kernel s := isEmptyElim s

end StaticModel

/-- Every metric flow over the empty time set is static. -/
theorem isStatic_of_isEmpty [IsEmpty I] (F : MetricFlow.{u} I) : F.IsStatic :=
  ⟨PUnit.{u + 1}, inferInstance, inferInstance, inferInstance,
    ⟨StaticModel.ofIsEmpty F PUnit.{u + 1}⟩⟩

/-- A static model in any universe makes the flow static. -/
theorem StaticModel.isStatic {F : MetricFlow.{u} I} {X : Type v} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (S : StaticModel F X) : F.IsStatic := by
  rcases isEmpty_or_nonempty I with hI | hI
  · exact isStatic_of_isEmpty F
  · obtain ⟨t₀⟩ := hI
    exact ⟨F.Slice t₀, inferInstance, inferInstance, inferInstance,
      ⟨S.transport (S.slice t₀).symm⟩⟩

/-! ### Example: instantaneous collapse -/

/-- The instantaneous-collapse flow on a fixed slice `X` is static. Its model measures are the
point mass at the starting point for `τ = 0` and the collapse point mass otherwise. -/
def instantCollapseStaticModel (I : Set ℝ) (X : Type u) [MetricSpace X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X] (z : X) :
    StaticModel (instantCollapse I X z) X where
  slice _ := IsometryEquiv.refl X
  measure τ _ y :=
    ⟨if τ = 0 then Measure.dirac y else Measure.dirac z, by split_ifs <;> infer_instance⟩
  map_kernel s t hst x := by
    change (collapseKernel I X z s t x).map id =
      if (t : ℝ) - s = 0 then Measure.dirac x else Measure.dirac z
    rw [Measure.map_id]
    by_cases h : s = t
    · subst h
      simp only [collapseKernel, sub_self, eq_self, ↓reduceIte]
      exact Kernel.id_apply x
    · have hne : (t : ℝ) - s ≠ 0 := sub_ne_zero.mpr fun h' => h (Subtype.ext h'.symm)
      simp [collapseKernel, h, hne]

/-- The instantaneous-collapse flows are static. -/
theorem isStatic_instantCollapse (I : Set ℝ) (X : Type u) [MetricSpace X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X] (z : X) :
    (instantCollapse I X z).IsStatic :=
  (instantCollapseStaticModel I X z).isStatic

end Bamler.MetricFlow
