/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicRescaling
import RicciFlow.Topology.Order.OrdConnectedLUB
import RicciFlow.Analysis.SpecialFunctions.LogRatio

/-!
# Metric solitons

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023,
Definition 3.42 (pp. 1157–1158); arXiv 2008.09298v2, `Def_metric_soliton`.

A pair `(𝒳, (μ_t))` of a metric flow over an interval `I` with `sup I = 0`, `0 ∉ I`, and a chosen
conjugate heat flow is a *metric soliton* if there are:
- a metric space `(X, d)` and a probability measure `μ` on `X`;
- probability measures `ν'_{y;σ}` on `X`;
- surjective isometries `φ_t : (𝒳_t, d_t) → (X, √|t| d)` with `(φ_t)_* μ_t = μ`;

such that `(φ_s)_* ν_{x;s} = ν'_{φ_t(x); log(s/t)}` for all `s ≤ t` in `I`.

**Source corrections**, both approved by supervisor and main-worker review:
- **Distance factor.** The arXiv edition prints `√t d` with `t < 0`. The journal's `√|t| d` is
  used.
- **Parameter sign.** Both editions index the model measures by `t ≤ 0`, but evaluate them at
  `log(s/t)`, which is `≥ 0` for `s ≤ t < 0`. Here they are indexed by `σ ≥ 0` and evaluated at
  `log(s/t)`, as printed.
  - This domain is exactly the realized parameters (`IsSolitonTimes.setOf_log_div_eq_Ici`).
  - Negative parameters are not added.

The slice maps are isometric equivalences onto the scaled model `ScaledMetric (√|t|) X`, so they
remain surjective. Spatial measurability of the model measures is not assumed. At each parameter
it is derived from the kernel equation, giving Markov kernels `S.kernel σ`. No full-support or
concentration assumption is made.

The forward symmetry laws of journal Proposition 3.43 are in `SolitonSymmetry.lean`; the reverse
existence theorem and uniqueness of the potential flow in `SolitonReverse.lean` and
`SelfSimilarMaps.lean`; the variance bound in `SolitonVariance.lean`; products of solitons
(journal Prop. 3.45, `ℓ¹`) in `ProductSolitonL1.lean`.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal

universe u v w

noncomputable section

namespace Bamler

/-- Bamler's soliton time sets: an interval `I` with `sup I = 0` and `0 ∉ I`. -/
structure IsSolitonTimes (I : Set ℝ) : Prop where
  /-- `I` is an interval. -/
  ordConnected : I.OrdConnected
  /-- `sup I = 0`. -/
  isLUB : IsLUB I 0
  /-- The endpoint `0` is excluded. -/
  zero_notMem : (0 : ℝ) ∉ I

namespace IsSolitonTimes

variable {I : Set ℝ} (hI : IsSolitonTimes I)
include hI

theorem nonempty : I.Nonempty := hI.isLUB.nonempty

theorem neg {t : ℝ} (ht : t ∈ I) : t < 0 :=
  lt_of_le_of_ne (hI.isLUB.1 ht) fun h => hI.zero_notMem (h ▸ ht)

/-- Every later negative time belongs to `I`. -/
theorem Ico_subset {t : ℝ} (ht : t ∈ I) : Ico t 0 ⊆ I :=
  hI.ordConnected.Ico_subset_of_isLUB hI.isLUB ht

/-- The `λ²` time scaling keeps `I` invariant for `λ ∈ (0, 1]`. -/
theorem sq_mul_mem {t : ℝ} (ht : t ∈ I) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    c ^ 2 * t ∈ I := by
  have hneg := hI.neg ht
  refine hI.Ico_subset ht ⟨?_, by nlinarith [sq_pos_of_pos hc0]⟩
  nlinarith [pow_le_one₀ (n := 2) hc0.le hc1]

/-- The realized logarithmic elapsed times `log(s/t)`, `s ≤ t` in `I`, are exactly `[0, ∞)`. -/
theorem setOf_log_div_eq_Ici :
    {σ | ∃ s ∈ I, ∃ t ∈ I, s ≤ t ∧ log (s / t) = σ} = Ici 0 := by
  ext σ
  constructor
  · rintro ⟨s, -, t, ht, hst, rfl⟩
    exact log_div_nonneg_of_le_of_neg hst (hI.neg ht)
  · intro hσ
    obtain ⟨s, hs⟩ := hI.nonempty
    have hs0 := hI.neg hs
    have he : exp (-σ) ≤ 1 := exp_le_one_iff.mpr (by linarith [mem_Ici.mp hσ])
    have hpos := exp_pos (-σ)
    refine ⟨s, hs, s * exp (-σ), hI.Ico_subset hs ⟨?_, ?_⟩, ?_, log_div_mul_exp_neg hs0.ne σ⟩
    · nlinarith
    · nlinarith
    · nlinarith

/-- The scaled time `λ² t` for `λ ∈ (0, 1]`. -/
def scaledTime (c : ℝ≥0) (hc0 : 0 < c) (hc1 : c ≤ 1) (t : I) : I :=
  ⟨(c : ℝ) ^ 2 * t, hI.sq_mul_mem t.2 (NNReal.coe_pos.mpr hc0) (NNReal.coe_le_one.mpr hc1)⟩

@[simp] theorem coe_scaledTime (c : ℝ≥0) (hc0 : 0 < c) (hc1 : c ≤ 1) (t : I) :
    (hI.scaledTime c hc0 hc1 t : ℝ) = (c : ℝ) ^ 2 * t := rfl

/-- Scale one leaves every time fixed. -/
theorem scaledTime_one (t : I) : hI.scaledTime 1 one_pos le_rfl t = t :=
  Subtype.ext (by simp)

/-- The canonical time identity `(λ₁λ₂)² t = λ₁²(λ₂² t)`. -/
theorem scaledTime_mul (c₁ c₂ : ℝ≥0) (h₁0 : 0 < c₁) (h₁1 : c₁ ≤ 1) (h₂0 : 0 < c₂)
    (h₂1 : c₂ ≤ 1) (t : I) :
    hI.scaledTime (c₁ * c₂) (mul_pos h₁0 h₂0) (mul_le_one' h₁1 h₂1) t =
      hI.scaledTime c₁ h₁0 h₁1 (hI.scaledTime c₂ h₂0 h₂1 t) := by
  apply Subtype.ext
  simp only [coe_scaledTime, NNReal.coe_mul]
  ring

/-- The parabolically rescaled times `λ² I` lie in `I`, for `λ ∈ (0, 1]`. -/
theorem parabolicTimes_subset (c : ℝ≥0) [NeZero c] (hc1 : c ≤ 1) :
    MetricFlow.parabolicTimes I c 0 ⊆ I := by
  intro t' ht'
  have hc0 : 0 < c := pos_iff_ne_zero.mpr (NeZero.ne c)
  have hcne : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (NeZero.ne c)
  have h := hI.sq_mul_mem (c := (c : ℝ)) (show (t' - 0) / (c : ℝ) ^ 2 ∈ I from ht')
    (NNReal.coe_pos.mpr hc0) (NNReal.coe_le_one.mpr hc1)
  rwa [sub_zero, mul_div_cancel₀ _ (pow_ne_zero 2 hcne)] at h

end IsSolitonTimes

namespace MetricFlow

/-- The distance factor `√|t|` of journal Definition 3.42(1), for `t ≤ 0`. -/
def solitonScale (t : ℝ) : ℝ≥0 := NNReal.sqrt (Real.toNNReal (-t))

theorem solitonScale_pos {t : ℝ} (ht : t < 0) : 0 < solitonScale t :=
  NNReal.sqrt_pos.mpr (Real.toNNReal_pos.mpr (by linarith))

/-- `√|λ² t| = λ √|t|`: the distance factor is compatible with the `λ²` time scaling. -/
theorem solitonScale_sq_mul (c : ℝ≥0) (t : ℝ) :
    solitonScale ((c : ℝ) ^ 2 * t) = c * solitonScale t := by
  unfold solitonScale
  rw [show -((c : ℝ) ^ 2 * t) = (c : ℝ) ^ 2 * (-t) by ring, Real.toNNReal_mul (sq_nonneg _),
    ← NNReal.coe_pow, Real.toNNReal_coe, NNReal.sqrt_mul, NNReal.sqrt_sq]

variable {I : Set ℝ}

/-- A metric soliton model of a metric flow with a chosen conjugate heat flow (journal
Definition 3.42, with the approved parameter and distance corrections; see the module
documentation). -/
structure SolitonModel (hI : IsSolitonTimes I) (F : MetricFlow.{u} I) (μ : F.ConjugateHeatFlow)
    (X : Type v) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] where
  /-- The slice isometries `φ_t : (𝒳_t, d_t) ≃ᵢ (X, √|t| d)`. -/
  slice : ∀ t : I, F.Slice t ≃ᵢ ScaledMetric (solitonScale t) X
  /-- The potential measure `μ` on the model space. -/
  potential : ProbabilityMeasure X
  /-- `(φ_t)_* μ_t = μ`. -/
  map_probability : ∀ t, (μ.probability t : Measure (F.Slice t)).map (fun x => (slice t x).val) =
    potential
  /-- The model measures `ν'_{y;σ}`, for the realized parameters `σ ≥ 0`. -/
  measure : ∀ σ : ℝ, 0 ≤ σ → X → ProbabilityMeasure X
  /-- `(φ_s)_* ν_{x;s} = ν'_{φ_t(x); log(s/t)}`. -/
  map_kernel : ∀ (s t : I) (hst : s ≤ t) (x : F.Slice t),
    (F.kernel s t hst x).map (fun y => (slice s y).val) =
      (measure (log ((s : ℝ) / t)) (log_div_nonneg_of_le_of_neg hst (hI.neg t.2))
        (slice t x).val : Measure X)

/-- `(𝒳, (μ_t))` is a metric soliton (journal Definition 3.42). The conjugate heat flow is chosen
in advance; the model space lies in the universe of the slices. -/
def IsMetricSoliton (F : MetricFlow.{u} I) (μ : F.ConjugateHeatFlow) : Prop :=
  ∃ hI : IsSolitonTimes I, ∃ (X : Type u) (_ : MetricSpace X) (_ : MeasurableSpace X)
    (_ : BorelSpace X), Nonempty (SolitonModel hI F μ X)

namespace SolitonModel

variable {hI : IsSolitonTimes I} {F : MetricFlow.{u} I} {μ : F.ConjugateHeatFlow}
  {X : Type v} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (S : SolitonModel hI F μ X)

/-- The slice map with values in the model space. -/
def phi (t : I) (x : F.Slice t) : X := (S.slice t x).val

/-- The inverse slice map. -/
def phiInv (t : I) (y : X) : F.Slice t := (S.slice t).symm (ScaledMetric.mk y)

@[simp] theorem phi_phiInv (t : I) (y : X) : S.phi t (S.phiInv t y) = y := by
  simp [phi, phiInv]

@[simp] theorem phiInv_phi (t : I) (x : F.Slice t) : S.phiInv t (S.phi t x) = x := by
  simp [phi, phiInv]

theorem phi_injective (t : I) : Function.Injective (S.phi t) :=
  Function.LeftInverse.injective (S.phiInv_phi t)

/-- Slice distances are `√|t|` times model distances. -/
theorem dist_eq (t : I) (x y : F.Slice t) :
    dist x y = solitonScale t * dist (S.phi t x) (S.phi t y) := by
  rw [← (S.slice t).dist_eq x y]
  rfl

/-- The slice map as a measurable equivalence onto the model space. -/
def phiEquiv (t : I) : F.Slice t ≃ᵐ X :=
  haveI : NeZero (solitonScale t) := ⟨(solitonScale_pos (hI.neg t.2)).ne'⟩
  (S.slice t).toHomeomorph.toMeasurableEquiv.trans
    (ScaledMetric.measurableEquiv (solitonScale t) X).symm

theorem coe_phiEquiv (t : I) : ⇑(S.phiEquiv t) = S.phi t := rfl

theorem measurable_phi (t : I) : Measurable (S.phi t) := (S.phiEquiv t).measurable

theorem measurable_phiInv (t : I) : Measurable (S.phiInv t) := (S.phiEquiv t).symm.measurable

/-- Pushforward to the model space is injective on measures. -/
theorem map_phi_injective (t : I) {m₁ m₂ : Measure (F.Slice t)}
    (h : m₁.map (S.phi t) = m₂.map (S.phi t)) : m₁ = m₂ := by
  rw [← (S.phiEquiv t).map_symm_map (μ := m₁), ← (S.phiEquiv t).map_symm_map (μ := m₂),
    coe_phiEquiv, h]

/-- The model measures depend only on the value of the parameter. -/
theorem congr_measure {σ σ' : ℝ} (h : σ = σ') {hσ : 0 ≤ σ} {hσ' : 0 ≤ σ'} (y : X) :
    S.measure σ hσ y = S.measure σ' hσ' y := by
  subst h
  rfl

/-- The kernel equation in terms of `phi`. -/
theorem map_phi_kernel (s t : I) (hst : s ≤ t) (x : F.Slice t) :
    (F.kernel s t hst x).map (S.phi s) =
      (S.measure (log ((s : ℝ) / t)) (log_div_nonneg_of_le_of_neg hst (hI.neg t.2))
        (S.phi t x) : Measure X) :=
  S.map_kernel s t hst x

/-- The pushforward law in terms of `phi`. -/
theorem map_phi_probability (t : I) :
    (μ.probability t : Measure (F.Slice t)).map (S.phi t) = S.potential :=
  S.map_probability t

/-- Zero-parameter law: `ν'_{y;0} = δ_y`. -/
theorem measure_zero (y : X) : (S.measure 0 le_rfl y : Measure X) = Measure.dirac y := by
  obtain ⟨t, ht⟩ := hI.nonempty
  set t' : I := ⟨t, ht⟩
  obtain ⟨x, rfl⟩ : ∃ x, S.phi t' x = y := ⟨S.phiInv t' y, S.phi_phiInv t' y⟩
  have hk := S.map_phi_kernel t' t' le_rfl x
  rw [F.kernel_refl, Kernel.id_apply, Measure.map_dirac' (S.measurable_phi t')] at hk
  rw [S.congr_measure (show (0 : ℝ) = log ((t' : ℝ) / t') by
    rw [div_self (hI.neg ht).ne, log_one])]
  exact hk.symm

/-- The model measure at an elapsed time realized by two times is the transported flow
kernel. -/
theorem measure_log_div_apply (s t : I) (hst : s ≤ t) (y : X) :
    (S.measure (log ((s : ℝ) / t)) (log_div_nonneg_of_le_of_neg hst (hI.neg t.2)) y :
      Measure X) = (F.kernel s t hst (S.phiInv t y)).map (S.phi s) := by
  rw [S.map_phi_kernel, S.phi_phiInv]

/-- The model kernel `ν'_{·;σ}` at a parameter `σ ≥ 0`. Measurability follows from the kernel
equation at a pair of times realizing `σ`. -/
def kernel (σ : ℝ) (hσ : 0 ≤ σ) : Kernel X X where
  toFun y := S.measure σ hσ y
  measurable' := by
    obtain ⟨s, hs, t, ht, hst, he⟩ :=
      (show σ ∈ {σ | ∃ s ∈ I, ∃ t ∈ I, s ≤ t ∧ log (s / t) = σ} from
        hI.setOf_log_div_eq_Ici.symm ▸ hσ)
    let s' : I := ⟨s, hs⟩
    let t' : I := ⟨t, ht⟩
    have hst' : s' ≤ t' := hst
    have heq : (fun y => (S.measure σ hσ y : Measure X)) =
        ((F.kernel s' t' hst').map (S.phi s')).comap (S.phiInv t') (S.measurable_phiInv t') := by
      funext y
      rw [Kernel.comap_apply, Kernel.map_apply _ (S.measurable_phi _), S.congr_measure he.symm]
      exact S.measure_log_div_apply s' t' hst' y
    rw [heq]
    exact Kernel.measurable _

@[simp] theorem kernel_apply (σ : ℝ) (hσ : 0 ≤ σ) (y : X) :
    S.kernel σ hσ y = S.measure σ hσ y := rfl

instance (σ : ℝ) (hσ : 0 ≤ σ) : IsMarkovKernel (S.kernel σ hσ) :=
  ⟨fun y => by rw [kernel_apply]; infer_instance⟩

/-- The kernel equation in Markov-kernel form: `(φ_s)_* ν_{·;s} = ν'_{φ_t(·); log(s/t)}`. -/
theorem map_kernel_eq_comap (s t : I) (hst : s ≤ t) :
    (F.kernel s t hst).map (S.phi s) =
      (S.kernel (log ((s : ℝ) / t)) (log_div_nonneg_of_le_of_neg hst (hI.neg t.2))).comap
        (S.phi t) (S.measurable_phi t) := by
  ext1 x
  rw [Kernel.map_apply _ (S.measurable_phi s), Kernel.comap_apply, kernel_apply,
    S.map_phi_kernel]

/-- Zero-parameter law for the model kernel. -/
theorem kernel_zero : S.kernel 0 le_rfl = Kernel.id := by
  ext1 y
  rw [kernel_apply, Kernel.id_apply, S.measure_zero]


section Comparison

variable {Y : Type w} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  (T : SolitonModel hI F μ Y)

/-- **The model space of a metric soliton is unique up to isometry** (journal Definition 3.42,
used for Example 3.44). For two models of the same metric soliton and a time `t`, the map
`φ'_t ∘ φ_t⁻¹ : X → Y` is an isometric equivalence. -/
def isometryEquiv (t : I) : X ≃ᵢ Y where
  toFun y := T.phi t (S.phiInv t y)
  invFun z := S.phi t (T.phiInv t z)
  left_inv y := by simp
  right_inv z := by simp
  isometry_toFun := by
    refine Isometry.of_dist_eq fun y y' => ?_
    have h₀ : (solitonScale t : ℝ) ≠ 0 :=
      NNReal.coe_ne_zero.mpr (solitonScale_pos (hI.neg t.2)).ne'
    have h := (T.dist_eq t (S.phiInv t y) (S.phiInv t y')).symm.trans (S.dist_eq t _ _)
    rw [S.phi_phiInv, S.phi_phiInv] at h
    exact mul_left_cancel₀ h₀ h

/-- The comparison isometry is `φ'_t ∘ φ_t⁻¹` (used for journal Example 3.44). -/
theorem isometryEquiv_apply (t : I) (y : X) :
    S.isometryEquiv T t y = T.phi t (S.phiInv t y) := rfl

/-- The isometry between two models intertwines their slice maps (used for journal
Example 3.44). -/
theorem isometryEquiv_phi (t : I) (x : F.Slice t) :
    S.isometryEquiv T t (S.phi t x) = T.phi t x := by
  rw [isometryEquiv_apply, phiInv_phi]

/-- **The isometry between two models carries potential to potential** (journal
Definition 3.42 (1)). -/
theorem map_potential_isometryEquiv (t : I) :
    (S.potential : Measure X).map (S.isometryEquiv T t) = T.potential := by
  rw [← S.map_phi_probability t, ← T.map_phi_probability t,
    Measure.map_map (S.isometryEquiv T t).continuous.measurable (S.measurable_phi t)]
  congr 1
  funext x
  exact S.isometryEquiv_phi T t x

end Comparison

end SolitonModel

end MetricFlow

end Bamler
