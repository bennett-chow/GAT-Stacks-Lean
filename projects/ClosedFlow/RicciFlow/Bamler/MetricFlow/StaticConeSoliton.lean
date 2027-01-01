/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.StaticCone
import RicciFlow.Bamler.MetricFlow.SolitonSymmetry
import RicciFlow.Bamler.MetricFlow.ConjugateEvolution

/-!
# Static cones are metric solitons

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023,
Proposition 3.47 (p. 1159); arXiv 2008.09298v2, the proposition after the definition
"Static cone". Both editions read the same.

Let `𝒳` be a static cone over `I` with static model `(X, d, (ν'_{x;τ}))` and vertex `x₀`
(Definition 3.46), and let `(μ_t)_{t ∈ I}` be the conjugate heat flow corresponding to
`(ν'_{x₀;t})_{t ∈ I'}`. Then `(𝒳, (μ_t))` is a metric soliton
(Definition 3.42).

## The potential flow, and a correction

The source does not define `I'`. The flow "corresponding to the vertex" is the conjugate heat
kernel based at the vertex at the excluded time `0`: `(φ_t)_* μ_t = ν'_{x₀; 0 - t}`, so `I' = -I`.
- **Correction (least time).** `-t ∈ I - I` exactly when `t` is not the least element of `I`
  (`IsSolitonTimes.neg_mem_sub_iff`). For `I = [-1, 0)` the model measure `ν'_{x₀;1}` required at
  `t = -1` is not part of the static model (`one_notMem_sub_Ico` in `StaticConeExample.lean`).
- **Definition used.** `coneFlow` sets `(φ_t)_* μ_t = ν̃'_{x₀;-t}` with the extended model kernel of
  `StaticCone.lean`. It agrees with `ν'_{x₀;-t}` wherever that measure exists
  (`map_slice_coneFlow_of_mem`), and it is the only conjugate heat flow doing so (`eq_coneFlow`):
  at a least time the reproduction law determines it.

## The soliton model

The model of Definition 3.42 is the cone `(X, d)` itself (`solitonModel`), with:
- slice maps `ψ_{|t|^{-1/2}} ∘ φ_t : (𝒳_t, d_t) ≃ᵢ (X, √|t| d)`;
- potential measure `μ = ν̃'_{x₀;1}`;
- model measures `ν''_{y;σ} = (ψ_{e^{-σ/2}})_* ν̃'_{y; e^σ - 1}` for `σ ≥ 0`.

Informally, for the Gaussian heat kernels of `ℝⁿ` (not available as a metric flow here) these are
the Ornstein–Uhlenbeck kernels, and `μ` is the Gaussian soliton measure.

The source derives the proposition from Proposition 3.43, whose reverse direction needs
`H`-concentration. The model here is built directly, so no concentration or other extra assumption
is needed. The self-similarities `ψ_λ` of the resulting soliton are the cone dilations in static
coordinates (`slice_psi`).

## Main statements

- `StaticConeModel.isMetricSoliton_of_map_slice`: journal Proposition 3.47.
- `StaticConeModel.existsUnique_coneFlow`: the potential flow exists and is unique.
- `IsStaticCone.exists_isMetricSoliton`: every static cone carries a metric soliton structure.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal Pointwise

universe u v w

noncomputable section

namespace Bamler

namespace IsSolitonTimes

variable {I : Set ℝ} (hI : IsSolitonTimes I)
include hI

/-- The elapsed time `-t = |t|` from `t ∈ I` to the excluded endpoint `0` is a time difference
exactly when `t` is not the least element of `I`. -/
theorem neg_mem_sub_iff {t : ℝ} (ht : t ∈ I) : -t ∈ I - I ↔ ∃ s ∈ I, s < t := by
  constructor
  · intro h
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_sub.mp h
    exact ⟨b, hb, by linarith [hI.neg ha]⟩
  · rintro ⟨s, hs, hst⟩
    have h0 := hI.neg ht
    exact Set.mem_sub.mpr ⟨s - t, hI.Ico_subset hs ⟨by linarith, by linarith⟩, s, hs, by ring⟩

/-- The elapsed time `-t = |t|` from a time `t` to the excluded endpoint `0` is nonnegative. -/
theorem neg_coe_nonneg (t : I) : 0 ≤ -(t : ℝ) := neg_nonneg.mpr (hI.neg t.2).le

/-- Halving keeps a time in `I`. -/
theorem half_mem {t : ℝ} (ht : t ∈ I) : t / 2 ∈ I :=
  hI.Ico_subset ht ⟨by linarith [hI.neg ht], by linarith [hI.neg ht]⟩

/-- The elapsed time `|t/2|` from `t/2` to `0` is a time difference. -/
theorem neg_half_mem_sub {t : ℝ} (ht : t ∈ I) : -(t / 2) ∈ I - I :=
  (hI.neg_mem_sub_iff (hI.half_mem ht)).mpr ⟨t, ht, by linarith [hI.neg ht]⟩

end IsSolitonTimes

namespace MetricFlow

/-- `√|t|² = |t|` for `t ≤ 0`. -/
theorem coe_solitonScale_sq {t : ℝ} (ht : t ≤ 0) : (solitonScale t : ℝ) ^ 2 = -t := by
  rw [solitonScale, ← NNReal.coe_pow, NNReal.sq_sqrt, Real.coe_toNNReal _ (by linarith)]

/-- The model scale `e^{-σ/2}` of a soliton parameter `σ`. -/
def expScale (σ : ℝ) : ℝ≥0 := ⟨exp (-σ / 2), (exp_pos _).le⟩

@[simp] theorem coe_expScale (σ : ℝ) : (expScale σ : ℝ) = exp (-σ / 2) := rfl

theorem coe_expScale_sq (σ : ℝ) : (expScale σ : ℝ) ^ 2 = exp (-σ) := by
  change exp (-σ / 2) ^ 2 = exp (-σ)
  rw [← exp_nat_mul]
  congr 1
  ring

/-- The scale from `t` to `s` in soliton coordinates: `√|t| / √|s| = e^{-log(s/t)/2}`. -/
theorem solitonScale_inv_mul_solitonScale {s t : ℝ} (hs : s < 0) (ht : t < 0) :
    (solitonScale s)⁻¹ * solitonScale t = expScale (log (s / t)) := by
  rw [← sq_eq_sq₀ (by positivity) (by positivity)]
  apply NNReal.eq
  rw [NNReal.coe_pow, NNReal.coe_pow, NNReal.coe_mul, NNReal.coe_inv, mul_pow, inv_pow,
    coe_solitonScale_sq hs.le, coe_solitonScale_sq ht.le, coe_expScale_sq, exp_neg,
    exp_log (div_pos_of_neg_of_neg hs ht)]
  field_simp

variable {I : Set ℝ}

/-- Mixing with a pulled-back kernel is mixing the pushed-forward measure:
`κ(g(·)) ∘ μ = κ ∘ g_* μ`. -/
theorem comap_comp_eq_comp_map {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (κ : Kernel α β) {g : γ → α} (hg : Measurable g) (μ : Measure γ) :
    κ.comap g hg ∘ₘ μ = κ ∘ₘ μ.map g := by
  ext E hE
  rw [Measure.bind_apply hE (Kernel.aemeasurable _), Measure.bind_apply hE (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hE) hg]
  rfl

namespace StaticModel

variable {F : MetricFlow.{u} I} {X : Type v} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (S : StaticModel F X)

/-- Pushforward to the model space is injective on measures. -/
theorem map_slice_injective (t : I) {m₁ m₂ : Measure (F.Slice t)}
    (h : m₁.map (S.slice t) = m₂.map (S.slice t)) : m₁ = m₂ := by
  have he : ⇑(S.slice t).toHomeomorph.toMeasurableEquiv = S.slice t := rfl
  rw [← (S.slice t).toHomeomorph.toMeasurableEquiv.map_symm_map (μ := m₁),
    ← (S.slice t).toHomeomorph.toMeasurableEquiv.map_symm_map (μ := m₂), he, h]

end StaticModel

namespace StaticConeModel

variable {F : MetricFlow.{u} I} {X : Type v} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (S : StaticConeModel F X) (hI : IsSolitonTimes I)

/-! ### The potential flow -/

/-- The probability measures `(φ_t⁻¹)_* ν̃'_{x₀;-t}` of the potential flow. -/
def coneFlowProbability (t : I) : ProbabilityMeasure (F.Slice t) :=
  ⟨(S.coneKernel hI (-t) (hI.neg_coe_nonneg t) S.cone.vertex).map (S.slice t).symm,
    inferInstance⟩

theorem map_slice_coneFlowProbability (t : I) :
    (S.coneFlowProbability hI t : Measure (F.Slice t)).map (S.slice t) =
      S.coneKernel hI (-t) (hI.neg_coe_nonneg t) S.cone.vertex := by
  change ((S.coneKernel hI (-t) _ S.cone.vertex).map (S.slice t).symm).map (S.slice t) = _
  rw [Measure.map_map (S.measurable_slice t) (S.slice t).symm.continuous.measurable,
    IsometryEquiv.self_comp_symm, Measure.map_id]

/-- The **potential flow** of a static cone (journal Proposition 3.47): the conjugate heat flow
based at the vertex at the excluded time `0`, `(φ_t)_* μ_t = ν̃'_{x₀;-t}`. The reproduction law is
the semigroup law of the extended model kernel. -/
def coneFlow : F.ConjugateHeatFlow where
  probability := S.coneFlowProbability hI
  reproduction s t hst := by
    apply S.map_slice_injective s
    rw [S.map_slice_coneFlowProbability, Measure.map_comp _ _ (S.measurable_slice s),
      S.map_kernel_eq_comap s t hst, comap_comp_eq_comp_map, S.map_slice_coneFlowProbability,
      ← S.coneKernel_eq_kernel hI (sub_nonneg.mpr hst) (sub_mem_sub t.2 s.2),
      ← Kernel.comp_apply, S.coneKernel_comp,
      S.coneKernel_congr hI (show (t : ℝ) - s + -t = -s by ring) (hτ' := hI.neg_coe_nonneg s)]

@[simp] theorem coneFlow_probability (t : I) :
    (S.coneFlow hI).probability t = S.coneFlowProbability hI t := rfl

/-- The potential flow in the model space: `(φ_t)_* μ_t = ν̃'_{x₀;-t}`. -/
theorem map_slice_coneFlow (t : I) :
    ((S.coneFlow hI).probability t : Measure (F.Slice t)).map (S.slice t) =
      S.coneKernel hI (-t) (hI.neg_coe_nonneg t) S.cone.vertex :=
  S.map_slice_coneFlowProbability hI t

/-- **The potential flow corresponds to `ν'_{x₀;·}`**: `(φ_t)_* μ_t = ν'_{x₀;-t}` whenever `-t` is a
time difference, that is, whenever `t` is not the least time (`IsSolitonTimes.neg_mem_sub_iff`). -/
theorem map_slice_coneFlow_of_mem (t : I) (h : -(t : ℝ) ∈ I - I) :
    ((S.coneFlow hI).probability t : Measure (F.Slice t)).map (S.slice t) =
      S.measure (-t) h S.cone.vertex := by
  rw [S.map_slice_coneFlow, S.coneKernel_of_mem hI _ h]

/-- **Uniqueness of the potential flow**: a conjugate heat flow with `(φ_t)_* μ_t = ν'_{x₀;-t}` at
every time `t` with `-t ∈ I - I` is the potential flow. At a least time this follows from the
reproduction law. -/
theorem eq_coneFlow (μ : F.ConjugateHeatFlow)
    (hμ : ∀ (t : I) (h : -(t : ℝ) ∈ I - I),
      (μ.probability t : Measure (F.Slice t)).map (S.slice t) = S.measure (-t) h S.cone.vertex) :
    μ = S.coneFlow hI := by
  have heq : ∀ t : I, -(t : ℝ) ∈ I - I → μ.probability t = (S.coneFlow hI).probability t :=
    fun t h => ProbabilityMeasure.toMeasure_injective
      (S.map_slice_injective t (by rw [hμ t h, S.map_slice_coneFlow_of_mem hI t h]))
  apply ConjugateHeatFlow.ext F
  intro t
  let t' : I := ⟨t / 2, hI.half_mem t.2⟩
  have htt' : t ≤ t' := show (t : ℝ) ≤ t / 2 by linarith [hI.neg t.2]
  apply ProbabilityMeasure.toMeasure_injective
  rw [μ.reproduction t t' htt', (S.coneFlow hI).reproduction t t' htt',
    heq t' (hI.neg_half_mem_sub t.2)]

/-- **Self-similarity of the potential flow** in static coordinates:
`(ψ_λ)_* (φ_t)_* μ_t = (φ_{λ²t})_* μ_{λ²t}` for `λ ∈ (0, 1]`. -/
theorem map_dilate_map_slice_coneFlow (c : ℝ≥0) (hc0 : 0 < c) (hc1 : c ≤ 1) (t : I) :
    (((S.coneFlow hI).probability t : Measure (F.Slice t)).map (S.slice t)).map
        (S.cone.dilate c) =
      ((S.coneFlow hI).probability (hI.scaledTime c hc0 hc1 t) : Measure _).map
        (S.slice (hI.scaledTime c hc0 hc1 t)) := by
  rw [S.map_slice_coneFlow, S.map_slice_coneFlow,
    S.map_dilate_coneKernel hI hc0 _ (mul_nonneg (sq_nonneg _) (hI.neg_coe_nonneg t)),
    S.cone.dilate_vertex]
  exact congrFun (congrArg DFunLike.coe (S.coneKernel_congr hI
    (by rw [IsSolitonTimes.coe_scaledTime]; ring))) _

include hI in
/-- The potential flow corresponding to `ν'_{x₀;·}` exists and is unique. -/
theorem existsUnique_coneFlow :
    ∃! μ : F.ConjugateHeatFlow, ∀ (t : I) (h : -(t : ℝ) ∈ I - I),
      (μ.probability t : Measure (F.Slice t)).map (S.slice t) = S.measure (-t) h S.cone.vertex :=
  ⟨S.coneFlow hI, S.map_slice_coneFlow_of_mem hI, fun μ hμ => S.eq_coneFlow hI μ hμ⟩

/-- The potential flow does not change under transport of the model. -/
theorem coneFlow_transport {Y : Type w} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : X ≃ᵢ Y) : (S.transport e).coneFlow hI = S.coneFlow hI := by
  symm
  apply (S.transport e).eq_coneFlow hI
  intro t h
  change ((S.coneFlow hI).probability t : Measure (F.Slice t)).map ((S.slice t).trans e) =
    ((S.measure (-t) h (e.symm (e S.cone.vertex))).map e : ProbabilityMeasure Y)
  rw [ProbabilityMeasure.toMeasure_map, e.symm_apply_apply, ← S.map_slice_coneFlow_of_mem hI t h,
    Measure.map_map e.continuous.measurable (S.measurable_slice t)]
  rfl

/-! ### The soliton model -/

/-- The soliton slice maps `ψ_{|t|^{-1/2}} ∘ φ_t : (𝒳_t, d_t) ≃ᵢ (X, √|t| d)`. -/
def solitonSlice (t : I) : F.Slice t ≃ᵢ ScaledMetric (solitonScale t) X :=
  have hr : solitonScale t ≠ 0 := (solitonScale_pos (hI.neg t.2)).ne'
  IsometryEquiv.mk' (fun x => ScaledMetric.mk (S.cone.dilate (solitonScale t)⁻¹ (S.slice t x)))
    (fun z => (S.slice t).symm (S.cone.dilate (solitonScale t) z.val))
    (fun z => by
      ext
      simp [S.cone.dilate_inv_dilate hr])
    (Isometry.of_dist_eq fun x y => by
      rw [ScaledMetric.dist_mk, S.cone.dist_dilate, (S.slice t).dist_eq, ← mul_assoc,
        NNReal.coe_inv, mul_inv_cancel₀ (NNReal.coe_ne_zero.mpr hr), one_mul])

@[simp] theorem solitonSlice_apply_val (t : I) (x : F.Slice t) :
    (S.solitonSlice hI t x).val = S.cone.dilate (solitonScale t)⁻¹ (S.slice t x) := rfl

/-- The model measures `ν''_{y;σ} = (ψ_{e^{-σ/2}})_* ν̃'_{y; e^σ - 1}`, `σ ≥ 0`. -/
def solitonMeasure (σ : ℝ) (hσ : 0 ≤ σ) (y : X) : ProbabilityMeasure X :=
  ⟨(S.coneKernel hI (exp σ - 1) (sub_nonneg.mpr (one_le_exp hσ)) y).map
      (S.cone.dilate (expScale σ)),
    inferInstance⟩

@[simp] theorem coe_solitonMeasure (σ : ℝ) (hσ : 0 ≤ σ) (y : X) :
    (S.solitonMeasure hI σ hσ y : Measure X) =
      (S.coneKernel hI (exp σ - 1) (sub_nonneg.mpr (one_le_exp hσ)) y).map
        (S.cone.dilate (expScale σ)) := rfl

/-- **The metric soliton model of a static cone** (journal Proposition 3.47). The model space is
the cone `(X, d)`, the slice maps are `ψ_{|t|^{-1/2}} ∘ φ_t`, the potential measure is
`ν̃'_{x₀;1}`, and the model measures are `(ψ_{e^{-σ/2}})_* ν̃'_{y; e^σ - 1}`. -/
def solitonModel : SolitonModel hI F (S.coneFlow hI) X where
  slice := S.solitonSlice hI
  potential := ⟨S.coneKernel hI 1 zero_le_one S.cone.vertex, inferInstance⟩
  map_probability t := by
    have hr := solitonScale_pos (hI.neg t.2)
    have hsq : (((solitonScale t)⁻¹ : ℝ≥0) : ℝ) ^ 2 * -(t : ℝ) = 1 := by
      rw [NNReal.coe_inv, inv_pow, coe_solitonScale_sq (hI.neg t.2).le,
        inv_mul_cancel₀ (neg_ne_zero.mpr (hI.neg t.2).ne)]
    change ((S.coneFlow hI).probability t : Measure (F.Slice t)).map
      (S.cone.dilate (solitonScale t)⁻¹ ∘ S.slice t) = S.coneKernel hI 1 zero_le_one S.cone.vertex
    rw [← Measure.map_map (S.cone.measurable_dilate _) (S.measurable_slice t),
      S.map_slice_coneFlow, S.map_dilate_coneKernel hI (inv_pos.mpr hr) _ (hsq ▸ zero_le_one),
      S.cone.dilate_vertex, S.coneKernel_congr hI hsq]
  measure := S.solitonMeasure hI
  map_kernel s t hst x := by
    have hs := hI.neg s.2
    have ht := hI.neg t.2
    have hrt := solitonScale_pos ht
    have hσ : 0 ≤ exp (log ((s : ℝ) / t)) - 1 :=
      sub_nonneg.mpr (one_le_exp (log_div_nonneg_of_le_of_neg hst ht))
    have hτ : (solitonScale t : ℝ) ^ 2 * (exp (log ((s : ℝ) / t)) - 1) = (t : ℝ) - s := by
      have ht0 : (t : ℝ) ≠ 0 := ht.ne
      rw [coe_solitonScale_sq ht.le, exp_log (div_pos_of_neg_of_neg hs ht)]
      field_simp
      ring
    change (F.kernel s t hst x).map (S.cone.dilate (solitonScale s)⁻¹ ∘ S.slice s) =
      (S.coneKernel hI (exp (log ((s : ℝ) / t)) - 1) hσ
        (S.cone.dilate (solitonScale t)⁻¹ (S.slice t x))).map
        (S.cone.dilate (expScale (log ((s : ℝ) / t))))
    rw [← Measure.map_map (S.cone.measurable_dilate _) (S.measurable_slice s), S.map_kernel,
      ← S.coneKernel_of_mem hI (sub_nonneg.mpr hst) (sub_mem_sub t.2 s.2),
      ← S.cone.dilate_dilate_inv hrt.ne' (S.slice t x),
      S.coneKernel_congr hI hτ.symm (hτ' := hτ ▸ sub_nonneg.mpr hst),
      ← S.map_dilate_coneKernel hI hrt hσ, S.cone.dilate_inv_dilate hrt.ne',
      S.cone.map_dilate_map_dilate,
      solitonScale_inv_mul_solitonScale hs ht]

@[simp] theorem solitonModel_phi (t : I) (x : F.Slice t) :
    (S.solitonModel hI).phi t x = S.cone.dilate (solitonScale t)⁻¹ (S.slice t x) := rfl

theorem solitonModel_potential :
    ((S.solitonModel hI).potential : Measure X) = S.coneKernel hI 1 zero_le_one S.cone.vertex :=
  rfl

theorem solitonModel_measure (σ : ℝ) (hσ : 0 ≤ σ) (y : X) :
    ((S.solitonModel hI).measure σ hσ y : Measure X) =
      (S.coneKernel hI (exp σ - 1) (sub_nonneg.mpr (one_le_exp hσ)) y).map
        (S.cone.dilate (expScale σ)) := rfl

/-- **The self-similarities of the soliton are the cone dilations**: in static coordinates the
map `ψ_λ : 𝒳_t → 𝒳_{λ²t}` of journal Proposition 3.43 is the radial dilation `ψ_λ` of the cone. -/
theorem slice_psi (c : ℝ≥0) (hc0 : 0 < c) (hc1 : c ≤ 1) (t : I) (x : F.Slice t) :
    S.slice (hI.scaledTime c hc0 hc1 t) ((S.solitonModel hI).psi c hc0 hc1 t x) =
      S.cone.dilate c (S.slice t x) := by
  have h := (S.solitonModel hI).phi_psi c hc0 hc1 t x
  rw [solitonModel_phi, solitonModel_phi, IsSolitonTimes.coe_scaledTime] at h
  have hr := solitonScale_pos (hI.neg t.2)
  have h2 := congrArg (S.cone.dilate (solitonScale ((c : ℝ) ^ 2 * t))) h
  rw [S.cone.dilate_dilate_inv
      (solitonScale_pos (show (c : ℝ) ^ 2 * t < 0 from hI.neg (hI.scaledTime c hc0 hc1 t).2)).ne',
    solitonScale_sq_mul, ← S.cone.dilate_mul, mul_assoc, mul_inv_cancel₀ hr.ne', mul_one] at h2
  exact h2

/-! ### Journal Proposition 3.47 -/

/-- The potential flow of a static cone model is the potential flow of a metric soliton. The
model is transported to a slice, so the model space may lie in any universe. -/
theorem isMetricSoliton_coneFlow : IsMetricSoliton F (S.coneFlow hI) := by
  obtain ⟨t₀, ht₀⟩ := hI.nonempty
  have h := S.coneFlow_transport hI (S.slice ⟨t₀, ht₀⟩).symm
  exact ⟨hI, F.Slice ⟨t₀, ht₀⟩, inferInstance, inferInstance, inferInstance,
    ⟨h ▸ (S.transport (S.slice ⟨t₀, ht₀⟩).symm).solitonModel hI⟩⟩

include hI in
/-- **Journal Proposition 3.47.** Let `𝒳` be a flow over soliton times with a static cone model
of vertex `x₀`, and let `(μ_t)` be a conjugate heat flow corresponding to `(ν'_{x₀;·})`:
`(φ_t)_* μ_t = ν'_{x₀;-t}` whenever `-t ∈ I - I` (every time except a least one; see the module
documentation). Then `(𝒳, (μ_t))` is a metric soliton. Such a flow exists and is unique
(`existsUnique_coneFlow`). -/
theorem isMetricSoliton_of_map_slice (μ : F.ConjugateHeatFlow)
    (hμ : ∀ (t : I) (h : -(t : ℝ) ∈ I - I),
      (μ.probability t : Measure (F.Slice t)).map (S.slice t) = S.measure (-t) h S.cone.vertex) :
    IsMetricSoliton F μ := by
  rw [S.eq_coneFlow hI μ hμ]
  exact S.isMetricSoliton_coneFlow hI

end StaticConeModel

/-- **Journal Proposition 3.47**, existence form: every static cone carries a conjugate heat flow
making it a metric soliton. -/
theorem IsStaticCone.exists_isMetricSoliton {F : MetricFlow.{u} I} (h : F.IsStaticCone) :
    ∃ μ : F.ConjugateHeatFlow, F.IsMetricSoliton μ := by
  obtain ⟨hI, X, _, _, _, ⟨S⟩⟩ := h
  exact ⟨S.coneFlow hI, S.isMetricSoliton_coneFlow hI⟩

end MetricFlow

end Bamler
