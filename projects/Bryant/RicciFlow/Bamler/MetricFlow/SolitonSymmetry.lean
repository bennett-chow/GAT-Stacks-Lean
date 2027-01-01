/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Soliton
import RicciFlow.Bamler.MetricFlow.FlowIsometryRescaling

/-!
# Self-similarity of metric solitons

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023,
Proposition 3.43, forward direction (p. 1158); arXiv `Prop_metric_soliton_properties`.

For a metric soliton model and `λ ∈ (0, 1]`, let `ψ_λ : 𝒳_t → 𝒳_{λ²t}` be the map with
`φ(ψ_λ(x)) = φ(x)`. Then:
- (a) `ψ_λ` is a flow isometry from the parabolic rescaling of `𝒳` by `λ` onto `𝒳_{λ² I}`
  (`psiFlowIsometry`);
- (b) `ψ_{λ₁} ∘ ψ_{λ₂} = ψ_{λ₁λ₂}`, up to the canonical identification of the equal times
  `(λ₁λ₂)² t = λ₁²(λ₂² t)` (`psi_comp`);
- (c) `(ψ_λ)_* μ_t = μ_{λ²t}` (`map_psi_probability`).

At scale one, `ψ_1` is the identity (`psi_one`). Every law is proved from the model's kernel and
pushforward equations; none is assumed.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal

universe u v

noncomputable section

namespace Bamler.MetricFlow.SolitonModel

variable {I : Set ℝ} {hI : IsSolitonTimes I} {F : MetricFlow.{u} I} {μ : F.ConjugateHeatFlow}
  {X : Type v} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (S : SolitonModel hI F μ X)

/-- Transfer between two slices along the model: `φ_{t₁}⁻¹ ∘ φ_t`. -/
def transfer (t t₁ : I) (x : F.Slice t) : F.Slice t₁ := S.phiInv t₁ (S.phi t x)

@[simp] theorem phi_transfer (t t₁ : I) (x : F.Slice t) :
    S.phi t₁ (S.transfer t t₁ x) = S.phi t x :=
  S.phi_phiInv _ _

theorem transfer_self (t : I) (x : F.Slice t) : S.transfer t t x = x := S.phiInv_phi _ _

theorem transfer_trans (t t₁ t₂ : I) (x : F.Slice t) :
    S.transfer t₁ t₂ (S.transfer t t₁ x) = S.transfer t t₂ x := by
  simp [transfer]

theorem measurable_transfer (t t₁ : I) : Measurable (S.transfer t t₁) :=
  (S.measurable_phiInv t₁).comp (S.measurable_phi t)

theorem phi_sliceCongr {t t' : I} (h : t = t') (x : F.Slice t) :
    S.phi t' (F.sliceCongr h x) = S.phi t x := by
  subst h
  rfl

/-- The self-similarity map `ψ_λ : 𝒳_t → 𝒳_{λ²t}` of journal Proposition 3.43. -/
def psi (c : ℝ≥0) (hc0 : 0 < c) (hc1 : c ≤ 1) (t : I) :
    F.Slice t → F.Slice (hI.scaledTime c hc0 hc1 t) :=
  S.transfer t _

@[simp] theorem phi_psi (c : ℝ≥0) (hc0 : 0 < c) (hc1 : c ≤ 1) (t : I) (x : F.Slice t) :
    S.phi _ (S.psi c hc0 hc1 t x) = S.phi t x :=
  S.phi_transfer _ _ x

/-- At scale one, `ψ_1` is the identity, up to relabelling the equal time `1² t = t`. -/
theorem psi_one (t : I) (x : F.Slice t) :
    S.psi 1 one_pos le_rfl t x = F.sliceCongr (hI.scaledTime_one t).symm x := by
  apply S.phi_injective
  rw [S.phi_sliceCongr, phi_psi]

/-- Proposition 3.43(b): `ψ_{λ₁} ∘ ψ_{λ₂} = ψ_{λ₁λ₂}`, through the canonical identification
`IsSolitonTimes.scaledTime_mul` of the equal times `(λ₁λ₂)² t = λ₁²(λ₂² t)`. -/
theorem psi_comp (c₁ c₂ : ℝ≥0) (h₁0 : 0 < c₁) (h₁1 : c₁ ≤ 1) (h₂0 : 0 < c₂) (h₂1 : c₂ ≤ 1)
    (t : I) (x : F.Slice t) :
    S.psi c₁ h₁0 h₁1 _ (S.psi c₂ h₂0 h₂1 t x) =
      F.sliceCongr (hI.scaledTime_mul c₁ c₂ h₁0 h₁1 h₂0 h₂1 t)
        (S.psi (c₁ * c₂) (mul_pos h₁0 h₂0) (mul_le_one' h₁1 h₂1) t x) := by
  apply S.phi_injective
  rw [S.phi_sliceCongr]
  simp

/-- Proposition 3.43(c): `(ψ_λ)_* μ_t = μ_{λ²t}`. -/
theorem map_psi_probability (c : ℝ≥0) (hc0 : 0 < c) (hc1 : c ≤ 1) (t : I) :
    (μ.probability t : Measure (F.Slice t)).map (S.psi c hc0 hc1 t) =
      μ.probability (hI.scaledTime c hc0 hc1 t) := by
  apply S.map_phi_injective
  rw [show S.psi c hc0 hc1 t = S.transfer t _ from rfl,
    Measure.map_map (S.measurable_phi _) (S.measurable_transfer _ _), S.map_phi_probability]
  have h1 := S.map_phi_probability t
  rw [← h1]
  congr 1
  funext x
  exact S.phi_transfer _ _ x

/-- The slice maps of `ψ_λ`, from the parabolic rescaling of `𝒳` by `λ` onto `𝒳_{λ² I}`. -/
def psiSlice (c : ℝ≥0) [NeZero c] (hc1 : c ≤ 1) (t' : parabolicTimes I c 0) :
    (F.parabolicRescale c 0).Slice t' ≃ᵢ (F.restrict (hI.parabolicTimes_subset c hc1)).Slice t' :=
  IsometryEquiv.mk'
    (fun z => S.transfer (parabolicPreTime t') ⟨t', hI.parabolicTimes_subset c hc1 t'.2⟩
      (ScaledMetric.val z))
    (fun w => ScaledMetric.mk
      (S.transfer ⟨t', hI.parabolicTimes_subset c hc1 t'.2⟩ (parabolicPreTime t') w))
    (fun w => (S.transfer_trans _ _ _ w).trans (S.transfer_self _ w))
    (by
      refine Isometry.of_dist_eq fun z w => ?_
      have hc : ((c : ℝ) ^ 2 * (parabolicPreTime t' : ℝ)) = t' := by
        rw [coe_parabolicPreTime, sub_zero,
          mul_div_cancel₀ _ (pow_ne_zero 2 (NNReal.coe_ne_zero.mpr (NeZero.ne c)))]
      change dist (S.transfer _ _ (ScaledMetric.val z)) (S.transfer _ _ (ScaledMetric.val w)) =
        (c : ℝ) * dist (ScaledMetric.val z) (ScaledMetric.val w)
      rw [S.dist_eq, S.dist_eq (parabolicPreTime t'), phi_transfer, phi_transfer]
      change ((solitonScale (t' : ℝ) : ℝ≥0) : ℝ) * _ = _
      rw [← hc, solitonScale_sq_mul, NNReal.coe_mul, mul_assoc])

/-- Proposition 3.43(a): `ψ_λ` is a flow isometry between the parabolic rescaling of `𝒳` by `λ`
and `𝒳_{λ² I}`. Its kernel compatibility uses invariance of `log(s/t)` under the `λ²` scaling. -/
def psiFlowIsometry (c : ℝ≥0) [NeZero c] (hc1 : c ≤ 1) :
    FlowIsometry (F.parabolicRescale c 0) (F.restrict (hI.parabolicTimes_subset c hc1)) where
  slice := S.psiSlice c hc1
  map_kernel s' t' h x := by
    have hcne : (c : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (NNReal.coe_ne_zero.mpr (NeZero.ne c))
    obtain ⟨x₀, rfl⟩ := (F.parabolicRescaleEquiv c 0 t').surjective x
    rw [parabolicRescale_kernel_apply]
    apply S.map_phi_injective
    erw [Measure.map_map (S.measurable_phi _) (S.psiSlice c hc1 s').continuous.measurable,
      Measure.map_map ((S.measurable_phi _).comp (S.psiSlice c hc1 s').continuous.measurable)
        (MeasurableEquiv.measurable _)]
    have hfun : (S.phi ⟨s', hI.parabolicTimes_subset c hc1 s'.2⟩ ∘ (S.psiSlice c hc1 s')) ∘
        (F.parabolicRescaleEquiv c 0 s') = S.phi (parabolicPreTime s') := by
      funext y
      exact S.phi_transfer _ _ y
    rw [hfun]
    change (F.kernel _ _ _ x₀).map (S.phi _) =
      ((F.kernel ⟨s', _⟩ ⟨t', _⟩ h (S.transfer (parabolicPreTime t') ⟨t', _⟩ x₀))).map (S.phi _)
    rw [S.map_phi_kernel, S.map_phi_kernel, phi_transfer]
    congr 2
    have hs : (s' : ℝ) = (c : ℝ) ^ 2 * parabolicPreTime s' := by
      rw [coe_parabolicPreTime, sub_zero, mul_div_cancel₀ _ hcne]
    have ht : (t' : ℝ) = (c : ℝ) ^ 2 * parabolicPreTime t' := by
      rw [coe_parabolicPreTime, sub_zero, mul_div_cancel₀ _ hcne]
    change log ((parabolicPreTime s' : ℝ) / parabolicPreTime t') = log ((s' : ℝ) / t')
    rw [hs, ht, mul_div_mul_left _ _ hcne]

@[simp] theorem psiFlowIsometry_slice (c : ℝ≥0) [NeZero c] (hc1 : c ≤ 1)
    (t' : parabolicTimes I c 0) : (S.psiFlowIsometry c hc1).slice t' = S.psiSlice c hc1 t' := rfl

end Bamler.MetricFlow.SolitonModel
