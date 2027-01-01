/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCoreExhaustion
import RicciFlow.Geometry.Flow.RicciFlow.NativeRowHeatHessian

/-! # Hessian action up to a prescribed source -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.DivergenceTheorem

/-- Physical energies with the full signed endpoint difference. -/
def nativeSourceHessianBound {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (ν : ℝ → Measure M)
    (u : ℝ → C^∞⟮I, M; ℝ⟯) (r b : ℝ) : Prop :=
  let g := S.family.metric
  let Q := fun t => normGradSqFun (g t) (u t)
  let H := fun t => frobeniusSqGradVector (g t) (fun y => gradFun (g t) (u t) y)
  let E := fun t => ∫ x, Q t x ∂ν t
  let A := fun t => ∫ x, H t x ∂ν t
  (∀ t ∈ Icc r b, Integrable (Q t) (ν t) ∧ E t ∈ Icc 0 (E r)) ∧
    (∀ᵐ t ∂volume.restrict (Ioc r b), Integrable (H t) (ν t)) ∧ IntegrableOn A (Ioc r b) ∧
    0 ≤ (∫ t in Ioc r b, A t) ∧ 2 * (∫ t in Ioc r b, A t) ≤ E r - E b

/-- Only the scalar heat domination of the initial gradient square
is needed at the source. The cost can be unbounded there. -/
def nativeSourceHessianActionContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S →
    ∀ (a T r b : ℝ) (ν : ℝ → Measure M) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ),
    nativeFixedPoleHeat a T ν P → a ≤ r → r < b → b < T →
    nativeForcingSlab S r b T → nativeForcingHeat S r b T P →
    ∀ u, nativeInteriorHeat S r T u →
      ∀ w : M →ᵇ ℝ, (∀ x, w x = normGradSqFun (S.family.metric r) (u r) x) →
        (∀ t ∈ Ioc r b, ∀ x, normGradSqFun (S.family.metric t) (u t) x ≤ P r t w x) →
        nativeSourceHessianBound S ν u r b

private lemma action_cover {r b B : ℝ} (hr : r < b)
    (A : ℝ → ℝ) (p : ℝ → Prop) (hn : ∀ t, 0 ≤ A t)
    (hi : ∀ s ∈ Ioo r b, (∀ᵐ t ∂volume.restrict (Ioc s b), p t) ∧
      IntegrableOn A (Ioc s b) ∧ 2 * (∫ t in Ioc s b, A t) ≤ B) :
    (∀ᵐ t ∂volume.restrict (Ioc r b), p t) ∧ IntegrableOn A (Ioc r b) ∧
    0 ≤ (∫ t in Ioc r b, A t) ∧ 2 * (∫ t in Ioc r b, A t) ≤ B := by
  obtain ⟨s, _, hs, hl⟩ := exists_seq_strictAnti_tendsto' hr
  let μ := volume.restrict (Ioc r b)
  have hc : AECover μ atTop (fun j => Ioc (s j) b) :=
    aecover_Ioc_of_Ioc hl tendsto_const_nhds
  have hh (j) : (∀ᵐ t ∂μ, t ∈ Ioc (s j) b → p t) ∧
      IntegrableOn A (Ioc (s j) b) μ ∧ (∫ t in Ioc (s j) b, A t ∂μ) ≤ B / 2 := by
    have hsub : Ioc (s j) b ⊆ Ioc r b := Ioc_subset_Ioc_left (hs j).1.le
    unfold IntegrableOn μ
    rw [← ae_restrict_iff' measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr hsub]
    obtain ⟨hp, h, hle⟩ := hi _ (hs j)
    exact ⟨hp, h, by linarith only [hle]⟩
  have hb := Eventually.of_forall (f := atTop) (fun j => (hh j).2.2)
  have hx := hc.integrable_of_integral_bounded_of_nonneg_ae (B / 2) (fun j => (hh j).2.1)
    (ae_of_all _ hn) hb
  have he := le_of_tendsto (hc.integral_tendsto_of_countably_generated hx) hb
  refine ⟨?_, hx, integral_nonneg hn, ?_⟩
  · change ∀ᵐ t ∂μ, p t
    filter_upwards [hc.ae_eventually_mem, ae_all_iff.mpr (fun j => (hh j).1)] with t ht hp
    obtain ⟨j, hj⟩ := ht.exists
    exact hp j hj
  change 2 * (∫ t, A t ∂μ) ≤ B
  linarith only [he]

open DifferentialGeometry.Analysis
open private laplace_scale from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatBarrier
open private interior_hessian from RicciFlow.Geometry.Flow.RicciFlow.NativeRowHeatHessian

local notation "Sc" => C^∞⟮I, M; ℝ⟯
variable {D : RealTimeInterval}

private lemma interior_cost (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a T r s b C : ℝ} {ν : ℝ → Measure M} {P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ}
    (hν : nativeFixedPoleHeat a T ν P) (ha : a ≤ r) (hs : r < s) (hsb : s < b) (hb : b < T)
    (hg : nativeForcingSlab S r b T) (hp : nativeForcingHeat S r b T P)
    (u : ℝ → Sc) (hu : nativeInteriorHeat S r T u)
    (h1 : ∀ t ∈ Ioc r b, ∀ x, normGradSqFun (S.family.metric t) (u t) x ≤ C) :
  let g := S.family.metric
  let Q := fun t => normGradSqFun (g t) (u t)
  let H := fun t => frobeniusSqGradVector (g t) (fun y => gradFun (g t) (u t) y)
  let E := fun t => ∫ x, Q t x ∂ν t
  let A := fun t => ∫ x, H t x ∂ν t
  (∀ᵐ t ∂volume.restrict (Ioc s b), Integrable (H t) (ν t)) ∧ IntegrableOn A (Ioc s b) ∧
    2 * (∫ t in Ioc s b, A t) ≤ E s - E b := by
  have hr : Ioo r T ⊆ D.regular := Ioo_subset_Ico_self.trans hg.1
  have hg' : nativeForcingSlab S s b T :=
    ⟨(Ico_subset_Ico_left hs.le).trans hg.1, fun v hv => hg.2 v ⟨hs.le.trans hv.1, hv.2⟩⟩
  have hp' : nativeForcingHeat S s b T P := fun v hv => hp v ⟨hs.le.trans hv.1, hv.2⟩
  intro g Q H E₀ A
  let V : ℝ → Sc := fun t => ⟨_, normGradSqFun_contMDiff (g t) (u t).contMDiff⟩
  let Y := fun t => (-1 : ℝ) • V t
  let W := fun t x => 2 * H t x
  have hj : Icc s b ⊆ Ioo r T := fun _ h => ⟨hs.trans_le h.1, h.2.trans_lt hb⟩
  have hn (t x) : 0 ≤ Q t x := normGradSqFun_nonneg _ _ _
  have hz (t x) : 0 ≤ H t x :=
    Finset.sum_nonneg fun _ _ => metric_inner_self_nonneg (g t) x _
  obtain ⟨hq, hw, hd⟩ := interior_hessian S hS hr u hu
  have hy : nativeBoundedTrial s b T Y := by
    have h := (contMDiffOn_const (c := (-1 : ℝ))).mul hq
    refine ⟨h.continuousOn.mono (prod_mono_left hj),
      h.mono (prod_mono_left (Ioo_subset_Ioo hs.le le_rfl)), C, ?_⟩
    intro t h x
    change |-1 * Q t x| ≤ C
    rw [neg_one_mul, abs_neg, abs_of_nonneg (hn t x)]
    exact h1 t ⟨hs.trans_le h.1, h.2⟩ x
  have hcost (t) (ht : t ∈ Ioc s b) (x) :
      W t x ≤ deriv (fun v => Y v x) t - ΔG (g t) (Y t) x := by
    change 2 * H t x ≤ deriv (fun v => -1 * V v x) t - ΔG (g t) ((-1 : ℝ) • V t) x
    have h : HasDerivAt (fun v => V v x) (ΔG (g t) (V t) x - 2 * H t x) t :=
      hd t (hj (Ioc_subset_Icc_self ht)) x
    rw [(h.const_mul (-1)).deriv, laplace_scale]
    linarith
  have he (t) : (∫ x, Y t x ∂ν t) = -1 * E₀ t := integral_const_mul _ _
  have he' : (∫ x, Y b x ∂ν b) - (∫ x, Y s x ∂ν s) = E₀ s - E₀ b := by
    rw [he, he]
    ring
  obtain ⟨hx, ht, hle⟩ := native_continuous_forcing S hS a T s b ν P hν (ha.trans hs.le)
    hsb hb hg' hp' (fun _ => Y) (fun _ => W) W (E₀ s - E₀ b) (fun _ => hy)
    (fun _ => continuousOn_const.mul (hw.mono (prod_mono_left hj)))
    (fun _ t _ x => ⟨mul_nonneg (by norm_num) (hz t x), le_rfl⟩)
    (fun _ => hcost) (fun _ _ _ => tendsto_const_nhds) (he' ▸ tendsto_const_nhds)
  have hA : (fun t => ∫ x, W t x ∂ν t) = fun t => 2 * A t :=
    funext fun _ => integral_const_mul _ _
  rw [hA] at ht hle
  rw [integral_const_mul] at hle
  refine ⟨?_, ?_, hle⟩
  · filter_upwards [hx] with t h
    simpa only [W, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using h.div_const 2
  · unfold IntegrableOn
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using ht.div_const 2

/-- Coherence bounds the energy at every intermediate clock.
Exhaust from the left and retain the actual final energy. -/
theorem native_source_hessian_action (S : SolutionOn (I := I) (M := M) D) :
    nativeSourceHessianActionContract S := by
  intro hS a T r b ν P hν ha hr hb hg hp u hu w hw hd
  unfold nativeSourceHessianBound
  intro g Q H E₀ A
  have ht := hr.trans hb
  let v : Sc := ⟨_, normGradSqFun_contMDiff (g r) (u r).contMDiff⟩
  obtain ⟨_, _, _, _, he, C, hc⟩ := hp r ⟨le_rfl, hr⟩ w v hw
  have hn (t x) : 0 ≤ Q t x := normGradSqFun_nonneg _ _ _
  have h1 (t) (h : t ∈ Ioc r b) (x) : Q t x ≤ C :=
    (hd t h x).trans ((he t h x) ▸ (le_abs_self _).trans (hc t h x))
  have ih (t : ℝ) (h : t ∈ Icc r b) : IsProbabilityMeasure (ν t) :=
    hν.1 t ⟨ha.trans h.1, h.2.trans_lt hb⟩
  have ib (t : ℝ) (h : t ∈ Icc r b) (f : M →ᵇ ℝ) : Integrable f (ν t) := by
    let : IsProbabilityMeasure (ν t) := ih t h
    exact (integrable_const ‖f‖).mono' f.continuous.aestronglyMeasurable
      (ae_of_all _ f.norm_coe_le_norm)
  have hw' : ⇑w = Q r := funext hw
  have hE (t) (h : t ∈ Icc r b) : Integrable (Q t) (ν t) ∧ E₀ t ∈ Icc 0 (E₀ r) := by
    rcases h.1.eq_or_lt with heq | hlt
    · subst t
      exact ⟨hw' ▸ ib r h w, integral_nonneg (hn r), le_rfl⟩
    have hi := ib t h (P r t w)
    have hq : Integrable (Q t) (ν t) := by
      refine hi.mono' (normGradSqFun_contMDiff (g t)
        (u t).contMDiff).continuous.aestronglyMeasurable ?_
      filter_upwards [] with x
      rw [Real.norm_eq_abs, abs_of_nonneg (hn t x)]
      exact hd t ⟨hlt, h.2⟩ x
    refine ⟨hq, integral_nonneg (hn t), (integral_mono hq hi (hd t ⟨hlt, h.2⟩)).trans_eq ?_⟩
    rw [hν.2 r ⟨ha, ht⟩ t ⟨hlt, h.2.trans_lt hb⟩ w, hw']
  have hz (t x) : 0 ≤ H t x :=
    Finset.sum_nonneg fun _ _ => metric_inner_self_nonneg (g t) x _
  refine ⟨hE, action_cover hr A (fun t => Integrable (H t) (ν t))
    (fun t => integral_nonneg (hz t)) ?_⟩
  intro s hs
  obtain ⟨hx, hi, hl⟩ := interior_cost S hS hν ha hs.1 hs.2 hb hg hp u hu h1
  exact ⟨hx, hi, hl.trans (sub_le_sub (hE s (Ioo_subset_Icc_self hs)).2.2 le_rfl)⟩

end DifferentialGeometry.PDE.RicciFlow
end
