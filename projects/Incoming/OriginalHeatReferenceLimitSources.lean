/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatReferenceLimit
import OriginalHeatUniformCauchySources

/-! # Reference path and smooth interior approximants -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- The actual paths stay caloric on each compactly contained open.
The reference class v belongs to the physical L² space of the clock c. -/
def nativeHeatReferenceLimitContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (α s c T B : ℝ) (f : M → ℝ), α < s → s < c → c < T →
    nativeVarianceGeometry S α T → Continuous f → 0 ≤ B → (∀ x, |f x| ≤ B) →
    let μ := riemannianVolumeMeasure II M (S.family.metric c)
    ∃ (v : ℝ → Lp ℝ 2 μ) (U : ℕ → ℝ → M → ℝ),
      ContinuousOn v (Icc s c) ∧ (v s : M → ℝ) =ᵐ[μ] f ∧
      (∀ t ∈ Icc s c, ∀ᵐ x ∂μ, |v t x| ≤ B) ∧
      (∀ n, ∀ t ∈ Icc s c, Measurable (U n t) ∧ ∀ x, |U n t x| ≤ B) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc s c,
        (∫ x, (U n t x - v t x) ^ 2 ∂μ) < ε) ∧
      ∀ V : TopologicalSpace.Opens M, IsCompact (closure (V : Set M)) →
        let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
          (Geometry.isSigmaCompact_of_isOpen II V.isOpen)
        ∀ᶠ n in atTop, (∀ x : V, U n s x = f x) ∧
          nativeContinuousHeat (solutionOnRestrictOpen S V) s c (fun r y => U n r y)

open private regular_volume_bound from RicciFlow.Geometry.Flow.RicciFlow.NativeCommonNets

private lemma reference_pair {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsFiniteMeasure ν] {A B : ℝ} (ha : 0 < A) (h : μ ≤ ENNReal.ofReal A • ν)
    (f g : X → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hb : ∀ x, |f x| ≤ B) (hc : ∀ x, |g x| ≤ B) :
    (∫ x, (f x - g x) ^ 2 ∂μ) ≤ A * ∫ x, (f x - g x) ^ 2 ∂ν := by
  have hi : Integrable (fun x => (f x - g x) ^ 2) ν := by
    refine (integrable_const ((B + B) ^ 2)).mono' ((hf.sub hg).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr (((abs_sub _ _).trans (add_le_add (hb x) (hc x))).trans (le_abs_self _))
  have he := integral_mono_measure h (ae_of_all _ fun x => sq_nonneg _)
    (hi.smul_measure ENNReal.ofReal_ne_top)
  rw [integral_smul_measure, ENNReal.toReal_ofReal ha.le, smul_eq_mul] at he
  exact he

omit [T2Space M] [SigmaCompactSpace M] in
private lemma shorten_heat {D : RealTimeInterval} (S : SolutionOn (I := II) (M := M) D)
    {s c b : ℝ} (h : c < b) {w : ℝ → M → ℝ} (hw : nativeContinuousHeat S s b w) :
    nativeContinuousHeat S s c w := by
  obtain ⟨h₁, ⟨u, ⟨hu, hd⟩, he⟩, hb⟩ := hw
  have hsub : Ioo s c ⊆ Ioo s b := Ioo_subset_Ioo le_rfl h.le
  refine ⟨h₁.mono (prod_mono (Ico_subset_Ico le_rfl h.le) (Subset.refl _)),
    ⟨u, ⟨hu.mono (prod_mono hsub (Subset.refl _)), fun t ht => hd t (hsub ht)⟩,
      fun t ht => he t (hsub ht)⟩, fun t ht => hb t (hsub ht)⟩

/-- Use a strictly longer proper interval to control the closed reference slab. -/
theorem native_heat_reference_limit {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeHeatReferenceLimitContract S := by
  intro hS α s c T B f hα h hc hg hf hB hb μ
  obtain ⟨b, hcb, hbt⟩ := exists_between hc
  have hsb := h.trans hcb
  obtain ⟨hlog, _, _, K, hk, hK⟩ := hg.2 s b hα hsb hbt
  obtain ⟨_, _, _, _, _, _, hV, _⟩ := hlog.2.2
  let ν := fun t => riemannianVolumeMeasure II M (S.family.metric t)
  have hi : Icc s c ⊆ Ico s b := fun _ ht => ⟨ht.1, ht.2.trans_lt hcb⟩
  have hμ : IsFiniteMeasure μ := (hV c ⟨h.le, hcb.le⟩).1
  let A := Real.exp (K * (b - s))
  have ha : 0 < A := Real.exp_pos _
  have hd (t : ℝ) (ht : t ∈ Icc s c) : μ ≤ ENNReal.ofReal A • ν t := by
    rcases ht.2.eq_or_lt with e | e
    · subst t
      intro X
      rw [Measure.smul_apply, smul_eq_mul]
      apply le_mul_of_one_le_left zero_le
      exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal
        (Real.one_le_exp (mul_nonneg hk (sub_nonneg.mpr hsb.le)))
    have hr : Ico t b ⊆ D.regular :=
      fun _ hr => hg.1 ⟨(hα.trans_le ht.1).trans_le hr.1, hr.2.trans hbt⟩
    have he := regular_volume_bound S hS hk hr
      (fun r hr => hK r ⟨ht.1.trans_lt hr.1, hr.2⟩) (show c ∈ Ioo t b from ⟨e, hcb⟩)
    refine he.trans ?_
    intro X
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl ht.1) hk))) zero_le
  obtain ⟨W, U, _, _, hcof, hU, hp⟩ := native_heat_uniform_cauchy S hS α s b T B f
    hα hsb hbt hg hf hB hb
  have hm (n : ℕ) (r : ℝ) (hr : r ∈ Icc s c) := (hU n).2.2.1 r (hi hr)
  have hcont (n : ℕ) (x : M) : ContinuousOn (fun r => U n r x) (Icc s c) := by
    by_cases hx : x ∈ (W n : Set M)
    · let : SigmaCompactSpace (W n) := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen II (W n).isOpen)
      have hh := (hU n).2.2.2 (W n) le_rfl
      exact hh.1.comp (f := fun r => (r, (⟨x, hx⟩ : W n)))
        (continuous_id.prodMk continuous_const).continuousOn (fun _ hr => ⟨hi hr, mem_univ _⟩)
    exact continuousOn_const.congr (fun r _ => (hU n).2.1 x hx r)
  have h0 (x : M) : ∀ᶠ n in atTop, U n s x = f x := by
    filter_upwards [hcof {x} isCompact_singleton] with n hn
    exact (hU n).1 x (hn (mem_singleton _))
  have hpair : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ Icc s c,
      (∫ x, (U n t x - U m t x) ^ 2 ∂μ) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hp (ε / A) (div_pos hε ha)
    refine ⟨N, fun n hn m hm' t ht => ?_⟩
    have : IsFiniteMeasure (ν t) := (hV t (Ico_subset_Icc_self (hi ht))).1
    exact lt_of_le_of_lt (reference_pair ha (hd t ht) _ _ (hm n t ht).1 (hm m t ht).1
      (hm n t ht).2 (hm m t ht).2) ((lt_div_iff₀' ha).mp (hN n hn m hm' t (hi ht)))
  obtain ⟨v, hv, he, hvB, hl⟩ := native_bounded_path_limit μ hμ s c B f U h.le hB hm hcont h0 hpair
  refine ⟨v, U, hv, he, hvB, hm, hl, ?_⟩
  intro V hVc _σ
  filter_upwards [hcof _ hVc] with n hn
  have he : V ≤ W n := subset_closure.trans hn
  exact ⟨fun x => (hU n).1 x (he x.property),
    shorten_heat (solutionOnRestrictOpen S V) hcb ((hU n).2.2.2 V he)⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_heat_reference_limit))

end DifferentialGeometry.PDE.RicciFlow
end
