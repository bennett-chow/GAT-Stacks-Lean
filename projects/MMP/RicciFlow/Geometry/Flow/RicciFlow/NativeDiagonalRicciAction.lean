/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeExponentialCutoff

/-! # Physical action by simultaneous truncation and exhaustion -/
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

/-- The curvature cap grows as j+1. Pairing it with the j-th cutoff
keeps the total error bounded and requires only a slice bound for the mass. -/
def nativeDiagonalActionContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (s b A C Z : ℝ) (J : Set ℝ) (W : ℝ → C^∞⟮I, M; ℝ⟯)
    (P : ℕ → ℝ → M → ℝ) (F : ℝ → M → ℝ),
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure I M (g t)
    let smooth := fun U : ℝ → C^∞⟮I, M; ℝ⟯ =>
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => U p.1 p.2) (J ×ˢ (univ : Set M))
    s < b → 1 ≤ A → 0 ≤ C → IsOpen J → Icc s b ⊆ J → J ⊆ D.regular →
    slabLogLaplacian S s (b - s) → smooth W →
    (∀ t ∈ Icc s b, ∀ x, W t x ∈ Icc 1 A ∧
      ∀ χ : C^∞⟮I, M; ℝ⟯, χ x ∈ Icc 0 1 →
        -(2 * A * (normGradSqFun (g t) χ x + |ΔG (g t) χ x|)) ≤
          χ x ^ 2 * (deriv (fun r => W r x) t + (C - S.scalar t x) * W t x) +
            ΔG (g t) ((χ * χ) * W t) x) →
    (∀ j : ℕ, ∃ U : ℝ → C^∞⟮I, M; ℝ⟯, smooth U ∧ ∀ t ∈ Icc s b,
      Continuous (P j t) ∧ Integrable (U t) (μ t) ∧ (∫ x, U t x ∂μ t) ≤ Z ∧
      ∀ x, U t x ∈ Icc 0 (j + 1 : ℝ) ∧
        P j t x ∈ Icc 0 (deriv (fun r => U r x) t - ΔG (g t) (U t) x)) →
    (∀ t ∈ Icc s b, ∀ x, Tendsto (fun j => P j t x) atTop (𝓝 (F t x))) →
    ∃ L : ℝ, nativeActionBound (timeMeasure (b - s)) (fun r => μ (s + r))
      (fun r => F (s + r)) L

open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.ConvexLogCutoff
open DifferentialGeometry.Integral.DivergenceTheorem
open private cutRate heat_slice_dt from RicciFlow.Geometry.Flow.RicciFlow.NativeSlabComparison
open private energy_ftc from RicciFlow.Geometry.Flow.RicciFlow.NativeScalarAction
open private lap_cost gradient_cost from RicciFlow.Geometry.Flow.RicciFlow.NativePairConservation
open private logCut logCut_support from RicciFlow.Geometry.Flow.RicciFlow.NativeExceptionalCutoff
open private compact_scalar_green from RicciFlow.Geometry.Flow.RicciFlow.NativeForwardGradientPair
open private slice_cont from RicciFlow.Geometry.Flow.RicciFlow.NativeHessianAction

local notation "Sc" => C^∞⟮I, M; ℝ⟯
variable {D : RealTimeInterval}

private lemma compact_exchange (g : SmoothRiemannianMetric I M) (u η : Sc)
    (hs : HasCompactSupport η) :
    let μ := riemannianVolumeMeasure I M g
    Integrable (fun x => u x * ΔG g η x) μ ∧ Integrable (fun x => η x * ΔG g u x) μ ∧
    (∫ x, u x * ΔG g η x ∂μ) = ∫ x, η x * ΔG g u x ∂μ := by
  intro μ
  have hg := hasCompactSupport_grad_g g η hs
  have h := compact_scalar_green g (gradG g u) η hs
  refine ⟨Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    (u.contMDiff.continuous.mul (Δ_g_contMDiff g η).continuous)
    (hasCompactSupport_divergence_g g hg).mul_left, h.2.1, ?_⟩
  have k := integral_tangentSectionAction_eq_neg_integral_smul_divergence g u.contMDiff
    (gradG g η) hg
  apply neg_injective
  refine k.symm.trans (Eq.trans ?_ h.2.2)
  exact integral_congr_ae (Eventually.of_forall fun x => (inner_gradFun g u x (gradFun g η x)).symm)

private lemma action_ineq {p R q w A C j u u' w' l m e : ℝ}
    (hq : q ∈ Icc 0 1) (hw : w ∈ Icc 1 A) (hc : 0 ≤ C) (hu : u ∈ Icc 0 j)
    (hp : p ∈ Icc 0 (u' - l)) (he : 0 ≤ e)
    (hl : -(2 * A * e) ≤ q ^ 2 * (w' + (C - R) * w) + m) :
    q ^ 2 * p ≤ q * q * (w' * u + w * u' - (0 + R) * (w * u)) +
      (u * m - (q * q * w) * l) + C * A * u + 2 * A * j * e := by
  have hn := zero_le_one.trans hw.1
  have hA := hn.trans hw.2
  have hcut : q ^ 2 * w ≤ A :=
    (mul_le_of_le_one_left hn (pow_le_one₀ hq.1 hq.2)).trans hw.2
  have h1 := mul_le_mul_of_nonneg_left hp.2 (mul_nonneg (sq_nonneg q) hn)
  have h2 := mul_le_mul_of_nonneg_left hw.1 (mul_nonneg (sq_nonneg q) hp.1)
  have h3 := mul_le_mul_of_nonneg_left hl hu.1
  have h4 := mul_le_mul_of_nonneg_left hcut (mul_nonneg hc hu.1)
  have h5 := mul_le_mul_of_nonneg_left hu.2 (mul_nonneg (mul_nonneg zero_le_two hA) he)
  linear_combination h1 + h2 + h3 + h4 + h5

private lemma rate_finite (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {J : Set ℝ} (ho : IsOpen J) (hj : J ⊆ D.regular)
    (V : ℝ → Sc) (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => V p.1 p.2) (J ×ˢ (univ : Set M)))
    (χ : Sc) (hs : HasCompactSupport χ) {t : ℝ} (ht : t ∈ J) :
    Integrable (cutRate (S.family.metric t) V χ 0 t)
      (riemannianVolumeMeasure I M (S.family.metric t)) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  have hθ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => deriv (fun s => V s p.2) p.1) (J ×ˢ (univ : Set M)) := by
    intro p h
    exact (timeDeriv_smoothAt ((hu p h).contMDiffAt
      ((ho.prod isOpen_univ).mem_nhds h)) (by simp)).contMDiffWithinAt
  have hsc := slice_cont hS.smoothMetric.metricScalar_continuousOn (hj ht)
  exact Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure (S.family.metric t)
    (χ.contMDiff.continuous.mul ((slice_cont hθ.continuousOn ht).sub
      ((continuous_const.add hsc).mul (V t).contMDiff.continuous))) hs.mul_right

private lemma diagonal_slice (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {J : Set ℝ} (ho : IsOpen J) (hj : J ⊆ D.regular)
    (W U : ℝ → Sc) (P : M → ℝ) (L : Sc) (j : ℕ) {t A C Z K : ℝ}
    (ht : t ∈ J) (ha : 1 ≤ A) (hc : 0 ≤ C)
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => W p.1 p.2) (J ×ˢ (univ : Set M)))
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => U p.1 p.2) (J ×ˢ (univ : Set M))) :
    let χ := logCut L j
    let g := S.family.metric t
    let μ := riemannianVolumeMeasure I M g
    HasCompactSupport χ → (∀ x, χ x ∈ Icc 0 1) →
    (∃ f : M → ℝ, Integrable f μ ∧ (∫ x, f x ∂μ) ≤ K ∧
      ∀ x, 0 ≤ f x ∧ -f x ≤ ΔG g (-L) x) →
    (∀ x, W t x ∈ Icc 1 A ∧ -(2 * A * (normGradSqFun g χ x + |ΔG g χ x|)) ≤
      χ x ^ 2 * (deriv (fun r => W r x) t + (C - S.scalar t x) * W t x) +
        ΔG g ((χ * χ) * W t) x) →
    Continuous P → Integrable (U t) μ → (∫ x, U t x ∂μ) ≤ Z →
    (∀ x, U t x ∈ Icc 0 (j + 1 : ℝ) ∧ P x ∈ Icc 0
      (deriv (fun r => U r x) t - ΔG g (U t) x)) →
    Integrable (fun x => χ x ^ 2 * P x) μ ∧
      (∫ x, χ x ^ 2 * P x ∂μ) ≤
        (∫ x, cutRate g (fun r => W r * U r) (χ * χ) 0 t x ∂μ) + (C * A * Z + 8 * A * K) := by
  intro χ g μ hs hχ hL hW hp hi hz hU
  let η : Sc := χ * χ
  let ξ : Sc := η * W t
  have hη : HasCompactSupport η := hs.mul_right
  have hξ : HasCompactSupport ξ := hη.mul_right
  have hP : Integrable (fun x => χ x ^ 2 * P x) μ := by
    simp only [sq]
    exact Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      (η.contMDiff.continuous.mul hp) hη.mul_right
  have hR := rate_finite S hS ho hj (fun r => W r * U r) (hw.mul hu) η hη ht
  obtain ⟨h₁, h₂, he⟩ := compact_exchange g (U t) ξ hξ
  obtain ⟨hl, hl'⟩ := lap_cost g L j hs K hL
  obtain ⟨hd, hd'⟩ := gradient_cost g χ hs hχ hl
  let N := (j : ℝ) + 1
  have hn : 0 < N := by unfold N; positivity
  have hA := zero_le_one.trans ha
  refine ⟨hP, ?_⟩
  have hbound := integral_mono hP (((hR.add (h₁.sub h₂)).add (hi.const_mul (C * A))).add
    ((hd.add hl).const_mul (2 * A * N))) (fun x => by
      have htime := ((heat_slice_dt ho hw ht x).mul (heat_slice_dt ho hu ht x)).deriv
      have hpx := action_ineq (hχ x) (hW x).1 hc (hU x).1 (hU x).2
        (add_nonneg (normGradSqFun_nonneg g χ x) (abs_nonneg _)) (hW x).2
      rw [← htime] at hpx
      exact hpx)
  rw [integral_add' ((hR.add (h₁.sub h₂)).add (hi.const_mul _)) ((hd.add hl).const_mul _),
    integral_add' (hR.add (h₁.sub h₂)) (hi.const_mul _), integral_add' hR (h₁.sub h₂),
    integral_sub' h₁ h₂, he, sub_self, add_zero, integral_const_mul, integral_const_mul,
    integral_add' hd hl] at hbound
  have herr := mul_le_mul_of_nonneg_left (add_le_add (hd'.trans hl') hl')
    (by positivity : 0 ≤ 2 * A * N)
  have heq : 2 * A * N * (2 * K / N + 2 * K / N) = 8 * A * K := by
    field_simp
    ring
  rw [heq] at herr
  exact hbound.trans (by
    rw [add_assoc]
    exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left hz (mul_nonneg hc hA)) herr))

/-- Keep the rate itself as the time majorant after adding a constant.
The diagonal bound needs no measurability assertion for the limiting mass. -/
theorem native_diagonal_action (S : SolutionOn (I := I) (M := M) D) :
    nativeDiagonalActionContract S := by
  intro hS s b A C Z J W P F g μ smooth hb ha hc ho hJ hj hlog hw hW hu hlim
  obtain ⟨L, K, hL, hk, hf⟩ := hlog
  let χ := logCut L
  have hs := logCut_support L hk
  have hχ (j : ℕ) (x : M) : χ j x ∈ Icc 0 1 :=
    (cutoff_spec j).2.2.1 _ (neg_nonpos.mpr (zero_le_one.trans (hL x)))
  have ht (x : M) : Tendsto (fun j => χ j x) atTop (𝓝 1) := tendsto_cutoff (-L x)
  let T := b - s
  have hT : 0 < T := sub_pos.mpr hb
  have htime (r) (hr : r ∈ Icc 0 T) : s + r ∈ Icc s b :=
    ⟨le_add_of_nonneg_right hr.1, by unfold T at hr; linarith [hr.2]⟩
  let Q := fun j r x => χ j x ^ 2 * P j (s + r) x
  let H := C * A * Z + 8 * A * K
  refine ⟨A * Z + T * H, native_action_limit _ _ Q _ _ ?_ ?_⟩
  · intro j
    obtain ⟨U, hU, hval⟩ := hu j
    let V := fun t => W t * U t
    let η : Sc := χ j * χ j
    have hη : HasCompactSupport η := (hs j).mul_right
    let m := fun r => ∫ x, η x * V (s + r) x ∂μ (s + r)
    let R := fun r => ∫ x, cutRate (g (s + r)) V η 0 (s + r) x ∂μ (s + r)
    have hftc := energy_ftc S hS ho hj V (hw.mul hU) 0 hT
      (fun r hr => hJ (htime r hr)) η hη
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at hftc
    obtain ⟨hr, he⟩ : Integrable R (timeMeasure T) ∧
        (∫ r, R r ∂timeMeasure T) = m T - m 0 := hftc
    have hm (r) (h : r ∈ Icc 0 T) (x) : η x * V (s + r) x ∈ Icc 0 (A * U (s + r) x) := by
      have hi := htime r h
      have hn := ((hval _ hi).2.2.2 x).1.1
      have hv := (hW _ hi x).1
      have hpos := mul_nonneg (zero_le_one.trans hv.1) hn
      exact ⟨mul_nonneg (mul_self_nonneg _) hpos,
        (mul_le_of_le_one_left hpos (by
          change χ j x * χ j x ≤ 1
          rw [← sq]
          exact pow_le_one₀ (hχ j x).1 (hχ j x).2)).trans
          (mul_le_mul_of_nonneg_right hv.2 hn)⟩
    have h₀ : 0 ≤ m 0 := integral_nonneg (fun x => (hm 0 ⟨le_rfl, hT.le⟩ x).1)
    have he' : m T ≤ A * Z := by
      have hm' := hm T ⟨hT.le, le_rfl⟩
      have ht' := (hval _ (htime T ⟨hT.le, le_rfl⟩)).2
      have h := integral_mono_of_nonneg (ae_of_all _ fun x => (hm' x).1)
        (ht'.1.const_mul A) (ae_of_all _ fun x => (hm' x).2)
      rw [integral_const_mul] at h
      exact h.trans (mul_le_mul_of_nonneg_left ht'.2.1 (zero_le_one.trans ha))
    refine ⟨fun r => R r + H, hr.add (integrable_const H), ?_, ?_⟩
    · rw [integral_add hr (integrable_const H), integral_const, smul_eq_mul,
        timeMeasure_real_univ hT.le, he]
      exact add_le_add ((sub_le_self _ h₀).trans he') le_rfl
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := T))]
      with r hrt
    have hi := htime r hrt
    obtain ⟨hp, hfi, hz, heq⟩ := hval (s + r) hi
    obtain ⟨h₁, h₂⟩ := diagonal_slice S hS ho hj W U (P j (s + r)) L j
      (hJ hi) ha hc hw hU (hs j) (hχ j) (hf r hrt)
      (fun x => ⟨(hW _ hi x).1, (hW _ hi x).2 _ (hχ j x)⟩) hp hfi hz heq
    exact ⟨h₁, ae_of_all _ (fun x => mul_nonneg (sq_nonneg _) (heq x).2.1), h₂⟩
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := T))]
    with r hr
  filter_upwards [] with x
  simpa only [one_pow, one_mul] using ((ht x).pow 2).mul (hlim _ (htime r hr) x)

end DifferentialGeometry.PDE.RicciFlow
end
