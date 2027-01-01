/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeBoundedComparison
import OriginalDensityControlSources

/-! # The initial rate for compact scalar heat -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Geometry.Connection

/-- A single uniform Laplacian bound controls the entire change from the initial value. -/
def nativeInitialRateContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ (s b K B : ℝ) (U : Set ℝ), s < b → s ∈ D.regular → 0 ≤ K →
    IsOpen U → U ⊆ D.regular → Ioc s b ⊆ U →
    slabLogLaplacian S s (b - s) →
    (∀ t ∈ Ioc s b, ∀ x, -K ≤ metricScalarAt (S.family.metric t) x) →
    ∀ (h : C^∞⟮I, M; ℝ⟯) (u : ℝ → C^∞⟮I, M; ℝ⟯), HasCompactSupport h →
      ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc s b ×ˢ (univ : Set M)) →
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => u p.1 p.2) (U ×ˢ (univ : Set M)) →
      (∀ x, u s x = h x) → (∀ t ∈ Ioc s b, ∀ x, |u t x| ≤ B) →
      (∀ t ∈ U, ∀ x, HasDerivAt (fun r => u r x) (ΔG (S.family.metric t) (u t) x) t) →
      ∃ N : ℝ, 0 ≤ N ∧
        (∀ t ∈ Icc s b, ∀ x, |ΔG (S.family.metric t) h x| ≤ N) ∧
        ∀ t ∈ Icc s b, ∀ x, |u t x - h x| ≤ N * (t - s)

open DifferentialGeometry.Analysis
open private laplacian_jointContinuousOn from RicciFlow.Analysis.Sobolev.CovectorWeakNormSubsolution
open private laplace_scale from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatBarrier

omit [SigmaCompactSpace M] in
private lemma test_bounds {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {s b : ℝ} (hr : Icc s b ⊆ D.regular)
    (h : C^∞⟮I, M; ℝ⟯) (hh : HasCompactSupport h) :
    ∃ N : ℝ, 0 ≤ N ∧ (∀ x, |h x| ≤ N) ∧
      ∀ t ∈ Icc s b, ∀ x, |ΔG (S.family.metric t) h x| ≤ N := by
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  have hz : CovectorWeakNorm.JointSmoothOn D.regular S.family.metric (fun _ => 0) := by
    refine ⟨fun z i j =>
      hS.smoothMetric.chartGramMatrix_contDiffOn (G := S.family) Subset.rfl z i j, ?_⟩
    exact ((contMDiff_zeroSection ℝ (fun x : M => TangentSpace I x →L[ℝ] ℝ)).comp
      contMDiff_snd).contMDiffOn
  have hl := laplacian_jointContinuousOn S.family.metric _ D.regular_isOpen hz (fun _ => h)
    (h.contMDiff.comp contMDiff_snd).contMDiffOn
  have hs : IsCompact (tsupport h) := hh
  obtain ⟨A, ha⟩ := hs.exists_bound_of_continuousOn h.contMDiff.continuous.continuousOn
  obtain ⟨C, hc⟩ := ((isCompact_Icc (a := s) (b := b)).prod hs).exists_bound_of_continuousOn
    (hl.mono (prod_mono hr (subset_univ _)))
  let N := max 0 (max A C)
  have hn : 0 ≤ N := le_max_left _ _
  refine ⟨N, hn, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ tsupport h
    · rw [← Real.norm_eq_abs]
      exact (ha x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
    rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
    exact hn
  intro t ht x
  by_cases hx : x ∈ tsupport h
  · rw [← Real.norm_eq_abs]
    exact (hc (t, x) ⟨ht, hx⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
  have he : (h : M → ℝ) =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [(isClosed_tsupport h).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have h₀ : ΔG (S.family.metric t) h x = 0 :=
    (Δ_g_congr_of_eventuallyEq _ h.contMDiff contMDiff_const he).trans (Δ_g_const _ _ _)
  rwa [h₀, abs_zero]

/-- A compact initial value has a uniform linear rate in both directions. -/
theorem native_initial_rate {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeInitialRateContract S := by
  intro hS s b K B J hsb hs hk ho hj hm hl hr h u hh hcont hu hi hb hd
  have hreg : Icc s b ⊆ D.regular := by
    intro t ht
    rcases ht.1.eq_or_lt with e | e
    · exact e ▸ hs
    exact hj (hm ⟨e, ht.2⟩)
  obtain ⟨N, hn, hv, hΔ⟩ := test_bounds S hS hreg h hh
  refine ⟨N, hn, hΔ, ?_⟩
  intro t ht x
  rcases ht.1.eq_or_lt with e | e
  · simp [← e, hi]
  have hm' : Ioc s t ⊆ Ioc s b := Ioc_subset_Ioc_right ht.2
  have hl' : slabLogLaplacian S s (t - s) := by
    obtain ⟨L, C, hL, hp, hf⟩ := hl
    exact ⟨L, C, hL, hp, fun r h' => hf r ⟨h'.1, h'.2.trans (sub_le_sub_right ht.2 _)⟩⟩
  have bound (σ : ℝ) (hσ : |σ| = 1) : σ * (u t x + -1 * h x) + -(N * (t - s)) ≤ 0 := by
    let V : ℝ → C^∞⟮I, M; ℝ⟯ := fun r =>
      σ • (u r + (-1 : ℝ) • h) + ContMDiffMap.const (-(N * (r - s)))
    have hc : ContinuousOn (fun p : ℝ × M => V p.1 p.2) (Icc s t ×ˢ (univ : Set M)) :=
      (continuousOn_const.mul ((hcont.mono (prod_mono (Icc_subset_Icc_right ht.2) Subset.rfl)).add
        (continuous_const.mul (h.contMDiff.continuous.comp continuous_snd)).continuousOn)).add
        (continuous_const.mul (continuous_fst.sub continuous_const)).neg.continuousOn
    have hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => V p.1 p.2) (J ×ˢ (univ : Set M)) :=
      (contMDiffOn_const.mul (hu.add
        (contMDiff_const.mul (h.contMDiff.comp contMDiff_snd)).contMDiffOn)).add
        (contMDiff_const.mul (contMDiff_fst.sub contMDiff_const)).neg.contMDiffOn
    refine native_bounded_comparison S hS s t K (B + N) J e hs hk ho hj
      (hm'.trans hm) hl' (fun r h' => hr r (hm' h')) V hc hw ?_ ?_ ?_ x
    · intro y
      change σ * (u s y + -1 * h y) + -(N * (s - s)) ≤ 0
      simp [hi]
    · intro r hr' y
      change σ * (u r y + -1 * h y) + -(N * (r - s)) ≤ B + N
      refine (add_le_of_nonpos_right (neg_nonpos.mpr
        (mul_nonneg hn (sub_nonneg.mpr hr'.1.le)))).trans ((le_abs_self _).trans ?_)
      rw [abs_mul, hσ, one_mul, neg_one_mul, ← sub_eq_add_neg]
      exact (abs_sub _ _).trans (add_le_add (hb _ (hm' hr') y) (hv y))
    intro r hr' y
    have h' := hm' hr'
    have hder := (((hd r (hm h') y).add_const (-1 * h y)).const_mul σ).add
      (((hasDerivAt_id' r).sub_const s).const_mul N).neg
    have hval : deriv (fun a => V a y) r =
        σ * ΔG (S.family.metric r) (u r) y + -(N * 1) := hder.deriv
    rw [hval]
    unfold V
    rw [Δ_g_add, laplace_scale, Δ_g_add, laplace_scale, Δ_g_const]
    have hle := le_abs_self (σ * ΔG (S.family.metric r) h y)
    rw [abs_mul, hσ, one_mul] at hle
    linarith only [hle.trans (hΔ r ⟨h'.1.le, h'.2⟩ y)]
  exact abs_le.mpr ⟨by linarith only [bound (-1) (by simp)],
    by linarith only [bound 1 (by simp)]⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_initial_rate))

end DifferentialGeometry.PDE.RicciFlow
end
