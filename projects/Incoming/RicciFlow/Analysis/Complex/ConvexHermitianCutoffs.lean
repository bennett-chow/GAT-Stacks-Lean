/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.ConvexLogCutoff
import RicciFlow.Analysis.Complex.GlobalHermitianSectionCapacity
import Mathlib.Topology.Order.Compact

/-!
# Convex cutoffs of the actual native Hermitian section

The original norm square and charts are retained. The positive norm threshold
proves smooth extension through zeros and compact support on the actual open
regular locus. The older ratio-profile implementation remains unchanged.
-/
noncomputable section
open Set Filter Bundle Manifold
open scoped Topology ContDiff
namespace DifferentialGeometry.ComplexDifferential.ConvexHermitianCutoffs
open GlobalHermitianSectionCapacity

universe u v w
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M]
  {V : M → Type w} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]

/-- The manuscript convex profile of the actual native squared section norm. -/
def profile (h : LineMetric (E := E) (V := V))
    (σ : HolSection (E := E) (V := V)) (C : ℝ) (k : ℕ) (x : M) : ℝ := by
  classical
  exact if normSquare h σ x = 0 then 0 else
    Analysis.ConvexLogCutoff.cutoff k (Real.log (normSquare h σ x) - C)

omit [∀ x, Module ℂ (V x)] [VectorBundle ℂ ℂ V] in
private theorem profile_eq_zero_of_small
    (h : LineMetric (E := E) (V := V)) (σ : HolSection (E := E) (V := V))
    (C : ℝ) (k : ℕ) (x : M)
    (hx : normSquare h σ x < Real.exp (C - ((k : ℝ) + 1))) : profile h σ C k x = 0 := by
  classical
  by_cases hz : normSquare h σ x = 0
  · simp only [profile, hz, ite_eq_left]
  · rw [profile, ite_eq_right hz]
    apply (Analysis.ConvexLogCutoff.cutoff_spec k).2.1
    have hp : 0 < normSquare h σ x :=
      lt_of_le_of_ne (normSquare_nonneg h σ x) (Ne.symm hz)
    have hl := (Real.log_lt_iff_lt_exp hp).mpr hx
    linarith

variable [IsScalarTower ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)]

private theorem profile_eventually_zero
    (h : LineMetric (E := E) (V := V)) (σ : HolSection (E := E) (V := V))
    (C : ℝ) (k : ℕ) {x : M} (hx : normSquare h σ x = 0) :
    profile h σ C k =ᶠ[𝓝 x] 0 := by
  have hh : normSquare h σ x < Real.exp (C - ((k : ℝ) + 1)) := by
    rw [hx]
    exact Real.exp_pos _
  filter_upwards [(contMDiff_normSquare h σ).continuous.continuousAt.eventually
    (gt_mem_nhds hh)] with y hy
  exact profile_eq_zero_of_small h σ C k y hy

/-- The actual convex norm profile extends smoothly across every section zero. -/
theorem contMDiff_profile (h : LineMetric (E := E) (V := V))
    (σ : HolSection (E := E) (V := V)) (C : ℝ) (k : ℕ) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (profile h σ C k) := by
  classical
  intro x
  by_cases hz : normSquare h σ x = 0
  · exact contMDiffAt_const.congr_of_eventuallyEq (profile_eventually_zero h σ C k hz)
  · have hq := contMDiff_normSquare h σ x
    have hl := ((Real.contDiffAt_log.mpr hz).comp_contMDiffAt hq).sub_const C
    have hcomp := (Analysis.ConvexLogCutoff.cutoff_spec k).1.comp_contMDiffAt hl
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [hq.continuousAt.eventually_ne hz] with y hy
    simp only [profile, ite_eq_right hy, Function.comp_apply]

/-- The support stays above the exact positive threshold in the original norm. -/
theorem tsupport_profile (h : LineMetric (E := E) (V := V))
    (σ : HolSection (E := E) (V := V)) (C : ℝ) (k : ℕ) :
    tsupport (profile h σ C k) ⊆
      {x | Real.exp (C - ((k : ℝ) + 1)) ≤ normSquare h σ x} := by
  apply closure_minimal ?_ (isClosed_le continuous_const (contMDiff_normSquare h σ).continuous)
  intro x hx
  by_contra hh
  exact hx (profile_eq_zero_of_small h σ C k x (lt_of_not_ge hh))

/-- Ambient compactness normalizes the actual norm and yields compactly supported
convex cutoffs on the given original regular open subtype, allowing extra zeros. -/
theorem exists_regular_cutoffs (h : LineMetric (E := E) (V := V))
    (σ : HolSection (E := E) (V := V)) (hM : IsCompact (univ : Set M))
    (G : TopologicalSpace.Opens M) (hG : regular σ ⊆ (G : Set M)) :
    ∃ C : ℝ, (∀ x : M, normSquare h σ x ≤ Real.exp C) ∧
      (∀ k, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x : G => profile h σ C k x) ∧
        HasCompactSupport (fun x : G => profile h σ C k x) ∧
        ∀ x : G, profile h σ C k x ∈ Icc (0 : ℝ) 1) ∧
      ∀ x : G, σ x ≠ 0 → Tendsto (fun k => profile h σ C k x) atTop (𝓝 1) := by
  classical
  obtain ⟨C, hC⟩ := hM.bddAbove_image (contMDiff_normSquare h σ).continuous.continuousOn
  have hbound (x : M) : normSquare h σ x ≤ Real.exp C := by
    have hh := hC (mem_image_of_mem (normSquare h σ) (mem_univ x))
    linarith [Real.add_one_le_exp C]
  refine ⟨C, hbound, ?_, ?_⟩
  · intro k
    refine ⟨(contMDiff_profile h σ C k).comp contMDiff_subtype_val, ?_, ?_⟩
    · let K : Set M := {x | Real.exp (C - ((k : ℝ) + 1)) ≤ normSquare h σ x}
      have hK : IsCompact K := hM.of_isClosed_subset
        (isClosed_le continuous_const (contMDiff_normSquare h σ).continuous) (subset_univ _)
      have hKG : K ⊆ Set.range (Subtype.val : G → M) := by
        intro x hx
        have hz : σ x ≠ 0 := by
          intro hz
          have hh := (normSquare_eq_zero h σ x).mpr hz
          change Real.exp (C - ((k : ℝ) + 1)) ≤ normSquare h σ x at hx
          rw [hh] at hx
          exact (not_le_of_gt (Real.exp_pos _)) hx
        exact ⟨⟨x, hG hz⟩, rfl⟩
      apply (Topology.IsInducing.subtypeVal.isCompact_preimage' hK hKG).of_isClosed_subset
        isClosed_closure
      apply closure_minimal ?_
        ((isClosed_le continuous_const (contMDiff_normSquare h σ).continuous).preimage
          continuous_subtype_val)
      intro x hx
      exact tsupport_profile h σ C k (subset_closure hx)
    · intro x
      by_cases hz : normSquare h σ x = 0
      · simp only [profile, hz, ite_eq_left]
        exact ⟨le_rfl, zero_le_one⟩
      · rw [profile, ite_eq_right hz]
        apply (Analysis.ConvexLogCutoff.cutoff_spec k).2.2.1
        have hp : 0 < normSquare h σ x :=
          lt_of_le_of_ne (normSquare_nonneg h σ x) (Ne.symm hz)
        have hl := (Real.log_le_iff_le_exp hp).mpr (hbound x)
        linarith
  · intro x hx
    have hz := mt (normSquare_eq_zero h σ x).mp hx
    simpa only [profile, ite_eq_right hz] using
      Analysis.ConvexLogCutoff.tendsto_cutoff (Real.log (normSquare h σ x) - C)

end DifferentialGeometry.ComplexDifferential.ConvexHermitianCutoffs
