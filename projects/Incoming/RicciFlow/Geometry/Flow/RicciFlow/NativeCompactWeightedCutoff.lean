/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSelectedRowQuotientAction
import RicciFlow.Analysis.Sobolev.VectorWeightedCutoff
import DifferentialGeometry.Geometry.Metric.Family.Regularity.DifferentialOperator

/-! # Original compact-slab weighted cutoff coefficients -/
noncomputable section
open DifferentialGeometry.Geometry.Operator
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
variable [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- The original regular compact slab supplies weighted cutoff coefficients before
any open domain, source or exhaustion is chosen. -/
def nativeCompactWeightedCutoffContract
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (c T : ℝ) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) : Prop :=
  ∃ C₀ C₁ : ℝ≥0,
    (∀ r ∈ Icc (c - T) c, ∀ x : M,
      φ x ^ 2 ≤ (C₀ : ℝ) * k r x ∧
      (S.family.metric r).inner x (gradFun (S.family.metric r) φ x)
        (gradFun (S.family.metric r) φ x) ≤ (C₁ : ℝ) * k r x) ∧
    ∀ r ∈ Icc (c - T) c, ∀ U : TopologicalSpace.Opens M,
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := (S.family.metric r).restrictOpen U
    let κ := fun x : U => k r (x : M)
    let ψ := fun x : U => φ (x : M)
    let hκ := (k r).contMDiff.comp contMDiff_subtype_val
    let hψ := hφ.comp contMDiff_subtype_val
    ∀ (Ak A B : ℝ) (hAk : 0 ≤ Ak) (hA : 0 ≤ A) (hB : 0 ≤ B)
      (hak : ∀ x, |κ x| ≤ Ak) (ha : ∀ x, |ψ x| ≤ A)
      (hb : ∀ x, Real.sqrt (q.inner x (gradFun q ψ x) (gradFun q ψ x)) ≤ B),
      vectorH1WeightedCutoffBoundContract q κ ψ hκ hψ Ak A B hAk hA hB hak ha hb C₀ C₁


/-- Original smoothness and positivity supply cutoff coefficients uniformly on the compact slab. -/
theorem exists_native_compact_weighted_cutoff
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (c T : ℝ) (hKD : Icc (c - T) c ⊆ D.regular)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hc : HasCompactSupport φ) :
    nativeCompactWeightedCutoffContract S k c T φ hφ := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let J := Icc (c - T) c
  let K := tsupport φ
  have hK : IsCompact K := hc
  have hkJ : ContinuousOn (fun p : ℝ × M => k p.1 p.2) (J ×ˢ (univ : Set M)) :=
    hk.continuousOn.mono (prod_mono hKD (subset_refl _))
  have hnz : ∀ p ∈ J ×ˢ (univ : Set M), k p.1 p.2 ≠ 0 :=
    fun p hp => (hpos p.1 (hKD hp.1) p.2).ne'
  have hg : ContinuousOn (fun p : ℝ × M =>
      (S.family.metric p.1).inner p.2 (gradFun (S.family.metric p.1) φ p.2)
        (gradFun (S.family.metric p.1) φ p.2)) (J ×ˢ (univ : Set M)) :=
    hS.smoothMetric.gradient_norm_sq_continuousOn hKD hφ
  have hq₀ : ContinuousOn (fun p : ℝ × M => φ p.2 ^ 2 / k p.1 p.2)
      (J ×ˢ (univ : Set M)) :=
    ((hφ.continuous.comp continuous_snd).pow 2).continuousOn.div hkJ hnz
  have hq₁ : ContinuousOn (fun p : ℝ × M =>
      (S.family.metric p.1).inner p.2 (gradFun (S.family.metric p.1) φ p.2)
        (gradFun (S.family.metric p.1) φ p.2) / k p.1 p.2) (J ×ˢ (univ : Set M)) :=
    hg.div hkJ hnz
  obtain ⟨B₀, hb₀⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (hq₀.mono (prod_mono (subset_refl _) (subset_univ K)))
  obtain ⟨B₁, hb₁⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (hq₁.mono (prod_mono (subset_refl _) (subset_univ K)))
  let C₀ : ℝ≥0 := ⟨max 0 B₀, le_max_left _ _⟩
  let C₁ : ℝ≥0 := ⟨max 0 B₁, le_max_left _ _⟩
  have hbound : ∀ r ∈ J, ∀ x : M,
      φ x ^ 2 ≤ (C₀ : ℝ) * k r x ∧
      (S.family.metric r).inner x (gradFun (S.family.metric r) φ x)
        (gradFun (S.family.metric r) φ x) ≤ (C₁ : ℝ) * k r x := by
    intro r hr x
    have hkpos := hpos r (hKD hr) x
    by_cases hx : x ∈ K
    · have hb₀' : |φ x ^ 2 / k r x| ≤ B₀ := by
        simpa only [Real.norm_eq_abs] using hb₀ (r, x) ⟨hr, hx⟩
      have hb₁' : |(S.family.metric r).inner x (gradFun (S.family.metric r) φ x)
          (gradFun (S.family.metric r) φ x) / k r x| ≤ B₁ := by
        simpa only [Real.norm_eq_abs] using hb₁ (r, x) ⟨hr, hx⟩
      have h₀ : φ x ^ 2 / k r x ≤ (C₀ : ℝ) :=
        (le_abs_self _).trans (hb₀'.trans (le_max_right 0 B₀))
      have h₁ : (S.family.metric r).inner x (gradFun (S.family.metric r) φ x)
          (gradFun (S.family.metric r) φ x) / k r x ≤ (C₁ : ℝ) :=
        (le_abs_self _).trans (hb₁'.trans (le_max_right 0 B₁))
      exact ⟨(div_le_iff₀ hkpos).mp h₀, (div_le_iff₀ hkpos).mp h₁⟩
    · have hφ₀ : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hg₀ : gradFun (S.family.metric r) φ x = 0 := by
        by_contra hne
        exact hx (support_gradFun_subset (S.family.metric r) φ hne)
      constructor
      · rw [hφ₀, zero_pow (by decide : 2 ≠ 0)]
        exact mul_nonneg C₀.property hkpos.le
      · simp only [hg₀, map_zero]
        exact mul_nonneg C₁.property hkpos.le
  refine ⟨C₀, C₁, hbound, ?_⟩
  intro r hr U _σ q κ ψ hκ hψ Ak A B hAk hA hB hak ha hb
  apply vectorH1Mul_weighted_bound_sq q κ ψ hκ hψ Ak A B hAk hA hB hak ha hb C₀ C₁
  · intro x
    exact (hbound r hr x).1
  · intro x
    have hh := gradFun_restrictOpen (S.family.metric r) U φ x
      (hφ.mdifferentiable (by simp)).mdifferentiableAt
    rw [mfderiv_subtype_val_apply] at hh
    change (S.family.metric r).inner (x : M) (gradFun q ψ x) (gradFun q ψ x) ≤ _
    rw [hh]
    exact (hbound r hr x).2

end DifferentialGeometry.PDE.RicciFlow
end
