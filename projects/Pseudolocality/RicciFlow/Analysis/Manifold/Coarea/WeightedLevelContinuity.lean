/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.LevelIntegral
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Continuous level integration for compact weights on the regular set -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped ContDiff Manifold Topology BigOperators
namespace RicciFlow.Analysis.Manifold.Coarea
open RicciFlow.Analysis.Integration.Measure
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A compact continuous weight supported on actual regular points has integrable
reciprocal-gradient restrictions to every level and a continuous level integral. -/
theorem continuous_integrable_level_inverseGradient
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {W : M → ℝ} (hW : Continuous W) (hK : HasCompactSupport W)
    (hreg : ∀ x ∈ tsupport W, mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    (∀ s : ℝ, IntegrableOn (fun x => W x /
      Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)))
      {x | f x = s} (riemannianHausdorffMeasure g n)) ∧
    Continuous (fun s : ℝ => ∫ x in {x | f x = s}, W x /
      Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x))
        ∂riemannianHausdorffMeasure g n) := by
  classical
  choose c hc hcoord using fun x : tsupport W => exists_scalar_adapted_chart hf (hreg x x.2)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : tsupport W => (c x).source)
    (fun x => (c x).open_source) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hc ⟨x, hx⟩⟩)
  let U : t → Set M := fun i => (c i.1).source
  have hcover : tsupport W ⊆ ⋃ i : t, U i := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I (isClosed_tsupport W)
    U (fun i => (c i.1).open_source) hcover
  let V : t → M → ℝ := fun i x => W x * ρ i x
  have hVc (i : t) : Continuous (V i) := hW.mul (ρ i).property.continuous
  have hVK (i : t) : HasCompactSupport (V i) := hK.mul_right
  have hVU (i : t) : tsupport (V i) ⊆ (c i.1).source :=
    (tsupport_mul_subset_right (f := W) (g := ρ i)).trans (hρ i)
  have hi (i : t) (s : ℝ) := integrableOn_level_inverseGradient_of_chart_support
    g (c i.1) hf (hcoord i.1) (hVc i) (hVK i) (hVU i) s
  have hcont (i : t) := continuous_level_inverseGradient_of_chart_support
    g (c i.1) hf (hcoord i.1) (hVc i) (hVK i) (hVU i)
  have hsum (x : M) : ∑ i : t, V i x = W x := by
    simp only [V, ← Finset.mul_sum]
    by_cases hx : W x = 0
    · simp [hx]
    · have h := ρ.sum_eq_one (subset_tsupport W hx)
      rw [finsum_eq_sum_of_fintype] at h
      rw [h, mul_one]
  have hsumdiv (x : M) :
      (∑ i : t, V i x / Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x))) =
      W x / Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)) := by
    rw [← Finset.sum_div, hsum]
  constructor
  · intro s
    have h := integrable_finsetSum Finset.univ (fun i _ => hi i s)
    simpa only [IntegrableOn, hsumdiv] using h
  · have h := continuous_finsetSum Finset.univ (fun i _ => hcont i)
    convert h using 1
    funext s
    rw [← integral_finsetSum _ (fun i _ => hi i s)]
    simp only [hsumdiv]

end RicciFlow.Analysis.Manifold.Coarea
