/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineKernelDirectionalIdentity
import Mathlib.Geometry.Manifold.BumpFunction

/-! # Smooth probability tests concentrating at a prescribed earlier chart point -/
noncomputable section
open Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- Smooth nonnegative tests with unit mass and shrinking supports approximate a
continuous family of point evaluations uniformly over compact parameter sets. -/
theorem closedRegularChart_uniform_approximation_by_compact_tests {A X : Type*}
    [TopologicalSpace X] [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    (μ : Measure A) [IsFiniteMeasureOnCompacts μ]
    (x : A) (φ : ℕ → A → ℝ) (smooth : ∀ i, Continuous (φ i))
    (hc : ∀ i, HasCompactSupport (φ i)) (nonneg : ∀ i, 0 ≤ φ i)
    (mass : ∀ i, (∫ y, φ i y ∂μ) = 1)
    (shrink : ∀ U ∈ 𝓝 x, ∀ᶠ i in atTop, tsupport (φ i) ⊆ U)
    (K : X × A → ℝ) (hK : Continuous K) {S : Set X} (hS : IsCompact S) :
    TendstoUniformlyOn (fun i z => ∫ y, φ i y * K (z,y) ∂μ) (fun z => K (z,x)) atTop S := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let O := {p : X × A | dist (K p) (K (p.1,x)) < ε/2}
  have op : IsOpen O :=
    isOpen_lt (hK.dist (hK.comp (continuous_fst.prodMk continuous_const))) continuous_const
  have contains : S ×ˢ {x} ⊆ O := by
    rintro ⟨z,y⟩ ⟨_,rfl⟩
    exact (dist_self _).trans_lt (half_pos hε)
  obtain ⟨V,U,_,hu,hV,hx,near⟩ := generalized_tube_lemma hS isCompact_singleton op contains
  filter_upwards [shrink U (hu.mem_nhds (hx (mem_singleton x)))] with i hi z hz
  have hiφ := (smooth i).integrable_of_hasCompactSupport (μ := μ) (hc i)
  have hif : Integrable (fun y => φ i y * K (z,y)) μ :=
    Continuous.integrable_of_hasCompactSupport
      ((smooth i).mul (hK.comp (continuous_const.prodMk continuous_id))) (hc i).mul_right
  have point (y : A) : ‖φ i y * K (z,y) - φ i y * K (z,x)‖ ≤ φ i y * (ε/2) := by
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (nonneg i y)]
    by_cases hy : y ∈ tsupport (φ i)
    · exact mul_le_mul_of_nonneg_left (near ⟨hV hz,hi hy⟩).le (nonneg i y)
    · rw [image_eq_zero_of_notMem_tsupport hy,zero_mul,zero_mul]
  have est := norm_integral_le_of_norm_le (hiφ.mul_const (ε/2)) (.of_forall point)
  rw [integral_sub hif (hiφ.mul_const (K (z,x))),integral_mul_const,integral_mul_const,mass i,
    one_mul,one_mul,Real.norm_eq_abs] at est
  rw [dist_comm,Real.dist_eq]
  exact est.trans_lt (half_lt_self hε)

/-- At any prescribed point of a regular slice chart one sequence of compact smooth
probability densities recovers every continuous scalar test against the original measure.
The entire sequence is supported in one compact set, and its supports shrink to the point. -/
theorem closedRegularChart_exists_concentrating_compact_tests
    (μ : Measure M) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] (x : M) :
    ∃ (C : Set M) (φ : ℕ → M → ℝ), IsCompact C ∧
      (∀ i, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (φ i) ∧ 0 ≤ φ i ∧ tsupport (φ i) ⊆ C ∧
        (∫ y, φ i y ∂μ) = 1) ∧
      (∀ U ∈ 𝓝 x, ∀ᶠ i in atTop, tsupport (φ i) ⊆ U) ∧
      ∀ f : M → ℝ, Continuous f → Tendsto (fun i => ∫ y, φ i y * f y ∂μ) atTop (𝓝 (f x)) := by
  obtain ⟨b,_,hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 d) x).exists_antitone_subbasis
  let m (i : ℕ) := ∫ y, b i y ∂μ
  have pos (i : ℕ) : 0 < m i := integral_pos_of_integrable_nonneg_nonzero (b i).continuous
    ((b i).continuous.integrable_of_hasCompactSupport (b i).hasCompactSupport)
    (fun _ => (b i).nonneg) (by rw [(b i).eq_one]; exact one_ne_zero)
  let φ (i : ℕ) (y : M) := (m i)⁻¹ * b i y
  have supp i : tsupport (φ i) = tsupport (b i) := by
    apply congrArg closure
    ext y
    simp only [mem_support, φ, mul_ne_zero_iff]
    exact and_iff_right (inv_ne_zero (pos i).ne')
  have nonneg (i : ℕ) : 0 ≤ φ i := fun y => mul_nonneg (inv_nonneg.mpr (pos i).le) (b i).nonneg
  have smooth (i : ℕ) : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (φ i) :=
    contMDiff_const.mul (b i).contMDiff
  have mass (i : ℕ) : (∫ y, φ i y ∂μ) = 1 := by
    change (∫ y, (m i)⁻¹ * b i y ∂μ) = 1
    rw [integral_const_mul]
    exact inv_mul_cancel₀ (pos i).ne'
  have shrink (U : Set M) (hU : U ∈ 𝓝 x) : ∀ᶠ i in atTop, tsupport (φ i) ⊆ U :=
    (hb.eventually_subset hU).mono fun i sub => (supp i).le.trans sub
  refine ⟨tsupport (b 0), φ, (b 0).hasCompactSupport, fun i =>
    ⟨smooth i,nonneg i,(supp i).le.trans (hb.antitone (Nat.zero_le i)),mass i⟩,shrink,?_⟩
  intro f hf
  have compact (i : ℕ) : HasCompactSupport (φ i) := by
    change IsCompact (tsupport (φ i))
    rw [supp]
    exact (b i).hasCompactSupport
  have uniform := closedRegularChart_uniform_approximation_by_compact_tests μ x φ
    (fun i => (smooth i).continuous) compact nonneg mass shrink
    (fun z : Unit × M => f z.2) (hf.comp continuous_snd) (isCompact_singleton (x := ()))
  exact uniform.tendsto_at (mem_singleton ())

end RicciFlow.VolumeDichotomy
