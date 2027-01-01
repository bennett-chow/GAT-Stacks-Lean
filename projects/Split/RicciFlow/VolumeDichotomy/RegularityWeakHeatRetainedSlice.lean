/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityWeakHeatSourceSlice

/-! # The actual derivative of a moving compact test on the common retained patch -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
/-- A bound for the genuine raw time derivative on a retained patch pays
for the tested time derivative there. The test and its derivative vanish
off one compact spatial projection. Neither needs to be constant in time. -/
theorem regularity_saturated_test_retained_derivative_data
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) {u : ℝ → M → ℝ}
    {c d : ℝ} {S : Set ℝ} (hSJ : S ⊆ Icc c d)
    (hs : ∀ t ∈ S, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (u t))
    (hh : ∀ t ∈ S, ∀ x, HasDerivAt (fun s => u s x) (laplacian (LeviCivita (G t)) (G t) (u t) x) t)
    {J : Set ℝ} {O : Set M} (φ : RegularityWeakHeatSpacetimeTest (E := E) J O) {m : ℝ} (hm : 0 < m)
    {L : ℝ} (hL : ∀ t ∈ S, ∀ x ∈ O, |deriv (fun s => u s x) t| ≤ L) :
    let P := Prod.snd '' tsupport (uncurry φ.val)
    let F := fun t x => regularityValueTruncation m (u t x)*φ.val t x
    ∃ B : ℝ, (∀ t ∈ S, Continuous (F t)) ∧ (∀ t ∈ S, ∀ x ∉ P, F t x = 0) ∧
      (∀ t ∈ S, ∀ x, DifferentiableAt ℝ (fun s => F s x) t) ∧
      (∀ t ∈ S, Continuous (fun x => deriv (fun s => F s x) t)) ∧
      (∀ t ∈ S, ∀ x ∉ P, deriv (fun s => F s x) t = 0) ∧
      (∀ t ∈ S, ∀ x ∈ P, |deriv (fun s => F s x) t| ≤ B) := by
  intro P F
  have hP : IsCompact P := φ.property.2.1.image continuous_snd
  have hPO : P ⊆ O := by
    rintro x ⟨z,hz,rfl⟩
    exact (φ.property.2.2 hz).2
  have hφd := (regularity_spacetime_test_time_derivative_contMDiff φ.property.1).continuous
  obtain ⟨A,hA⟩ := ((isCompact_Icc (a := c) (b := d)).prod hP).exists_bound_of_continuousOn
    φ.property.1.continuous.continuousOn
  obtain ⟨H,hH⟩ := ((isCompact_Icc (a := c) (b := d)).prod hP).exists_bound_of_continuousOn
    hφd.continuousOn
  have hsl : Continuous (regularityValueTruncationSlope m) := continuous_iff_continuousAt.mpr
    (fun x => (regularityValueTruncationSlope_hasDerivAt m x).continuousAt)
  have hz (s : ℝ) (x : M) (hx : x ∉ P) : F s x = 0 := by
    have he : φ.val s x = 0 := image_eq_zero_of_notMem_tsupport (f := uncurry φ.val) (x := (s,x))
      (fun h => hx ⟨(s,x),h,rfl⟩)
    simp only [F,he,mul_zero]
  have hφs (s : ℝ) : Continuous (φ.val s) := φ.property.1.continuous.comp
    (continuous_const.prodMk continuous_id)
  have hder (s : ℝ) (ht : s ∈ S) (x : M) :=
    regularity_saturated_moving_test_hasDerivAt (hh s ht) φ.property.1 hm x
  refine ⟨L*max 0 A + (m*(Real.pi/2))*H,
    fun t ht => (((regularityValueTruncation_contDiff m).continuous.comp (hs t ht).continuous).mul
      (hφs t)),fun t _ => hz t,fun t ht x => (hder t ht x).differentiableAt,?_,?_,?_⟩
  · intro t ht
    change Continuous (fun x => deriv (fun s => regularityValueTruncation m (u s x)*φ.val s x) t)
    simp_rw [fun x => (hder t ht x).deriv]
    exact (((hsl.comp (hs t ht).continuous).mul
      (contMDiff_laplacian_leviCivita (G t) (hs t ht)).continuous)
      |>.mul (hφs t)).add
      (((regularityValueTruncation_contDiff m).continuous.comp (hs t ht).continuous).mul
        (hφd.comp (continuous_const.prodMk continuous_id)))
  · intro t _ x hx
    rw [show (fun s => F s x) = fun _ => (0 : ℝ) from funext fun s => hz s x hx,deriv_const]
  · intro t ht x hx
    rw [(hder t ht x).deriv]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul (regularityValueTruncationSlope m _),abs_mul]
    have hsl₀ := regularityValueTruncationSlope_mem_Icc m (u t x)
    have hl := hL t ht x (hPO hx)
    rw [(hh t ht x).deriv] at hl
    have hfirst : |regularityValueTruncationSlope m (u t x)| *
        |laplacian (LeviCivita (G t)) (G t) (u t) x| ≤ L := by
      rw [abs_of_nonneg hsl₀.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hsl₀.2).trans hl
    exact add_le_add (mul_le_mul hfirst ((hA (t,x) ⟨hSJ ht,hx⟩).trans (le_max_right _ _))
      (abs_nonneg _) ((abs_nonneg _).trans hl))
      (mul_le_mul (regularityValueTruncation_abs_le hm _) (hH (t,x) ⟨hSJ ht,hx⟩)
        (abs_nonneg _) (by positivity))

end RicciFlow.VolumeDichotomy
