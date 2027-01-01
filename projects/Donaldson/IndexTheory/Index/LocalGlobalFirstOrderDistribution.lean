import IndexTheory.Index.FirstOrderGraphMollification
import IndexTheory.Index.SpinorChartCoefficientExtension4

/-!
Coefficient transport for the canonical scalar-test weak equation. The unknown,
output, directions, and measure are unchanged. Only almost-everywhere equality
of each existing integrand is used; no integral is split or regularity assumed.
-/

noncomputable section

namespace IndexTheory.Index.WeakEquationCoefficientCongruence

open MeasureTheory Filter Set FirstOrderGraphMollification
open scoped ContDiff

variable {E V W ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype ι]

theorem weakEquation_of_agree_on_support (μ : Measure E)
    {a a' : ι → E → V →L[ℝ] W} {b b' : E → V →L[ℝ] W}
    {v : ι → E} {u : E → V} {f : E → W} {K : Set E}
    (hw : WeakEquation μ a b v u f)
    (hu : ∀ᵐ x ∂μ, x ∉ K → u x = 0)
    (ha : ∀ x ∈ K, ∀ j, a' j x = a j x)
    (hDa : ∀ x ∈ K, ∀ j, fderiv ℝ (a' j) x = fderiv ℝ (a j) x)
    (hb : ∀ x ∈ K, b' x = b x) :
    WeakEquation μ a' b' v u f := by
  intro φ hφ hφc
  have hprincipal (j : ι) :
      (∫ x, fderiv ℝ φ x (v j) • a' j x (u x) ∂μ) =
        ∫ x, fderiv ℝ φ x (v j) • a j x (u x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    by_cases hxK : x ∈ K
    · rw [ha x hxK j]
    · simp only [hx hxK, map_zero, smul_zero]
  have hderivative (j : ι) :
      (∫ x, φ x • (fderiv ℝ (a' j) x (v j)) (u x) ∂μ) =
        ∫ x, φ x • (fderiv ℝ (a j) x (v j)) (u x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    by_cases hxK : x ∈ K
    · rw [hDa x hxK j]
    · simp only [hx hxK, map_zero, smul_zero]
  have hzeroth : (∫ x, φ x • b' x (u x) ∂μ) = ∫ x, φ x • b x (u x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    by_cases hxK : x ∈ K
    · rw [hb x hxK]
    · simp only [hx hxK, map_zero, smul_zero]
  simp_rw [hprincipal, hderivative, hzeroth]
  exact hw φ hφ hφc

end IndexTheory.Index.WeakEquationCoefficientCongruence


noncomputable section
namespace IndexTheory.Index.LocalGlobalWeakEquation
open MeasureTheory Filter Function Set
open FirstOrderGraphMollification
open scoped Topology ContDiff

variable {E V W ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype ι]
  (μ : Measure E)

/-- A genuine compact cutoff transports the equation for tests supported in
Ω to every compact smooth test, on the same actual u,f and coefficient fields.
The only measure manipulation is AE congruence of each integral. -/
theorem weakEquation_of_local_tests_cutoff
    (a : ι → E → V →L[ℝ] W) (b : E → V →L[ℝ] W) (v : ι → E)
    (u : E → V) (f : E → W) {K Ω : Set E} (η : E → ℝ)
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηΩ : tsupport η ⊆ Ω)
    (hη1 : ∀ᶠ x in 𝓝ˢ K, η x = 1)
    (hu : ∀ᵐ x ∂μ, x ∉ K → u x = 0) (hf : ∀ᵐ x ∂μ, x ∉ K → f x = 0)
    (hloc : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x, φ x • f x ∂μ) =
        -(∑ j, ∫ x, fderiv ℝ φ x (v j) • a j x (u x) ∂μ) -
          (∑ j, ∫ x, φ x • (fderiv ℝ (a j) x (v j)) (u x) ∂μ) +
            ∫ x, φ x • b x (u x) ∂μ) :
    WeakEquation μ a b v u f := by
  intro φ hφ hφc
  let ψ : E → ℝ := fun x => η x * φ x
  have hψ : ContDiff ℝ ∞ ψ := hη.mul hφ
  have hψc : HasCompactSupport ψ := hηc.mul_right
  have hψΩ : tsupport ψ ⊆ Ω := tsupport_mul_subset_left.trans hηΩ
  have hlocal := hloc ψ hψ hψc hψΩ
  have hnear (x : E) (hx : x ∈ K) : ψ =ᶠ[𝓝 x] φ := by
    filter_upwards [hη1.filter_mono (nhds_le_nhdsSet hx)] with y hy
    simp only [ψ, hy, one_mul]
  have hvalue (x : E) (hx : x ∈ K) : ψ x = φ x := (hnear x hx).self_of_nhds
  have hderiv (x : E) (hx : x ∈ K) : fderiv ℝ ψ x = fderiv ℝ φ x := (hnear x hx).fderiv_eq
  have hleft : (∫ x, ψ x • f x ∂μ) = ∫ x, φ x • f x ∂μ := by
    apply integral_congr_ae
    filter_upwards [hf] with x hx
    by_cases hK : x ∈ K
    · rw [hvalue x hK]
    · rw [hx hK]
      simp only [smul_zero]
  have hfirst (j : ι) : (∫ x, fderiv ℝ ψ x (v j) • a j x (u x) ∂μ) =
      ∫ x, fderiv ℝ φ x (v j) • a j x (u x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    by_cases hK : x ∈ K
    · rw [hderiv x hK]
    · rw [hx hK]
      simp only [map_zero, smul_zero]
  have hcoeff (j : ι) : (∫ x, ψ x • (fderiv ℝ (a j) x (v j)) (u x) ∂μ) =
      ∫ x, φ x • (fderiv ℝ (a j) x (v j)) (u x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    by_cases hK : x ∈ K
    · rw [hvalue x hK]
    · rw [hx hK]
      simp only [map_zero, smul_zero]
  have hzero : (∫ x, ψ x • b x (u x) ∂μ) = ∫ x, φ x • b x (u x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    by_cases hK : x ∈ K
    · rw [hvalue x hK]
    · rw [hx hK]
      simp only [map_zero, smul_zero]
  simpa only [hleft, hfirst, hcoeff, hzero] using hlocal


section ConstructedCutoff
variable [FiniteDimensional ℝ E]
open CoefficientExtension

/-- The cutoff needed for local-to-global transport is constructed from K⊂Ω;
it is not supplied as a new hypothesis. -/
theorem weakEquation_of_local_tests
    (a : ι → E → V →L[ℝ] W) (b : E → V →L[ℝ] W) (v : ι → E)
    (u : E → V) (f : E → W) {K Ω : Set E}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hu : ∀ᵐ x ∂μ, x ∉ K → u x = 0) (hf : ∀ᵐ x ∂μ, x ∉ K → f x = 0)
    (hloc : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x, φ x • f x ∂μ) =
        -(∑ j, ∫ x, fderiv ℝ φ x (v j) • a j x (u x) ∂μ) -
          (∑ j, ∫ x, φ x • (fderiv ℝ (a j) x (v j)) (u x) ∂μ) +
            ∫ x, φ x • b x (u x) ∂μ) :
    WeakEquation μ a b v u f := by
  obtain ⟨hη,hηc,hηΩ,hη1,_⟩ := compactCutoff_spec hK hΩ hKΩ
  exact weakEquation_of_local_tests_cutoff μ a b v u f (compactCutoff hK hΩ hKΩ)
    hη hηc hηΩ hη1 hu hf hloc

/-- Local tests for the original coefficient fields give the canonical global
weak equation for their actual compact cutoff extensions, on the same u,f. -/
theorem weakEquation_compactExtension_of_local_tests
    (a : ι → E → V →L[ℝ] W) (b : E → V →L[ℝ] W) (v : ι → E)
    (u : E → V) (f : E → W) {K Ω : Set E}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hu : ∀ᵐ x ∂μ, x ∉ K → u x = 0) (hf : ∀ᵐ x ∂μ, x ∉ K → f x = 0)
    (hloc : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x, φ x • f x ∂μ) =
        -(∑ j, ∫ x, fderiv ℝ φ x (v j) • a j x (u x) ∂μ) -
          (∑ j, ∫ x, φ x • (fderiv ℝ (a j) x (v j)) (u x) ∂μ) +
            ∫ x, φ x • b x (u x) ∂μ) :
    WeakEquation μ (fun j => compactExtension hK hΩ hKΩ (a j))
      (compactExtension hK hΩ hKΩ b) v u f := by
  apply WeakEquationCoefficientCongruence.weakEquation_of_agree_on_support μ
    (weakEquation_of_local_tests μ a b v u f hK hΩ hKΩ hu hf hloc) hu
  · intro x hx j
    exact ((compactExtension_family_eventuallyEq hK hΩ hKΩ a).self_of_nhdsSet x hx j).1
  · intro x hx j
    exact ((compactExtension_family_eventuallyEq hK hΩ hKΩ a).self_of_nhdsSet x hx j).2
  · intro x hx
    exact (compactExtension_eventuallyEq hK hΩ hKΩ b).self_of_nhdsSet hx

variable [BorelSpace E] [MeasureTheory.Measure.IsAddHaarMeasure μ]

omit [Fintype ι] in
/-- Every global test summand for the actual extensions is genuinely
integrable when the original fields are locally smooth and u,f are L2. -/
theorem compactExtension_weak_test_integrable
    {a : ι → E → V →L[ℝ] W} {b : E → V →L[ℝ] W} (v : ι → E)
    {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (ha : ∀ j, ContDiffOn ℝ ∞ (a j) Ω) (hb : ContDiffOn ℝ ∞ b Ω)
    {u : E → V} (hu : MemLp u 2 μ) {f : E → W} (hf : MemLp f 2 μ)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (fun x => φ x • f x) μ ∧
      (∀ j, Integrable (fun x => fderiv ℝ φ x (v j) • compactExtension hK hΩ hKΩ (a j) x (u x)) μ) ∧
      (∀ j, Integrable (fun x => φ x • (fderiv ℝ (compactExtension hK hΩ hKΩ (a j)) x (v j)) (u x)) μ) ∧
      Integrable (fun x => φ x • compactExtension hK hΩ hKΩ b x (u x)) μ :=
  weak_test_integrable μ (fun j => (contDiff_compactExtension hK hΩ hKΩ (ha j)).of_le (by simp))
    (contDiff_compactExtension hK hΩ hKΩ hb).continuous v hu hf hφ hc

end ConstructedCutoff
end IndexTheory.Index.LocalGlobalWeakEquation
