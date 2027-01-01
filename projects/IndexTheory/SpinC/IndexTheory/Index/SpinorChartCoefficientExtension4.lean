import IndexTheory.Index.SpinorChartCoefficients4

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000

/-!
Global Lipschitz constants for actual smooth compactly supported functions.
The pinned one-function theorem bounds the continuous compactly supported
Fréchet derivative and applies the mean value estimate. Finite families admit
one common constant, including the empty family. No dimensionality or
completeness assumption is needed on either normed space.
-/

noncomputable section

namespace IndexTheory.Index.CoefficientExtensionLipschitz

open scoped ContDiff NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_lipschitzWith_of_smooth_compactSupport {f : E → F}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ B : ℝ≥0, LipschitzWith B f :=
  ContDiff.lipschitzWith_of_hasCompactSupport hc hf (by simp)

theorem exists_uniform_lipschitzWith_of_smooth_compactSupport
    {κ : Type*} [Finite κ] (f : κ → E → F)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hc : ∀ i, HasCompactSupport (f i)) :
    ∃ B : ℝ≥0, ∀ i, LipschitzWith B (f i) := by
  classical
  let : Fintype κ := Fintype.ofFinite κ
  choose B hB using fun i => exists_lipschitzWith_of_smooth_compactSupport (hf i) (hc i)
  refine ⟨Finset.univ.sup B, fun i => ?_⟩
  exact (hB i).weaken (Finset.le_sup (Finset.mem_univ i))

end IndexTheory.Index.CoefficientExtensionLipschitz


noncomputable section
namespace IndexTheory.Index.CoefficientExtension
open Filter Function Set
open scoped Topology ContDiff Manifold NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A genuine smooth compact cutoff, identically one on a neighborhood of a
specified compact set and with topological support inside the given open set. -/
theorem exists_smooth_compact_cutoff {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hKΩ : K ⊆ Ω) :
    ∃ η : E → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ Ω ∧
      (∀ᶠ x in 𝓝ˢ K, η x = 1) ∧ ∀ x, η x ∈ Icc 0 1 := by
  obtain ⟨L, hL, hKL, hLΩ⟩ := exists_compact_between hK hΩ hKΩ
  obtain ⟨η, hη1, hη0, hηrange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ,E) hK.isClosed hKL (n := ⊤)
  have hs : tsupport (η : E → ℝ) ⊆ L := by
    apply closure_minimal _ hL.isClosed
    intro x hx
    by_contra hn
    exact hx (hη0 x hn)
  refine ⟨η, contMDiff_iff_contDiff.mp η.contMDiff,
    hL.of_isClosed_subset (isClosed_tsupport η) hs, hs.trans hLΩ, hη1, hηrange⟩

/-- A single chosen cutoff will be shared by every coefficient in the family. -/
def compactCutoff {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) : E → ℝ :=
  Classical.choose (exists_smooth_compact_cutoff hK hΩ hKΩ)

theorem compactCutoff_spec {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) :
    ContDiff ℝ ∞ (compactCutoff hK hΩ hKΩ) ∧
      HasCompactSupport (compactCutoff hK hΩ hKΩ) ∧
      tsupport (compactCutoff hK hΩ hKΩ) ⊆ Ω ∧
      (∀ᶠ x in 𝓝ˢ K, compactCutoff hK hΩ hKΩ x = 1) ∧
      ∀ x, compactCutoff hK hΩ hKΩ x ∈ Icc 0 1 :=
  Classical.choose_spec (exists_smooth_compact_cutoff hK hΩ hKΩ)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The extension is the actual product of the chosen cutoff with the supplied
coefficient field, including its original total values outside the chart. -/
def compactExtension {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (f : E → F) (x : E) : F := compactCutoff hK hΩ hKΩ x • f x

/-- Global smoothness follows from local coefficient smoothness wherever the
cutoff can be nonzero, and the genuinely zero germ elsewhere. -/
theorem contDiff_compactExtension {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hKΩ : K ⊆ Ω) {f : E → F} (hf : ContDiffOn ℝ ∞ f Ω) :
    ContDiff ℝ ∞ (compactExtension hK hΩ hKΩ f) := by
  obtain ⟨hη, _, hs, _, _⟩ := compactCutoff_spec hK hΩ hKΩ
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport (compactCutoff hK hΩ hKΩ)
  · exact hη.contDiffAt.smul (hf.contDiffAt (hΩ.mem_nhds (hs hx)))
  · apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
    have he := notMem_tsupport_iff_eventuallyEq.mp hx
    filter_upwards [he] with y hy
    simp only [compactExtension, hy, Pi.zero_apply, zero_smul]

theorem hasCompactSupport_compactExtension {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hKΩ : K ⊆ Ω) (f : E → F) :
    HasCompactSupport (compactExtension hK hΩ hKΩ f) :=
  (compactCutoff_spec hK hΩ hKΩ).2.1.smul_right

theorem tsupport_compactExtension_subset {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hKΩ : K ⊆ Ω) (f : E → F) :
    tsupport (compactExtension hK hΩ hKΩ f) ⊆ Ω :=
  (tsupport_smul_subset_left _ _).trans (compactCutoff_spec hK hΩ hKΩ).2.2.1

/-- One neighborhood of K gives equality with the original field. -/
theorem compactExtension_eventuallyEq {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hKΩ : K ⊆ Ω) (f : E → F) :
    compactExtension hK hΩ hKΩ f =ᶠ[𝓝ˢ K] f := by
  filter_upwards [(compactCutoff_spec hK hΩ hKΩ).2.2.2.1] with x hx
  simp only [compactExtension, hx, one_smul]

/-- The full first derivative agrees on a neighborhood of K, not merely at
points of K. No differentiability premise is required for germ locality. -/
theorem fderiv_compactExtension_eventuallyEq {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hKΩ : K ⊆ Ω) (f : E → F) :
    fderiv ℝ (compactExtension hK hΩ hKΩ f) =ᶠ[𝓝ˢ K] fderiv ℝ f := by
  filter_upwards [(compactExtension_eventuallyEq hK hΩ hKΩ f).eventually_nhdsSet] with x hx
  exact Filter.EventuallyEq.fderiv_eq hx

/-- A single internally obtained global Lipschitz constant controls the whole
finite extended family; it is chosen before the family index or evaluation point. -/
theorem exists_uniform_lipschitzWith_compactExtension {κ : Type*} [Finite κ]
    {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (f : κ → E → F) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) Ω) :
    ∃ B : ℝ≥0, ∀ i, LipschitzWith B (compactExtension hK hΩ hKΩ (f i)) :=
  CoefficientExtensionLipschitz.exists_uniform_lipschitzWith_of_smooth_compactSupport _
    (fun i => contDiff_compactExtension hK hΩ hKΩ (hf i))
    (fun i => hasCompactSupport_compactExtension hK hΩ hKΩ (f i))

/-- A common neighborhood gives value and full derivative agreement for all
members of a family, regardless of the cardinality of the index type. -/
theorem compactExtension_family_eventuallyEq {κ : Type*}
    {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (f : κ → E → F) :
    ∀ᶠ x in 𝓝ˢ K, ∀ i,
      compactExtension hK hΩ hKΩ (f i) x = f i x ∧
        fderiv ℝ (compactExtension hK hΩ hKΩ (f i)) x = fderiv ℝ (f i) x := by
  filter_upwards [(compactCutoff_spec hK hΩ hKΩ).2.2.2.1.eventually_nhdsSet] with x hx
  intro i
  have he : compactExtension hK hΩ hKΩ (f i) =ᶠ[𝓝 x] f i := by
    filter_upwards [hx] with y hy
    simp only [compactExtension, hy, one_smul]
  exact ⟨he.self_of_nhds, he.fderiv_eq⟩

end IndexTheory.Index.CoefficientExtension

namespace IndexTheory.Index.Spin4.ChartCoefficientExtension4
open Bundle Filter Set DifferentialGeometry
open ChartCoefficients4 CoefficientExtension
open scoped Manifold ContDiff Topology NNReal

private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
local notation "CoeffIndex" => Option (Fin (Module.finrank ℝ E4))

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]

  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x, MetricTangentCoframe g x)

/-- `none` indexes the genuine zeroth coefficient, and `some j` the genuine
principal coefficient. This finite family uses only the original chiral models. -/
def positiveCoefficientField (a b : M) : CoeffIndex → EuStd → (positiveSpinors →L[ℝ] negativeSpinors)
  | none => positiveZerothCoefficient A g q a b
  | some j => positivePrincipalCoefficient (C := C) g q a b j

/-- The corresponding actual negative chiral coefficient family. -/
def negativeCoefficientField (a b : M) : CoeffIndex → EuStd → (negativeSpinors →L[ℝ] positiveSpinors)
  | none => negativeZerothCoefficient A g q a b
  | some j => negativePrincipalCoefficient (C := C) g q a b j

theorem contDiffOn_positiveCoefficientField (R : SpinCFrameRegularity4 A g q)
    (a b : M) (k : CoeffIndex) :
    ContDiffOn ℝ ∞ (positiveCoefficientField A g q a b k) (chartCoefficientDomain (C := C) a b) := by
  cases k with
  | none => exact contDiffOn_positiveZerothCoefficient A g q R a b
  | some j => exact contDiffOn_positivePrincipalCoefficient A g q R a b j

theorem contDiffOn_negativeCoefficientField (R : SpinCFrameRegularity4 A g q)
    (a b : M) (k : CoeffIndex) :
    ContDiffOn ℝ ∞ (negativeCoefficientField A g q a b k) (chartCoefficientDomain (C := C) a b) := by
  cases k with
  | none => exact contDiffOn_negativeZerothCoefficient A g q R a b
  | some j => exact contDiffOn_negativePrincipalCoefficient A g q R a b j

/-- All positive coefficients use the same actual chosen cutoff associated
only with the compact set and the exact chart intersection domain. -/
def extendedPositiveCoefficient (a b : M) {K : Set EuStd}
    (hK : IsCompact K) (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b) (k : CoeffIndex) :
    EuStd → (positiveSpinors →L[ℝ] negativeSpinors) :=
  compactExtension hK (isOpen_chartCoefficientDomain a b) hKΩ (positiveCoefficientField A g q a b k)

/-- Negative coefficients use literally the same scalar cutoff as the positive
coefficients; no second support choice is made. -/
def extendedNegativeCoefficient (a b : M) {K : Set EuStd}
    (hK : IsCompact K) (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b) (k : CoeffIndex) :
    EuStd → (negativeSpinors →L[ℝ] positiveSpinors) :=
  compactExtension hK (isOpen_chartCoefficientDomain a b) hKΩ (negativeCoefficientField A g q a b k)

theorem extendedPositiveCoefficient_properties (R : SpinCFrameRegularity4 A g q)
    (a b : M) {K : Set EuStd} (hK : IsCompact K)
    (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b) (k : CoeffIndex) :
    ContDiff ℝ ∞ (extendedPositiveCoefficient A g q a b hK hKΩ k) ∧
      HasCompactSupport (extendedPositiveCoefficient A g q a b hK hKΩ k) ∧
      tsupport (extendedPositiveCoefficient A g q a b hK hKΩ k) ⊆ chartCoefficientDomain (C := C) a b :=
  ⟨contDiff_compactExtension hK _ hKΩ (contDiffOn_positiveCoefficientField A g q R a b k),
    hasCompactSupport_compactExtension hK _ hKΩ _, tsupport_compactExtension_subset hK _ hKΩ _⟩

theorem extendedNegativeCoefficient_properties (R : SpinCFrameRegularity4 A g q)
    (a b : M) {K : Set EuStd} (hK : IsCompact K)
    (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b) (k : CoeffIndex) :
    ContDiff ℝ ∞ (extendedNegativeCoefficient A g q a b hK hKΩ k) ∧
      HasCompactSupport (extendedNegativeCoefficient A g q a b hK hKΩ k) ∧
      tsupport (extendedNegativeCoefficient A g q a b hK hKΩ k) ⊆ chartCoefficientDomain (C := C) a b :=
  ⟨contDiff_compactExtension hK _ hKΩ (contDiffOn_negativeCoefficientField A g q R a b k),
    hasCompactSupport_compactExtension hK _ hKΩ _, tsupport_compactExtension_subset hK _ hKΩ _⟩

/-- All actual principal and zeroth coefficients, in both chiralities, agree
with their original fields and full first derivatives on one neighborhood of K. -/
theorem extendedCoefficients_agree_near (a b : M) {K : Set EuStd} (hK : IsCompact K)
    (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b) :
    ∀ᶠ x in 𝓝ˢ K, ∀ k : CoeffIndex,
      (extendedPositiveCoefficient A g q a b hK hKΩ k x = positiveCoefficientField A g q a b k x ∧
        fderiv ℝ (extendedPositiveCoefficient A g q a b hK hKΩ k) x =
          fderiv ℝ (positiveCoefficientField A g q a b k) x) ∧
      (extendedNegativeCoefficient A g q a b hK hKΩ k x = negativeCoefficientField A g q a b k x ∧
        fderiv ℝ (extendedNegativeCoefficient A g q a b hK hKΩ k) x =
          fderiv ℝ (negativeCoefficientField A g q a b k) x) := by
  filter_upwards [compactExtension_family_eventuallyEq hK (isOpen_chartCoefficientDomain a b) hKΩ
      (positiveCoefficientField A g q a b),
    compactExtension_family_eventuallyEq hK (isOpen_chartCoefficientDomain a b) hKΩ
      (negativeCoefficientField A g q a b)] with x hp hn
  exact fun k => ⟨hp k, hn k⟩

/-- A single derived global Lipschitz constant controls every extended
principal and zeroth coefficient, in both chiralities. -/
theorem exists_uniform_lipschitzWith_extendedCoefficients (R : SpinCFrameRegularity4 A g q)
    (a b : M) {K : Set EuStd} (hK : IsCompact K)
    (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b) :
    ∃ B : ℝ≥0, (∀ k, LipschitzWith B (extendedPositiveCoefficient A g q a b hK hKΩ k)) ∧
      (∀ k, LipschitzWith B (extendedNegativeCoefficient A g q a b hK hKΩ k)) := by
  obtain ⟨Bp,hp⟩ := exists_uniform_lipschitzWith_compactExtension hK
    (isOpen_chartCoefficientDomain a b) hKΩ (positiveCoefficientField A g q a b)
    (contDiffOn_positiveCoefficientField A g q R a b)
  obtain ⟨Bn,hn⟩ := exists_uniform_lipschitzWith_compactExtension hK
    (isOpen_chartCoefficientDomain a b) hKΩ (negativeCoefficientField A g q a b)
    (contDiffOn_negativeCoefficientField A g q R a b)
  exact ⟨max Bp Bn, (fun k => (hp k).weaken (le_max_left _ _)),
    fun k => (hn k).weaken (le_max_right _ _)⟩


set_option backward.isDefEq.respectTransparency false in
/-- The extended positive coefficients preserve the actual original Dirac
expression on a neighborhood of K, for every input function at once. -/
theorem extendedPositiveExpression_eq_chartExpression_near (a b : M) {K : Set EuStd}
    (hK : IsCompact K) (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b) :
    ∀ᶠ y in 𝓝ˢ K, ∀ ψ : EuStd → positiveSpinors,
      (∑ j, extendedPositiveCoefficient A g q a b hK hKΩ (some j) y
        (fderiv ℝ ψ y (EuclideanSpace.single j 1))) +
          extendedPositiveCoefficient A g q a b hK hKΩ none y (ψ y) =
      WeakChartTranspose4.positiveChartExpression A g q a b (ψ ∘
        toEuclidean)
          (toEuclidean.symm y) := by
  filter_upwards [extendedCoefficients_agree_near A g q a b hK hKΩ,
    (isOpen_chartCoefficientDomain a b).mem_nhdsSet.mpr hKΩ] with y he hy
  intro ψ
  rw [positiveChartExpression_eq_coefficients A g q a b ψ hy]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [(he (some j)).1.1]
    rfl
  · rw [(he none).1.1]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The extended negative coefficients preserve the actual original Dirac
expression on a neighborhood of K, for every input function at once. -/
theorem extendedNegativeExpression_eq_chartExpression_near (a b : M) {K : Set EuStd}
    (hK : IsCompact K) (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b) :
    ∀ᶠ y in 𝓝ˢ K, ∀ ψ : EuStd → negativeSpinors,
      (∑ j, extendedNegativeCoefficient A g q a b hK hKΩ (some j) y
        (fderiv ℝ ψ y (EuclideanSpace.single j 1))) +
          extendedNegativeCoefficient A g q a b hK hKΩ none y (ψ y) =
      WeakChartTranspose4.negativeChartExpression A g q a b (ψ ∘
        toEuclidean)
          (toEuclidean.symm y) := by
  filter_upwards [extendedCoefficients_agree_near A g q a b hK hKΩ,
    (isOpen_chartCoefficientDomain a b).mem_nhdsSet.mpr hKΩ] with y he hy
  intro ψ
  rw [negativeChartExpression_eq_coefficients A g q a b ψ hy]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [(he (some j)).2.1]
    rfl
  · rw [(he none).2.1]
    rfl

end IndexTheory.Index.Spin4.ChartCoefficientExtension4
