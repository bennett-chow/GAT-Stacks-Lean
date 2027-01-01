/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SelfsimilarEntropy
import RicciFlow.Bamler.Structure.Splitting
import RicciFlow.Geometry.Operator.IntrinsicHessian

/-!
# Almost selfsimilar points and entropy oscillation

Bamler III, arXiv:2009.03243v2, `Def_almost_self_similar` and the converse
direction of `Prop_NN_almost_constant_selfsimilar`. Both error integrals are
nonnegative extended integrals: divergence cannot satisfy a finite bound.
The Hessian is the canonical intrinsic tensor already identified with the
smooth section used in Perelman's dissipation formula.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

/-- An explicit smallness threshold for the entropy consequence of almost
selfsimilarity. It depends only on the entropy lower bound and target error. -/
def selfsimilarEntropyThreshold (Y ε : ℝ) : ℝ :=
  min (1 / 2) (min ε (ε / (2 * (1 + max Y 0 / ε))))

/-- Every positive target error has a positive threshold. -/
theorem selfsimilarEntropyThreshold_pos (Y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < selfsimilarEntropyThreshold Y ε := by
  unfold selfsimilarEntropyThreshold
  have hq : 0 ≤ max Y 0 / ε := div_nonneg (le_max_right _ _) hε.le
  positivity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The source's integrated shrinking-soliton tensor error in physical time. -/
def selfsimilarTensorError (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (T ε r : ℝ) (p : M) : ℝ≥0∞ :=
  ∫⁻ t in Icc (splittingStart T ε r) (splittingEnd T ε r),
    ∫⁻ x, ENNReal.ofReal ((T - t) * normSq0S (g t) x 2
      (metricRicciAt (g t) x + hessTensorAt (g t) (kernelPotential g K t T p) x -
        (1 / (2 * (T - t))) • metricTensor0S (g t) x))
      ∂conjugateKernelMeasure g K T p t

/-- The scalar defect anchored at the actual Nash entropy at scale `r²`. -/
def selfsimilarScalarError (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (T r : ℝ) (p : M) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal |perelmanDifferentialBracket (g t) (T - t)
    (kernelPotential g K t T p) x - pointedNashEntropy g K (T - r ^ 2) T p|
    ∂conjugateKernelMeasure g K T p t

/-- Almost selfsimilarity includes the parameter range, full time domain,
integrated tensor error, scalar L1 error and pointwise scalar lower bound.
Applications supply `IsSolutionOn` and `IsEvolvingHeatKernel` for these same
objects; no independent potential or entropy anchor is chosen. -/
structure IsAlmostSelfsimilar {J : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) J) (K : KernelFunction M)
    (T ε r : ℝ) (p : M) : Prop where
  epsilon_pos : 0 < ε
  epsilon_lt_one : ε < 1
  radius_pos : 0 < r
  time_domain : Icc (splittingStart T ε r) T ⊆ J.carrier
  tensor_error : selfsimilarTensorError S.family.metric K T ε r p ≤ ENNReal.ofReal ε
  scalar_error : ∀ t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r),
    selfsimilarScalarError S.family.metric K T r p t ≤ ENNReal.ofReal ε
  scalar_lower : ∀ t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r), ∀ x,
    -ε * r⁻¹ ^ 2 ≤ metricScalarAt (S.family.metric t) x

omit [I.Boundaryless] in
/-- Increasing the error parameter shrinks the band and preserves almost
selfsimilarity, with the same kernel, radius and entropy anchor. -/
theorem IsAlmostSelfsimilar.mono
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {T δ ε r : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hδε : δ ≤ ε) (hε : ε < 1) :
    IsAlmostSelfsimilar S K T ε r p := by
  have hstart : splittingStart T δ r ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ h.epsilon_pos hδε)
      (sq_nonneg r)) T
  have hend : splittingEnd T ε r ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T
  have hband := Icc_subset_Icc hstart hend
  refine ⟨h.epsilon_pos.trans_le hδε, hε, h.radius_pos,
    (Icc_subset_Icc hstart le_rfl).trans h.time_domain, ?_, ?_, ?_⟩
  · exact (lintegral_mono_set hband).trans (h.tensor_error.trans (ENNReal.ofReal_le_ofReal hδε))
  · intro t ht
    exact (h.scalar_error t (hband ht)).trans (ENNReal.ofReal_le_ofReal hδε)
  · intro t ht x
    exact (mul_le_mul_of_nonneg_right (neg_le_neg hδε) (sq_nonneg r⁻¹)).trans
      (h.scalar_lower t (hband ht) x)

/-- On an actual kernel slice, the nonnegative scalar error is precisely the
ordinary scalar L1 integral from the paper. -/
theorem selfsimilarScalarError_eq_ofReal_integral
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b t T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hat : a ≤ t) (htT : t < T) (hTb : T ≤ b)
    (r : ℝ) (p : M) :
    selfsimilarScalarError g K T r p t = ENNReal.ofReal
      (∫ x, |perelmanDifferentialBracket (g t) (T - t) (kernelPotential g K t T p) x -
        pointedNashEntropy g K (T - r ^ 2) T p| ∂conjugateKernelMeasure g K T p t) := by
  let := hK.isProbabilityMeasure_conjugate hat htT.le hTb p
  have hc : Continuous (fun x ↦ |perelmanDifferentialBracket (g t) (T - t)
      (kernelPotential g K t T p) x - pointedNashEntropy g K (T - r ^ 2) T p|) :=
    ((perelmanDifferentialBracket_contMDiff (g t) (T - t)
      (kernelPotential_contMDiff hK hat htT hTb p)).continuous.sub continuous_const).abs
  exact (ofReal_integral_eq_lintegral_ofReal
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)).symm

variable [NeZero (Module.finrank ℝ E)]

/-- Quantitative converse: almost selfsimilarity forces Nash entropy to vary
by at most `2 δ (1 + Y / ε)` on the requested inner scale band. -/
theorem IsAlmostSelfsimilar.pointedNashEntropy_oscillation_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r Y : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hδε : δ ≤ ε) (hY : 0 ≤ Y)
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p)
    {τ₀ τ₁ : ℝ} (hτ₀ : τ₀ ∈ Icc (ε * r ^ 2) (ε⁻¹ * r ^ 2))
    (hτ₁ : τ₁ ∈ Icc (ε * r ^ 2) (ε⁻¹ * r ^ 2)) :
    |pointedNashEntropy S.family.metric K (T - τ₀) T p -
      pointedNashEntropy S.family.metric K (T - τ₁) T p| ≤ 2 * δ * (1 + Y / ε) := by
  have hε : 0 < ε := h.epsilon_pos.trans_le hδε
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos h.radius_pos
  have hi : ε⁻¹ * r ^ 2 ≤ δ⁻¹ * r ^ 2 :=
    mul_le_mul_of_nonneg_right (inv_anti₀ h.epsilon_pos hδε) hr2.le
  have hΛ : δ⁻¹ * r ^ 2 ≤ T - a := by
    change a ≤ T - δ⁻¹ * r ^ 2 at ha
    linarith only [ha]
  have hdef (v : ℝ) (hv : v ∈ Icc (δ * r ^ 2) (δ⁻¹ * r ^ 2)) :
      (∫ x, |perelmanDifferentialBracket (S.family.metric (T - v)) v
        (kernelPotential S.family.metric K (T - v) T p) x -
        pointedNashEntropy S.family.metric K (T - r ^ 2) T p|
        ∂conjugateKernelMeasure S.family.metric K T p (T - v)) ≤ δ := by
    have ht : T - v ∈ Icc (splittingStart T δ r) (splittingEnd T δ r) := by
      dsimp [splittingStart, splittingEnd]
      constructor <;> linarith only [hv.1, hv.2]
    have hb := h.scalar_error (T - v) ht
    rw [selfsimilarScalarError_eq_ofReal_integral hK (ha.trans ht.1)
      (show T - v < T by nlinarith only [hv.1, mul_pos h.epsilon_pos hr2]) hTb r p] at hb
    simp only [sub_sub_cancel] at hb
    exact (ENNReal.ofReal_le_ofReal_iff h.epsilon_pos.le).mp hb
  have hb := pointedNashEntropy_oscillation_le_of_integral_defect S hS hK hg hTb
    hflow hcarrier (mul_pos h.epsilon_pos hr2)
    (mul_le_mul_of_nonneg_right hδε hr2.le) hΛ p hY h.epsilon_pos.le hanchor hdef
    ⟨hτ₀.1, hτ₀.2.trans hi⟩ ⟨hτ₁.1, hτ₁.2.trans hi⟩
  convert hb using 1
  field_simp [h.radius_pos.ne', hε.ne']

/-- The converse conclusion of `Prop_NN_almost_constant_selfsimilar`, with
an explicit dimension-independent threshold and the actual source anchor. -/
theorem IsAlmostSelfsimilar.pointedNashEntropy_oscillation_le_of_le_threshold
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r Y : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : 0 < ε) (hδ : δ ≤ selfsimilarEntropyThreshold Y ε)
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p)
    {τ₀ τ₁ : ℝ} (hτ₀ : τ₀ ∈ Icc (ε * r ^ 2) (ε⁻¹ * r ^ 2))
    (hτ₁ : τ₁ ∈ Icc (ε * r ^ 2) (ε⁻¹ * r ^ 2)) :
    |pointedNashEntropy S.family.metric K (T - τ₀) T p -
      pointedNashEntropy S.family.metric K (T - τ₁) T p| ≤ ε := by
  have hb := le_trans hδ (min_le_right (1 / 2 : ℝ) _)
  have hδε : δ ≤ ε := hb.trans (min_le_left _ _)
  have hc : 0 < 2 * (1 + max Y 0 / ε) := by
    have hq : 0 ≤ max Y 0 / ε := div_nonneg (le_max_right _ _) hε.le
    positivity
  have hbound := (le_div_iff₀ hc).mp (hb.trans (min_le_right _ _))
  have hanchor' : -max Y 0 ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p :=
    (neg_le_neg (le_max_left Y 0)).trans hanchor
  have hh := h.pointedNashEntropy_oscillation_le hS hK hg ha hTb hflow hcarrier
    hδε (le_max_right Y 0) hanchor' hτ₀ hτ₁
  exact hh.trans (by nlinarith only [hbound])

end RicciFlow.Bamler.Structure
