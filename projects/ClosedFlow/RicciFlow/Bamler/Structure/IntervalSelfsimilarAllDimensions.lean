/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.IntervalSelfsimilarEntropy
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.ZeroDimension
import RicciFlow.Bamler.Entropy.ZeroDimension
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TensorNormFinrankNeZero

/-! # Entropy and almost selfsimilarity in every dimension

The rank-zero branch uses the actual kernel potential and Nash anchor on
admitted strict time pairs. Both nonnegative extended errors vanish there.
Positive dimension retains the existing interval theorems and thresholds.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
private theorem tensorError_zero (hn : Module.finrank ℝ E = 0)
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) (T ε r : ℝ) (p : M) :
    selfsimilarTensorError g K T ε r p = 0 := by
  have hz (t : ℝ) (x : M) (A : Tensor0SSpace 2 I x) : normSq0S (g t) x 2 A = 0 := by
    by_contra h
    exact finrank_ne_zero_of_normSq0S_ne_zero (g t) x (by decide : 0 < 2) A h hn
  simp only [selfsimilarTensorError, hz, mul_zero, ENNReal.ofReal_zero, lintegral_zero]

omit [I.Boundaryless] in
private theorem scalarError_zero (hn : Module.finrank ℝ E = 0)
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b t T r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hat : a ≤ t) (htT : t < T) (hTb : T ≤ b)
    (ha : a ≤ T - r ^ 2) (hr : 0 < r) (p : M) :
    selfsimilarScalarError g K T r p t = 0 := by
  have hf : kernelPotential g K t T p = fun _ => 0 :=
    funext (kernelPotential_eq_zero_of_finrank_eq_zero hn hK hat htT hTb p)
  have hN := pointedNashEntropy_eq_zero_of_finrank_eq_zero_of_compactSpace hn hK ha
    (sub_lt_self T (sq_pos_of_pos hr)) hTb p
  have hb (x : M) :
      perelmanDifferentialBracket (g t) (T - t) (kernelPotential g K t T p) x = 0 := by
    rw [hf]
    simp only [perelmanDifferentialBracket, laplacian_const,
      normGradSqFun_eq_zero_of_finrank_eq_zero hn,
      metricScalarAt_eq_zero_of_finrank_eq_zero (g t) hn, hn, Nat.cast_zero,
      mul_zero, sub_zero, add_zero]
  simp only [selfsimilarScalarError, hb, hN, sub_self, abs_zero,
    ENNReal.ofReal_zero, lintegral_zero]

omit [I.Boundaryless] in
/-- Actual rank-zero almost selfsimilarity, with no Ricci equation required. -/
theorem isAlmostSelfsimilar_of_finrank_eq_zero_on_interval
    (hn : Module.finrank ℝ E = 0)
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    {T ε r : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (hslab : Icc (splittingStart T ε r) T ⊆ D.carrier) (p : M) :
    IsAlmostSelfsimilar S K T ε r p := by
  have ho := splitting_time_order (T := T) hε.1 hε.2 hr
  have hk := hK (splittingStart T ε r) T (ho.1.trans ho.2) hslab
  have hi : 1 ≤ ε⁻¹ := ((one_lt_inv₀ hε.1).mpr hε.2).le
  have ha : splittingStart T ε r ≤ T - r ^ 2 := by
    exact sub_le_sub_left
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hi (sq_nonneg r)) T
  refine ⟨hε.1, hε.2, hr, hslab, ?_, ?_, ?_⟩
  · rw [tensorError_zero hn]
    exact bot_le
  · intro t ht
    change selfsimilarScalarError S.base.metric K T r p t ≤ ENNReal.ofReal ε
    rw [scalarError_zero hn hk ht.1 (ht.2.trans_lt ho.2) le_rfl ha hr p]
    exact bot_le
  · intro t _ x
    rw [metricScalarAt_eq_zero_of_finrank_eq_zero (S.family.metric t) hn]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.1.le) (sq_nonneg r⁻¹)

/-- A small original Nash drop gives full almost selfsimilarity in every dimension. -/
theorem isAlmostSelfsimilar_of_nash_drop_on_interval_all_dimensions
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    {T δ ε r Y : ℝ} (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (hslab : Icc (splittingStart T δ r) T ⊆ D.carrier)
    (hsmall : δ ≤ nashSelfsimilarThreshold (Module.finrank ℝ E) Y ε) (p : M)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p)
    (hdrop : pointedNashEntropy S.base.metric K (T - δ * r ^ 2) T p - δ ≤
      pointedNashEntropy S.base.metric K (T - δ⁻¹ * r ^ 2) T p) :
    IsAlmostSelfsimilar S K T ε r p := by
  by_cases hn : Module.finrank ℝ E = 0
  · have hd : δ ≤ ε / ((Module.finrank ℝ E : ℝ) + 2) :=
      hsmall.trans (min_le_left _ _)
    rw [hn, Nat.cast_zero, zero_add] at hd
    have hδε : δ ≤ ε := by linarith only [hd, hε.1]
    have hs : splittingStart T δ r ≤ splittingStart T ε r :=
      sub_le_sub_left
        (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε) (sq_nonneg r)) T
    exact isAlmostSelfsimilar_of_finrank_eq_zero_on_interval hn S hK hε hr
      ((Icc_subset_Icc hs le_rfl).trans hslab) p
  · let : NeZero (Module.finrank ℝ E) := ⟨hn⟩
    exact isAlmostSelfsimilar_of_nash_drop_on_interval S hinterval hregular hflow hK
      hδ hε hr hslab hsmall p hanchor hdrop

/-- Almost selfsimilarity controls the original entropy on the complete inner band. -/
theorem IsAlmostSelfsimilar.pointedNashEntropy_oscillation_le_on_interval_all_dimensions
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    {T δ ε r Y : ℝ} {p : M} (h : IsAlmostSelfsimilar S K T δ r p)
    (hε : 0 < ε) (hsmall : δ ≤ selfsimilarEntropyThreshold Y ε)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p)
    {τ₀ τ₁ : ℝ} (hτ₀ : τ₀ ∈ Icc (ε * r ^ 2) (ε⁻¹ * r ^ 2))
    (hτ₁ : τ₁ ∈ Icc (ε * r ^ 2) (ε⁻¹ * r ^ 2)) :
    |pointedNashEntropy S.base.metric K (T - τ₀) T p -
      pointedNashEntropy S.base.metric K (T - τ₁) T p| ≤ ε := by
  by_cases hn : Module.finrank ℝ E = 0
  · have hr2 : 0 < r ^ 2 := sq_pos_of_pos h.radius_pos
    have haT : splittingStart T δ r < T :=
      sub_lt_self T (mul_pos (inv_pos.mpr h.epsilon_pos) hr2)
    have hk := hK (splittingStart T δ r) T haT h.time_domain
    have hδε : δ ≤ ε :=
      hsmall.trans ((min_le_right (1 / 2 : ℝ) _).trans (min_le_left _ _))
    have hz (τ : ℝ) (hτ : τ ∈ Icc (ε * r ^ 2) (ε⁻¹ * r ^ 2)) :
        pointedNashEntropy S.base.metric K (T - τ) T p = 0 := by
      have hp : 0 < τ := (mul_pos hε hr2).trans_le hτ.1
      have hu : τ ≤ δ⁻¹ * r ^ 2 := hτ.2.trans
        (mul_le_mul_of_nonneg_right (inv_anti₀ h.epsilon_pos hδε) hr2.le)
      exact pointedNashEntropy_eq_zero_of_finrank_eq_zero_of_compactSpace hn hk
        (by dsimp only [splittingStart]; linarith only [hu])
        (by linarith only [hp]) le_rfl p
    rw [hz τ₀ hτ₀, hz τ₁ hτ₁, sub_self, abs_zero]
    exact hε.le
  · let : NeZero (Module.finrank ℝ E) := ⟨hn⟩
    exact h.pointedNashEntropy_oscillation_le_on_interval hinterval hregular hflow hK
      hε hsmall hanchor hτ₀ hτ₁

end RicciFlow.Bamler.Structure
