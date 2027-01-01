/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.TwoPoleAlmostStaticScale
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel
import RicciFlow.Analysis.Heat.Evolving.KernelConnected
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TensorNormFinrankNeZero
import DifferentialGeometry.Geometry.Curvature.Bounds.ScalarNorm

/-! # Original-interval two-pole normalized staticity in every dimension

The actual pole bands produce the required slab on the original carrier.
Positive dimension uses the arbitrary-scale theorem; rank zero uses vanishing
of the actual curvature tensors, without a kernel or flow premise for that fact.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

/-- Every admitted positive-radius band on a rank-zero smooth model is
scale-normalized almost static, for its actual metric and any literal density. -/
theorem isScaleNormalizedAlmostStatic_of_finrank_eq_zero
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] (hn : Module.finrank ℝ E = 0)
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J)
    (K : KernelFunction M) {T ε r : ℝ} (p : M)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (hslab : Icc (splittingStart T ε r) T ⊆ J.carrier) :
    IsScaleNormalizedAlmostStatic S K T ε r p := by
  have hz (t : ℝ) (x : M) (A : Tensor0SSpace 2 I x) :
      normSq0S (S.base.metric t) x 2 A = 0 := by
    by_contra hne
    exact finrank_ne_zero_of_normSq0S_ne_zero (S.base.metric t) x (by decide : 0 < 2)
      A hne hn
  refine ⟨hε.1, hε.2, hr, hslab, ?_, ?_, ?_⟩
  · simp only [staticRicciEnergy, hz, ENNReal.ofReal_zero, lintegral_zero, mul_zero]
    exact bot_le
  · intro t _
    simp only [metricScalarAt_eq_zero_of_finrank_eq_zero (S.base.metric t) hn,
      integral_zero, mul_zero]
    exact hε.1.le
  · intro t _ x
    rw [metricScalarAt_eq_zero_of_finrank_eq_zero (S.base.metric t) hn]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.1.le) (sq_nonneg r⁻¹)

/-- On the original order-connected time carrier, actual pole admission and
kernel geometry derive the complete analytic slab. The same numerical threshold
and normalized first-pole conclusion hold in every natural dimension. -/
theorem IsAlmostSelfsimilar.isScaleNormalizedAlmostStatic_of_two_poles_on_interval
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M]
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    (hinterval : OrdConnected J.carrier) (hregular : interior J.carrier ⊆ J.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric J.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric J.carrier K)
    {T U δ ε r Y D β w : ℝ} {p q : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hsecond : IsAlmostSelfsimilar S K U δ r q)
    (hβ : 0 < β) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hsep : β * r ^ 2 ≤ U - T) (hgap : U - T ≤ β⁻¹ * r ^ 2)
    (hsmall : δ ≤ twoPoleAlmostStaticThreshold (Module.finrank ℝ E) Y D β ε)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p)
    (hw : w ∈ Icc (T - β⁻¹ * r ^ 2) T) :
    let horder : T ≤ U :=
      sub_nonneg.mp ((mul_nonneg hβ.le (sq_nonneg r)).trans hsep)
    let haT : splittingStart T δ r < T :=
      sub_lt_self T (mul_pos (inv_pos.mpr h.epsilon_pos) (sq_pos_of_pos h.radius_pos))
    let haU : splittingStart U δ r < U :=
      sub_lt_self U (mul_pos (inv_pos.mpr hsecond.epsilon_pos)
        (sq_pos_of_pos hsecond.radius_pos))
    let hslab : Icc (splittingStart T δ r) U ⊆ J.carrier :=
      hinterval.out (h.time_domain ⟨le_rfl, haT.le⟩)
        (hsecond.time_domain ⟨haU.le, le_rfl⟩)
    let hKslab := hK (splittingStart T δ r) U (haT.trans_le horder) hslab
    letI : PreconnectedSpace M := hKslab.preconnectedSpace (haT.trans_le horder)
    let hδβ := (hsmall.trans
      (twoPoleAlmostStaticThreshold_le (Module.finrank ℝ E) Y D β ε).1).trans
        (initialCrossPotentialThreshold_pos_le (Module.finrank ℝ E) Y D hβ).2
    let hw' := distanceExpansion_initial_time_valid hβ h.epsilon_pos hδβ
      (le_refl (splittingStart T δ r))
      (by
        rw [abs_of_nonpos (sub_nonpos.mpr horder)]
        linarith only [hgap])
      (by simpa only [min_eq_left horder] using hw)
    (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hKslab hw'.1 hw'.2.1 horder p)
      (conjugateKernelProbability S.base.metric K hKslab hw'.1 hw'.2.2 le_rfl q)).toReal ≤ D * r →
    IsScaleNormalizedAlmostStatic S K T ε r p := by
  dsimp only
  intro hD
  by_cases hn : Module.finrank ℝ E = 0
  · have hδε : δ ≤ ε :=
      (hsmall.trans
        (twoPoleAlmostStaticThreshold_le (Module.finrank ℝ E) Y D β ε).2.2.1).trans
          (almostStaticGoodTimeThreshold_pos_le (Module.finrank ℝ E) Y
            (almostStaticScalarCoefficient (Module.finrank ℝ E) Y D β) hε.1).2
    have hstart : splittingStart T δ r ≤ splittingStart T ε r :=
      sub_le_sub_left
        (mul_le_mul_of_nonneg_right (inv_anti₀ h.epsilon_pos hδε) (sq_nonneg r)) T
    exact isScaleNormalizedAlmostStatic_of_finrank_eq_zero hn S K p hε h.radius_pos
      ((Icc_subset_Icc hstart le_rfl).trans h.time_domain)
  · let : NeZero (Module.finrank ℝ E) := ⟨hn⟩
    have horder : T ≤ U :=
      sub_nonneg.mp ((mul_nonneg hβ.le (sq_nonneg r)).trans hsep)
    have haT : splittingStart T δ r < T :=
      sub_lt_self T (mul_pos (inv_pos.mpr h.epsilon_pos) (sq_pos_of_pos h.radius_pos))
    have haU : splittingStart U δ r < U :=
      sub_lt_self U (mul_pos (inv_pos.mpr hsecond.epsilon_pos)
        (sq_pos_of_pos hsecond.radius_pos))
    have hslab : Icc (splittingStart T δ r) U ⊆ J.carrier :=
      hinterval.out (h.time_domain ⟨le_rfl, haT.le⟩)
        (hsecond.time_domain ⟨haU.le, le_rfl⟩)
    have hab := haT.trans_le horder
    have hKs := hK (splittingStart T δ r) U hab hslab
    have hS : IsSolutionOn S := hflow.isSolutionOn_of_ordConnected hinterval hab hslab
    have hg : MetricFamilyLocallySmoothOn S.base.metric (splittingStart T δ r) U :=
      metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hslab
    have hreg : Ioo (splittingStart T δ r) U ⊆ J.regular :=
      ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hslab)).trans hregular
    let : PreconnectedSpace M := hKs.preconnectedSpace hab
    let : ConnectedSpace M := ⟨⟨p⟩⟩
    exact h.isScaleNormalizedAlmostStatic_of_two_poles hsecond hS hKs hg hreg hslab
      le_rfl horder le_rfl hβ hε hsep hgap hsmall hanchor hw hD

end RicciFlow.Bamler.Structure
