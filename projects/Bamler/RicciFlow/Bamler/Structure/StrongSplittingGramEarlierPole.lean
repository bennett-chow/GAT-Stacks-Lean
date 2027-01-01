/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.LaterSelfsimilarIntegralTransfer
import RicciFlow.Bamler.Structure.StrongSplittingWeightedGramEnergy
import RicciFlow.Geometry.Operator.Gradient.PairingContinuity

/-! # Actual squared Gram error at an earlier pole

The remaining Gram term of Bamler III eq_bounds_wrt_x1t1. The original
strong coordinates and later selfsimilar pole produce the actual error.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual full squared Gram error under the earlier pole's measure
is integrable and small, with the exact interval length and original coordinates. -/
theorem IsStrongSplittingMap.gram_error_at_earlier_pole
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T U δ ε r Y D β θ w s d : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hss : IsAlmostSelfsimilar S K T δ r p)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (hflow : Ioo a T ⊆ J.regular)
    (hε : ε ∈ Ioc (0 : ℝ) (1 / 2)) (hβ : 0 < β) (hθ : θ ∈ Ioo (0 : ℝ) 1) (horder : U ≤ T)
    (hsmall : δ ≤ min (crossPoleTransferThreshold (Module.finrank ℝ E) (Y + 1) D β θ)
      (min (strongSplittingWeightedGramTolerance (Module.finrank ℝ E) ε) (ε / 2)))
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p)
    (hsep : |T - U| ≤ β⁻¹ * r ^ 2) (hw : w ∈ Icc (U - β⁻¹ * r ^ 2) U) (z : M)
    (hsd : s ≤ d) (hband : Icc s d ⊆ Icc (U - r ^ 2) (U - θ * r ^ 2))
    (hsource : Icc s d ⊆ Icc (splittingStart T ε r) (splittingEnd T ε r)) :
    let ho := splitting_time_order (T := T) hss.epsilon_pos hss.epsilon_lt_one hss.radius_pos
    letI : PreconnectedSpace M :=
      hK.preconnectedSpace ((ha.trans_lt (ho.1.trans ho.2)).trans_le hTb)
    let hδβ := (hsmall.trans (min_le_left _ _)).trans
      (crossPoleTransferThreshold_pos_le (Module.finrank ℝ E) (Y + 1) D hβ hθ.1).2.1
    let hw' := distanceExpansion_initial_time_valid hβ hss.epsilon_pos hδβ ha hsep
      (by simpa only [min_eq_right horder] using hw)
    (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.1 hTb p)
      (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.2 (horder.trans hTb) z)).toReal
        ≤ D * r →
    let g := S.base.metric
    let G := fun t => ∫ x, (∑ i : Fin k, ∑ j : Fin k,
      |(g t).inner x (gradientFun (g t) (y i t) x)
        (gradientFun (g t) (y j t) x) - (if i = j then 1 else 0)| ^ 2)
        ∂conjugateKernelMeasure g K U z t
    IntegrableOn G (Icc s d) ∧ (∫ t in s..d, G t) ≤
      crossPoleTransferBound (Module.finrank ℝ E) (Y + 1) D β θ *
        (k : ℝ) ^ 2 * ε * (d - s) := by
  classical
  dsimp only
  intro hW
  let g := S.base.metric
  let n := Module.finrank ℝ E
  let α := crossPoleTransferExponent n
  let F := fun t x => ∑ i : Fin k, ∑ j : Fin k,
    |(g t).inner x (gradientFun (g t) (y i t) x)
      (gradientFun (g t) (y j t) x) - (if i = j then 1 else 0)| ^ 2
  have htr := hsmall.trans (min_le_left _ _)
  have hgram := hsmall.trans (min_le_right _ _)
  have hδ := hss.epsilon_pos
  have hε1 : ε < 1 := hε.2.trans_lt (by norm_num)
  have hδε : δ ≤ ε := by
    have hh := hgram.trans (min_le_right _ _)
    linarith only [hh, hε.1]
  have hstart : splittingStart T δ r ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε) (sq_nonneg r)) T
  have hend : splittingEnd T ε r ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T
  have hsub := hsource.trans (Icc_subset_Icc hstart hend)
  have ho := splitting_time_order (T := T) hε.1 hε1 hss.radius_pos
  have htime : Icc s d ⊆ Icc a T := fun t ht =>
    ⟨ha.trans (hsub ht).1, (hsource ht).2.trans ho.2.le⟩
  have hys (i : Fin k) := (hy.smooth i).mono (prod_mono hsub Subset.rfl)
  have hm := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hF : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ) :=
    continuousOn_finsetSum Finset.univ (fun i _ =>
      continuousOn_finsetSum Finset.univ (fun j _ =>
        ((gradient_pairing_continuousOn_family g hm (y i) (y j) (hys i) (hys j)).sub
          continuousOn_const).abs.pow 2))
  have hF0 (t : ℝ) (x : M) : 0 ≤ F t x := Finset.sum_nonneg (fun i _ =>
    Finset.sum_nonneg (fun j _ => sq_nonneg _))
  have htransfer := hss.conjugate_integral_at_earlier_pole_le_weighted hS hK hg ha hTb hflow
    hβ hθ horder htr hanchor hsep hw z hsd hband F hF (fun t _ x => hF0 t x) hW
  have hα : α ∈ Icc (0 : ℝ) (1 / 4) := by
    refine ⟨(crossPoleTransferExponent_spec n).1.1.le, ?_⟩
    dsimp only [α, crossPoleTransferExponent]
    exact one_div_le_one_div_of_le (by norm_num)
      (by have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n; linarith only [hn])
  have hflow' : Ioo (splittingStart T δ r) T ⊆ J.regular :=
    fun t ht => hflow ⟨ha.trans_lt ht.1, ht.2⟩
  have hsourceBound := hy.gram_sum_sq_exp_integrable_and_le hS hK hg ha hTb hflow'
    hss.time_domain hδ hε hss.radius_pos hgram hα hsd hsource
  have hbound : (∫ t in s..d, ∫ x,
      Real.exp (α * kernelPotential g K t T p x) * F t x
        ∂conjugateKernelMeasure g K T p t) ≤ (k : ℝ) ^ 2 * ε * (d - s) := by
    simpa only [mul_comm] using hsourceBound.2
  refine ⟨htransfer.1, htransfer.2.2.trans ?_⟩
  have hh := mul_le_mul_of_nonneg_left hbound
    (crossPoleTransferBound_pos n (Y + 1) D β θ).le
  simpa only [mul_assoc] using hh

end RicciFlow.Bamler.Structure
