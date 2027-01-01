/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SelfsimilarInnerSlab
import RicciFlow.Bamler.Structure.StrongSplittingSecondMoment
import RicciFlow.Bamler.Entropy.KernelPotentialGradientEnergy
import RicciFlow.Analysis.Heat.Evolving.KernelConnected

/-! # Uniform analytic inputs to the section 14 entropy-rigidity lemma

Bamler III, arXiv:2009.03243v2, `eq_nab_f_bound_lemma_W`,
`eq_z_squared_int`, `eq_f_lower_mA`, and the sign of the actual Nash anchor.
The radius is one, as in the proof of `Prop_eps_regularity_np2`.
These bounds hold at every time with backward parameter in the closed [1,2].
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

/-- One common bound, fixed before choosing the flow, kernel or coordinates. -/
def entropyRigidityInputBound (n : ℕ) (Y : ℝ) : ℝ :=
  max 5 (max ((n : ℝ) / 2 + 1) (weightedPotentialLowerConstant n (Y + 1)))

/-- Positivity and the three quantities dominated by the common bound. -/
theorem entropyRigidityInputBound_spec (n : ℕ) (Y : ℝ) :
    0 < entropyRigidityInputBound n Y ∧ 5 ≤ entropyRigidityInputBound n Y ∧
      (n : ℝ) / 2 + 1 ≤ entropyRigidityInputBound n Y ∧
      weightedPotentialLowerConstant n (Y + 1) ≤ entropyRigidityInputBound n Y := by
  have h5 : (5 : ℝ) ≤ entropyRigidityInputBound n Y := le_max_left _ _
  exact ⟨lt_of_lt_of_le (by norm_num) h5, h5,
    (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The primary strong-splitting and selfsimilar data give all three uniform
`A` bounds and the nonpositive Nash anchor needed at the chosen good time.
Any number of coordinates, including none, is allowed. Staticity is not needed. -/
theorem IsStrongSplittingMap.entropy_rigidity_bounds_on_unit_band
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ Y : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ 1 p y)
    (hss : IsAlmostSelfsimilar S K T δ 1 p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ 1) (hTb : T ≤ b) (hflow : Ioo a T ⊆ J.regular)
    (hδcap : δ ≤ 1 / 8)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - 1) T p) :
    let g := S.base.metric
    let A := entropyRigidityInputBound (Module.finrank ℝ E) Y
    pointedNashEntropy g K (T - 1) T p ≤ 0 ∧
      ∀ τ ∈ Icc (1 : ℝ) 2,
        (∫ x, normGradSqFun (g (T - τ)) (kernelPotential g K (T - τ) T p) x
          ∂conjugateKernelMeasure g K T p (T - τ)) ≤ A ∧
        (∀ i, (∫ x, y i (T - τ) x ^ 2 ∂conjugateKernelMeasure g K T p (T - τ)) ≤ A) ∧
        ∀ x, -A ≤ kernelPotential g K (T - τ) T p x := by
  have hδ := hss.epsilon_pos
  have ho := splitting_time_order (T := T) hδ hss.epsilon_lt_one
    (by norm_num : (0 : ℝ) < 1)
  have hsT := ho.1.trans ho.2
  have hinv : (8 : ℝ) ≤ δ⁻¹ := by
    have hh := inv_anti₀ hδ hδcap
    norm_num at hh
    exact hh
  have hflow' : Ioo (splittingStart T δ 1) T ⊆ J.regular :=
    fun t ht => hflow ⟨ha.trans_lt ht.1, ht.2⟩
  have hK' := hK.restrict hg ha hsT hTb
  have hg' := hg.mono ha hTb
  have hcarrier := (Icc_subset_Icc_right ho.2.le).trans hss.time_domain
  have hA := entropyRigidityInputBound_spec (Module.finrank ℝ E) Y
  let : PreconnectedSpace M := hK.preconnectedSpace ((ha.trans_lt hsT).trans_le hTb)
  let : ConnectedSpace M := { toNonempty := ⟨p⟩ }
  refine ⟨pointedNashEntropy_nonpos S hS hK' hg' le_rfl hflow' hss.time_domain
    ⟨by norm_num, ?_⟩ p, ?_⟩
  · dsimp [splittingStart]
    nlinarith only [hinv]
  intro τ hτ
  have hτ0 : 0 < τ := lt_of_lt_of_le (by norm_num) hτ.1
  have htT : T - τ < T := sub_lt_self _ hτ0
  have ht : T - τ ∈ Icc (splittingStart T δ 1) (splittingEnd T δ 1) := by
    dsimp [splittingStart, splittingEnd]
    constructor <;> nlinarith only [hτ.1, hτ.2, hinv, hδcap]
  have hthalf : T - τ ∈ Icc (splittingStart T (1 / 2) 1) (splittingEnd T (1 / 2) 1) := by
    norm_num [splittingStart, splittingEnd]
    constructor <;> linarith only [hτ.1, hτ.2]
  refine ⟨?_, ?_, ?_⟩
  · have hh := kernelPotential_gradient_energy_le S hS hK' hg' ht.1 htT le_rfl
      hflow' hss.time_domain p (hss.scalar_lower (T - τ) ht)
    simp only [sub_sub_cancel, inv_one, one_pow, mul_one, sub_neg_eq_add] at hh
    have hdiv : (Module.finrank ℝ E : ℝ) / (2 * τ) ≤ (Module.finrank ℝ E : ℝ) / 2 :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num)
        (by linarith only [hτ.1])
    exact (hh.trans (by linarith only [hdiv, hδcap])).trans hA.2.2.1
  · intro i
    have hh := hy.second_moment_error_le_on_epsilon_band hS hK hg ha hTb hflow' hcarrier
      hδ (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num) (by linarith only [hδcap])
      (by norm_num : (0 : ℝ) < 1) hthalf i
    simp only [one_pow, mul_one, sub_sub_cancel] at hh
    exact (show (∫ x, y i (T - τ) x ^ 2
        ∂conjugateKernelMeasure S.base.metric K T p (T - τ)) ≤ 5 from
      by linarith only [(abs_le.mp hh).2, hτ.2, hδcap]).trans hA.2.1
  · intro x
    have hh := hss.kernelPotential_ge hS hK' hg' le_rfl le_rfl hflow' hss.time_domain
      (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num) (by linarith only [hδcap])
      (by simpa only [SolutionOn.family_metric, one_pow] using hanchor) hthalf x
    exact (neg_le_neg hA.2.2.2).trans hh

end RicciFlow.Bamler.Structure
