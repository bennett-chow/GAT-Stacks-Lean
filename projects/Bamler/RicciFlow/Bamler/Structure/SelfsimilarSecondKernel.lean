/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostSelfsimilar
import RicciFlow.Bamler.Entropy.KernelUpperFromLowerData

/-! # A second-pole kernel bound on a selfsimilar target interval -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.HeatKernelBootstrap
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On a target-band subinterval, first-pole selfsimilarity controls the
second kernel from its initial Nash entropy and terminal-gap budgets.
The coefficient depends only on dimension and the displayed budgets;
the radius enters through the dimensional factor. -/
theorem IsAlmostSelfsimilar.second_kernel_le_on_interval
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T T₁ δ ε r Y η L u v : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ r) (h₁b : T₁ ≤ b) (hδε : δ ≤ ε)
    (huv : u ≤ v) (hsub : Icc u v ⊆ Icc (splittingStart T ε r) (splittingEnd T ε r))
    (hη : 0 < η) (hgap : η * r ^ 2 ≤ T₁ - v) (hL : T₁ - u ≤ L * r ^ 2)
    (q : M) (hN : -Y ≤ pointedNashEntropy S.base.metric K u T₁ q) :
    ∀ t ∈ Icc u v, ∀ x, K q T₁ x t ≤ kernelBound (Module.finrank ℝ E) L /
      (η * r ^ 2) ^ ((Module.finrank ℝ E : ℝ) / 2) * Real.exp Y := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos h.radius_pos
  have hm : 0 < η * r ^ 2 := mul_pos hη hr2
  have hvT : v < T₁ := by linarith only [hm, hgap]
  have hL0 : 0 ≤ L := by
    have hh : 0 < L * r ^ 2 := (sub_pos.mpr (huv.trans_lt hvT)).trans_le hL
    exact (pos_of_mul_pos_left hh hr2.le).le
  have hstart : splittingStart T δ r ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ h.epsilon_pos hδε) hr2.le) T
  have hend : splittingEnd T ε r ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε hr2.le) T
  have htime (t : ℝ) (ht : t ∈ Icc u v) :
      t ∈ Icc (splittingStart T δ r) (splittingEnd T δ r) :=
    (Icc_subset_Icc hstart hend) (hsub ht)
  have hau : a ≤ u := ha.trans (htime u ⟨le_rfl, huv⟩).1
  have hR (t : ℝ) (ht : t ∈ Icc u v) (x : M) :
      -δ * r⁻¹ ^ 2 ≤ metricScalarAt (S.base.metric t) x := h.scalar_lower t (htime t ht) x
  have hdeficit (t : ℝ) (ht : t ∈ Icc u v) : -(-δ * r⁻¹ ^ 2) * (T₁ - t) ≤ L := by
    have htimegap : T₁ - t ≤ L * r ^ 2 := (sub_le_sub_left ht.1 T₁).trans hL
    have hmul := mul_le_mul_of_nonneg_left htimegap
      (mul_nonneg h.epsilon_pos.le (sq_nonneg r⁻¹))
    have heq : δ * r⁻¹ ^ 2 * (L * r ^ 2) = δ * L := by field_simp [h.radius_pos.ne']
    rw [heq] at hmul
    have hh := mul_le_mul_of_nonneg_right h.epsilon_lt_one.le hL0
    simp only [one_mul] at hh
    simpa only [neg_mul, neg_neg] using hmul.trans hh
  exact kernel_le_on_interval_of_entropy_lower S hS hK hg hflow hcarrier hau hvT h₁b
    (Nat.pos_of_ne_zero (NeZero.ne _)) hR hL0 hdeficit hm hgap q hN

end RicciFlow.Bamler.Structure
