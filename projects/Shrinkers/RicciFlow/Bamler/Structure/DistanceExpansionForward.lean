/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.DistanceExpansionShortStep
import RicciFlow.Bamler.Structure.DistanceExpansionIterationConstants
import RicciFlow.Analysis.Inequalities.EqualSubdivision

/-! # Finite iteration of the short-step distance estimate -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff NNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Forward distance expansion across the entire common time band. The
same selfsimilarity parameter works for every step because its threshold
is the minimum evaluated at all recursively updated transport budgets. -/
theorem IsAlmostSelfsimilar.wassersteinOne_le_forward
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T T₁ δ r Y D β w v : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (h₁b : T₁ ≤ b)
    (hβ : β ∈ Ioc (0 : ℝ) 1)
    (hsmall : δ ≤ distanceExpansionThreshold (Module.finrank ℝ E) Y D β)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p)
    (hsep : |T - T₁| ≤ β⁻¹ * r ^ 2)
    (hw : w ∈ Icc (min T T₁ - β⁻¹ * r ^ 2) (min T T₁ - β * r ^ 2))
    (hv : v ∈ Icc (min T T₁ - β⁻¹ * r ^ 2) (min T T₁ - β * r ^ 2))
    (hwv : w ≤ v)
    (haw : a ≤ w) (hav : a ≤ v) (hw₀ : w ≤ T) (hw₁ : w ≤ T₁)
    (hv₀ : v < T) (hv₁ : v < T₁) (q : M)
    (hD : (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hK haw hw₀ hTb p)
      (conjugateKernelProbability S.base.metric K hK haw hw₁ h₁b q)).toReal ≤ D * r) :
    (riemannianWassersteinOne (S.base.metric v)
      (conjugateKernelProbability S.base.metric K hK hav hv₀.le hTb p)
      (conjugateKernelProbability S.base.metric K hK hav hv₁.le h₁b q)).toReal ≤
      distanceExpansionBound (Module.finrank ℝ E) Y D β * r := by
  let n := Module.finrank ℝ E
  let N := distanceExpansionStepCount β
  let t := Real.equalSubdivision w v N
  have hN : 0 < N := distanceExpansionStepCount_pos β
  have htime (k : ℕ) (hk : k ≤ N) : t k ∈ Icc w v :=
    Real.equalSubdivision_mem_Icc hwv hN hk
  have hband (k : ℕ) (hk : k ≤ N) :
      t k ∈ Icc (min T T₁ - β⁻¹ * r ^ 2) (min T T₁ - β * r ^ 2) :=
    ⟨hw.1.trans (htime k hk).1, (htime k hk).2.trans hv.2⟩
  have hat (k : ℕ) (hk : k ≤ N) : a ≤ t k := haw.trans (htime k hk).1
  have ht₀ (k : ℕ) (hk : k ≤ N) : t k < T := (htime k hk).2.trans_lt hv₀
  have ht₁ (k : ℕ) (hk : k ≤ N) : t k < T₁ := (htime k hk).2.trans_lt hv₁
  have hgap : v - w ≤ β⁻¹ * r ^ 2 := by
    have hpos := mul_nonneg hβ.1.le (sq_nonneg r)
    linarith only [hw.1, hv.2, hpos]
  have hiter : ∀ k (hk : k ≤ N),
      (riemannianWassersteinOne (S.base.metric (t k))
        (conjugateKernelProbability S.base.metric K hK (hat k hk) (ht₀ k hk).le hTb p)
        (conjugateKernelProbability S.base.metric K hK (hat k hk) (ht₁ k hk).le h₁b q)).toReal ≤
        distanceExpansionIteratedBound n Y D β k * r := by
    intro k
    induction k with
    | zero =>
        intro hk
        have hbase : D * r ≤ max 1 |D| * r :=
          mul_le_mul_of_nonneg_right ((le_abs_self D).trans (le_max_right _ _)) h.radius_pos.le
        simpa only [t, Real.equalSubdivision_zero, distanceExpansionIteratedBound] using
          hD.trans hbase
    | succ k ih =>
        intro hk
        have hk' : k ≤ N := Nat.le_of_succ_le hk
        have hsmall' : δ ≤ distanceExpansionShortThreshold n Y
            (distanceExpansionIteratedBound n Y D β k) β :=
          hsmall.trans (distanceExpansionIteratedThreshold_le_step n Y D β
            (Nat.lt_of_succ_le hk))
        have hstep : t (k + 1) - t k ≤ β * r ^ 2 / 2 := by
          rw [Real.equalSubdivision_succ_sub]
          exact distanceExpansion_step_size_le hβ.1 hgap
        exact h.wassersteinOne_le_short_step hS hK hg hflow hcarrier ha hTb h₁b
          hβ hsmall' hanchor hsep (hband k hk') (hband (k + 1) hk)
          (Real.equalSubdivision_monotone hwv N (Nat.le_succ k)) hstep
          (hat k hk') (hat (k + 1) hk) (ht₀ k hk').le (ht₁ k hk').le
          (ht₀ (k + 1) hk) (ht₁ (k + 1) hk) q (ih hk')
  have hlast := hiter N le_rfl
  have htlast : t N = v := Real.equalSubdivision_last w v hN
  have hbound : distanceExpansionIteratedBound n Y D β N * r ≤
      distanceExpansionBound n Y D β * r :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) h.radius_pos.le
  simpa only [htlast] using hlast.trans hbound

end RicciFlow.Bamler.Structure
