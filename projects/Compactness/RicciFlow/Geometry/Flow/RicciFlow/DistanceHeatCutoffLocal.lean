/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.DistanceSupportLocal
import RicciFlow.Geometry.Flow.RicciFlow.DistanceContinuityLocal
import RicciFlow.Analysis.Parabolic.QuarticBarrier

/-!
# Truncated distance cutoffs on a closed Ricci-flow slab of a noncompact manifold

The localized form of Bamler I's `distance_quarticCutoff_barrier_subsolution`
(`DistanceHeatCutoff.lean`). The distance from the centre is truncated at a radius `Rtr` beyond
the support of the profile, so that infinite distances (other components) give the value zero.
The slab `[a, b]` is arbitrary (blueprint finding F1), and the manifold is σ-compact Hausdorff;
compactness is assumed only of a set containing the `ρ₁`-balls at all slab times
(Bamler, *Compactness theory of super Ricci flows*, Lemma 9.19, gap G1).
-/

noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.Parabolic
open scoped Topology ContDiff ENNReal Manifold

namespace RicciFlow.Geometry.LocalBarrier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- **Truncated distance quartic barrier on any slab.** The cutoff
`e^{-C(s-a)} φ((min(d_s(O,·), Rtr) - A)/w)` is a joint-barrier and viscosity heat subsolution
on `[a, b]`, given a Ricci upper bound `K` on the moving `R`-balls, `R ≤ A`, `A + w ≤ Rtr < ρ₁`,
and the `ρ₁`-balls at all slab times inside one compact set. -/
theorem truncatedDistance_quarticCutoff_barrier_subsolution
    (g : ℝ → SmoothRiemannianMetric I M) {a b R A w K Rtr ρ₁ : ℝ} (hab : a < b)
    (hg : RicciFlow.Analysis.Heat.Evolving.MetricFamilyLocallySmoothOn g a b)
    (hpde : ∀ r ∈ Icc a b, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun u => (g u).inner x v w) ((-2 : ℝ) * ricciTensor (g r) x v w)
        (Icc a b) r)
    (O : M) (hR : 0 < R) (hRA : R ≤ A) (hw : 0 < w) (hK : 0 ≤ K)
    (hRic : ∀ t ∈ Icc a b, ∀ y : M, riemannianEDistOf (g t) O y < ENNReal.ofReal R →
      ∀ v : TangentSpace I y, ricciTensor (g t) y v v ≤ K * (g t).inner y v v)
    (hAw : A + w ≤ Rtr) (hRtr : Rtr < ρ₁) {Kc : Set M} (hKc : IsCompact Kc)
    (hballKc : ∀ s ∈ Icc a b, {y | riemannianEDistOf (g s) O y < ENNReal.ofReal ρ₁} ⊆ Kc)
    (hd : ContinuousOn (fun p : ℝ × M =>
      (min (riemannianEDistOf (g p.1) O p.2) (ENNReal.ofReal Rtr)).toReal) (Icc a b ×ˢ univ)) :
    let B := 2 * (Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / R + K * R
    let C := (B * w + 3) ^ 2 / (2 * w ^ 2)
    IsBarrierHeatSubsolutionOn g
      (fun s y => Real.exp (-C * (s - a)) * Real.quarticCutoff
        (((min (riemannianEDistOf (g s) O y) (ENNReal.ofReal Rtr)).toReal - A) / w)) a b ∧
    IsViscosityHeatSubsolutionOn g
      (fun s y => Real.exp (-C * (s - a)) * Real.quarticCutoff
        (((min (riemannianEDistOf (g s) O y) (ENNReal.ofReal Rtr)).toReal - A) / w)) a b := by
  let B := 2 * (Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / R + K * R
  have hn : 0 ≤ (Module.finrank ℝ E - 1 : ℝ) := by
    have hn : 1 ≤ Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
    have hn' : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
    linarith
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hRtr0 : 0 < Rtr := by linarith
  have hbar : IsBarrierHeatSubsolutionOn g
      (fun s y => Real.exp (-((B * w + 3) ^ 2 / (2 * w ^ 2)) * (s - a)) * Real.quarticCutoff
        (((min (riemannianEDistOf (g s) O y) (ENNReal.ofReal Rtr)).toReal - A) / w)) a b := by
    apply isBarrierHeatSubsolutionOn_quarticCutoff g _ hw hB hd
    intro t ht x hAx hlt
    have hfin : min (riemannianEDistOf (g t) O x) (ENNReal.ofReal Rtr) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
    have hlt' : min (riemannianEDistOf (g t) O x) (ENNReal.ofReal Rtr) <
        ENNReal.ofReal Rtr := by
      rw [← ENNReal.ofReal_toReal hfin]
      exact (ENNReal.ofReal_lt_ofReal_iff hRtr0).mpr (by linarith)
    have hdlt : riemannianEDistOf (g t) O x < ENNReal.ofReal Rtr := by
      rcases min_lt_iff.mp hlt' with h | h
      · exact h
      · exact absurd h (lt_irrefl _)
    have hmin : min (riemannianEDistOf (g t) O x) (ENNReal.ofReal Rtr) =
        riemannianEDistOf (g t) O x := min_eq_left hdlt.le
    rw [hmin] at hAx
    have hxρ : riemannianEDistOf (g t) O x < ENNReal.ofReal ρ₁ :=
      hdlt.trans_le (ENNReal.ofReal_le_ofReal hRtr.le)
    obtain ⟨ρ, hjoint, hρx, hunit, hbound, hupper⟩ :=
      exists_joint_distance_upper_support_Icc_of_isCompact g hab hg hpde ht O hR hK hKc hballKc
        (hRic t ht) x (hRA.trans hAx) hxρ
    have hρpos : 0 < ρ t x := by rw [hρx]; linarith
    have hev : ∀ᶠ z : ℝ × M in 𝓝 (t, x), 0 < ρ z.1 z.2 :=
      hjoint.continuousAt.eventually (isOpen_Ioi.mem_nhds hρpos)
    refine ⟨ρ, hjoint, by rw [hρx, hmin], hunit, hbound, ?_⟩
    filter_upwards [hupper, nhdsWithin_le_nhds hev] with p hp hpos
    exact ENNReal.toReal_le_of_le_ofReal hpos.le ((min_le_left _ _).trans hp)
  exact ⟨hbar, hbar.isViscosityHeatSubsolutionOn⟩

end RicciFlow.Geometry.LocalBarrier
