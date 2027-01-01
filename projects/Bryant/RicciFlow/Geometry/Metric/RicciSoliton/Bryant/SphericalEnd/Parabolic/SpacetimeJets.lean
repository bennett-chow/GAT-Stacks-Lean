/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundCylinderEvolution
import RicciFlow.Geometry.Flow.RicciFlow.Compactness.MetricGramConvergence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.IntrinsicTimeJetConvergence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Restriction

/-! # All spacetime metric derivatives on the marked, closed cylindrical windows

We apply Lu's full spacetime Gram convergence theorem, based on Qin's intrinsic Ricci-flow
time-jet evolution. The fixed pullbacks solve the equation on a longer interval, but
spatial convergence is required only on the closed window where the conclusion is asserted.
This retains the physical initial time as a one-sided smooth limit.
-/
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open RicciFlow.Geometry.Flow.Compactness
open scoped Manifold ContDiff Topology
namespace BryantBlueprint.SphericalEnd
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
private abbrev J := (𝓡 3).prod 𝓘(ℝ, ℝ)

/-- A fixed linear reparametrization of the product charts by Euclidean four-space. -/
def roundCylinderChartCoordinates : (Euc 3 × ℝ) ≃L[ℝ] Euc 4 :=
  (LinearEquiv.ofFinrankEq (Euc 3 × ℝ) (Euc 4) (by simp [Euc])).toContinuousLinearEquiv

/-- The usual round-cylinder charts, expressed in Euclidean coordinates. -/
abbrev roundCylinderEuclideanModel := J.transContinuousLinearEquiv roundCylinderChartCoordinates

/-- Metric coefficients in the fixed Euclidean version of a cylindrical chart. -/
def cylinderChartGram (U : TopologicalSpace.Opens RoundCylinder)
    (g : SmoothRiemannianMetric J U) (p : U)
    (i j : Fin (Module.finrank ℝ (Euc 4))) (y : Euc 4) : ℝ :=
  chartGramOnE (g.transContinuousLinearEquiv roundCylinderChartCoordinates) p i j y

variable {a b d : ℝ} (hab : a < b) (hd : b + d < 0) (U : TopologicalSpace.Opens RoundCylinder)
private local instance : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
  (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen J U.isOpen)
private abbrev slab := RealTimeInterval.closed (a - 1) b ((sub_lt_self a one_pos).trans hab).le
private abbrev roundSlab : SolutionOn (I := J) (M := U) (slab hab) :=
  { base.metric := fun t => (ancientCylinderMetric (t + d)).restrictOpen U }

include hd in
private theorem roundSlab_isSolution : IsSolutionOn (roundSlab (d := d) hab U) := by
  let W : SolutionOn (I := J) (M := RoundCylinder)
      (.closedOpen (a + d - 1) 0 (by linarith)) := { base.metric := ancientCylinderMetric }
  have hW : IsSolutionOn W := ancientCylinderMetric_isSolutionOn (by linarith) le_rfl
  have hT : IsSolutionOn ((W.timeShift d).timeRestrict (slab hab)) :=
    isSolutionOn_timeRestrict (isSolutionOn_timeShift hW d)
      (fun t ht => by
        change a - 1 ≤ t ∧ t ≤ b at ht
        change a + d - 1 ≤ t + d ∧ t + d < 0
        constructor <;> linarith [ht.1,ht.2])
      (fun t ht => by
        change a - 1 < t ∧ t < b at ht
        change a + d - 1 < t + d ∧ t + d < 0
        constructor <;> linarith [ht.1,ht.2])
  exact isSolutionOn_restrictOpen _ hT U

variable (G : ℕ → ℝ → SmoothRiemannianMetric J U)
  (hG : ∀ i, IsSolutionOn ({ base.metric := G i } :
    SolutionOn (I := J) (M := U) (.closed (a - 1) b ((sub_lt_self a one_pos).trans hab).le)))
  (R : SmoothRiemannianMetric J U)
  (hconv : ∀ K : Set U, IsCompact K → ∀ r : ℕ, ∀ ε > (0 : ℝ),
    ∀ᶠ i in atTop, ∀ t ∈ Icc a b,
      metricDerivNormSupOn K r (G i t) ((ancientCylinderMetric (t + d)).restrictOpen U) R < ε)

include hd hG hconv in
/-- All orders of full spacetime derivatives of the actual metric Gram matrices
converge through both endpoints. Taking `a = 0` and `d = -1` is the paper's clock. -/
theorem round_window_full_spacetime_jets
    (p : U) (i j : Fin (Module.finrank ℝ (Euc 4)))
    {O K : Set (Euc 4)} (hO : IsOpen O) (hK : IsCompact K) (hOK : O ⊆ K)
    (hKt : K ⊆ (extChartAt roundCylinderEuclideanModel p).target) (q : ℕ) :
    TendstoUniformlyOn
      (fun n => iteratedFDerivWithin ℝ q
        (fun z : ℝ × Euc 4 => cylinderChartGram U (G n z.1) p i j z.2) (Icc a b ×ˢ O))
      (iteratedFDerivWithin ℝ q (fun z : ℝ × Euc 4 =>
        cylinderChartGram U ((ancientCylinderMetric (z.1 + d)).restrictOpen U) p i j z.2)
        (Icc a b ×ˢ O))
      atTop (Icc a b ×ˢ O) := by
  let S (n : ℕ) : SolutionOn (I := J) (M := U) (slab hab) := { base.metric := G n }
  let L := roundSlab (d := d) hab U
  have hsp (Q : Set U) (hQ : IsCompact Q) (r : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a b,
        metricDerivNormSupOn Q r ((S n).base.metric t) (L.base.metric t) R < ε :=
    eventually_atTop.mp (hconv Q hQ r ε hε)
  let Φ := ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞)
    J U roundCylinderChartCoordinates
  let S' (n : ℕ) := (S n).pullback Φ.symm
  let L' := L.pullback Φ.symm
  let R' := Diffeomorph.pullbackMetricCross R Φ.symm
  have hs' (n : ℕ) : IsSolutionOn (S' n) := (hG n).pullback (S n) Φ.symm
  have hl' : IsSolutionOn L' := (roundSlab_isSolution hab hd U).pullback L Φ.symm
  have hsp' (Q : Set U) (hQ : IsCompact Q) (r : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a b,
        metricDerivNormSupOn Q r ((S' n).base.metric t) (L'.base.metric t) R' < ε := by
    obtain ⟨N,hN⟩ := hsp (Φ.symm '' Q) (hQ.image Φ.symm.continuous) r ε hε
    refine ⟨N,fun n hn t ht => ?_⟩
    change metricDerivNormSupOn Q r (Diffeomorph.pullbackMetricCross ((S n).base.metric t) Φ.symm)
      (Diffeomorph.pullbackMetricCross (L.base.metric t) Φ.symm) R' < ε
    rw [show R' = Diffeomorph.pullbackMetricCross R Φ.symm from rfl,
      metricDerivNormSupOn_pullbackCross_image]
    exact hN n hn t ht
  exact tendstoUniformlyOn_full_chartGram_jets_closed_window
    S' hs' L' hl' (sub_lt_self a one_pos) hab rfl Subset.rfl R' hsp' p i j hO hK hOK hKt q

include hd hG hconv in
/-- Intrinsically on the original product model, the actual time derivatives of the spatial
metric are smooth tensors. Their spatial covariant derivatives of every order converge
uniformly on compact subsets throughout the closed window in the evolving limit metric. -/
theorem round_window_intrinsic_spacetime_jets :
    ∃ B : ℕ → ℕ → ℝ → Tensor0SField (I := J) (M := U) (n := ∞) 2,
    ∃ C : ℕ → ℝ → Tensor0SField (I := J) (M := U) (n := ∞) 2,
      (∀ n q t, t ∈ Icc a b → ∀ x : U, B n q t x =
        iteratedDerivWithin q (fun s => metricTensorField (G n s) x) (Icc a b) t) ∧
      (∀ q t, t ∈ Icc a b → ∀ x : U, C q t x = iteratedDerivWithin q
        (fun s => metricTensorField ((ancientCylinderMetric (s + d)).restrictOpen U) x)
        (Icc a b) t) ∧ ∀ K : Set U, IsCompact K → ∀ r q : ℕ, ∀ ε > (0 : ℝ),
        ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ x ∈ K,
          let H := (ancientCylinderMetric (t + d)).restrictOpen U
          tensor02CovDerivNormWith r (B n q t - C q t) H H x ≤ ε := by
  let _ : NeZero (Module.finrank ℝ (Euc 3 × ℝ)) := ⟨by simp [Euc]⟩
  let S (n : ℕ) : SolutionOn (I := J) (M := U) (slab hab) := { base.metric := G n }
  let L := roundSlab (d := d) hab U
  have hL : IsSolutionOn L := roundSlab_isSolution hab hd U
  choose B hB₀ hB using fun n => exists_ordinary_metric_time_jets_on_closed_interval
    (S n) (hG n) (sub_lt_self a one_pos) hab rfl Subset.rfl
  obtain ⟨C,hC₀,hC⟩ := exists_ordinary_metric_time_jets_on_closed_interval
    L hL (sub_lt_self a one_pos) hab rfl Subset.rfl
  refine ⟨B,C,fun n q t ht x => (hB n q t ht x).1,fun q t ht x => (hC q t ht x).1,?_⟩
  intro K hK r q ε hε
  apply eventually_atTop.mpr
  exact metric_time_jet_errors_uniform_on_compacts_of_closed_interval S hG L hL
    (sub_lt_self a one_pos) hab rfl Subset.rfl R
    (fun Q hQ k δ hδ => eventually_atTop.mp (hconv Q hQ k δ hδ)) B C hB₀ hC₀
    (fun n m t ht x => (hB n m t ht x).2) (fun m t ht x => (hC m t ht x).2) hK r q ε hε

end BryantBlueprint.SphericalEnd
