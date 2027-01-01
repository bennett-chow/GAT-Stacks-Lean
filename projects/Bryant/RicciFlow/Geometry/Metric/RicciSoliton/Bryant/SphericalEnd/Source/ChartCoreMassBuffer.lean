/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalMovingChart
import RicciFlow.Geometry.Metric.Convergence.CompactImageDiameter

/-! # Capture of regular chart cores in the physical comparisons -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open Bamler.MetricFlow Bamler.SmoothFlow
open scoped Topology Manifold ContDiff NNReal ENNReal
namespace BryantBlueprint.SmoothCylindricalModel
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    {g : SmoothRiemannianMetric I₄ M} {S : ClosedFlowSource.{u}}
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))}
    (hdom : Iio (0 : ℝ) ⊆ P.times)

attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact


open Bamler.MetricFlowPair DifferentialGeometry.CheegerGromovCompactness
open Metric DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩




open RicciFlow.Analysis.Heat.Evolving.Pseudolocality

private theorem image_subset_buffered_ball_of_mass {X Y : Type*}
    [TopologicalSpace X] [ChartedSpace (Euc 4) X] [IsManifold I₄ ∞ X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (G : SmoothRiemannianMetric I₄ X)
    (ν : Measure X) [IsProbabilityMeasure ν] (m : X) {R D T : ℝ} (hR : 0 ≤ R)
    (hD : 0 ≤ D) (hT : D ≤ T) (f : Y → X) {L : Set Y}
    (hm : 1 < ν (riemannianClosedBallOf G m R) + ν (f '' L))
    (hd : ∀ x ∈ L, ∀ y ∈ L, riemannianEDistOf G (f x) (f y) ≤ ENNReal.ofReal D) :
    ∀ x ∈ L, f x ∈ riemannianClosedBallOf G m (R+T) := by
  have hm' := nonempty_inter_of_measure_lt_add' ν
    (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf G m R).measurableSet
    (subset_univ _) (subset_univ _) (by simpa only [measure_univ] using hm)
  obtain ⟨_,hz,⟨y,hy,rfl⟩⟩ := hm'
  intro x hx
  refine (riemannianEDistOf_triangle G m (f y) (f x)).trans ?_
  refine (add_le_add hz (hd y hy x hx)).trans ?_
  rw [← ENNReal.ofReal_add hR hD]
  exact ENNReal.ofReal_le_ofReal (add_le_add_right hT R)

open Bamler.MetricFlow.SmoothConvergence
variable {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
    {Seq : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} (B : PhysicalSourceSlabs Seq)
    {ρ : ℕ → ℕ} {D J : Set ℝ} {Hc : ℝ≥0}
    {C : Correspondence.{u, v} (fun o => (B.subsequencePairs ρ o).flow) D}
    (hS : Setting (B.subsequencePairs ρ) C J Hc) (K : ConvergenceChart (B.subsequencePairs ρ) C J)

include hS in
/-- A fixed chart core lies in growing metric buffers around balls whose
distinguished physical probabilities tend to one, also at varying times. -/
theorem eventually_chart_core_in_mass_buffer {r : ℕ → ℝ} {u : ℝ} (ht : u ∈ interior K.lim.times)
    (hr : Tendsto r atTop (𝓝 u)) (m : ℕ → S.Space) (rad T ε : ℕ → ℝ)
    (hR : ∀ n, 0 ≤ rad n) (hT : Tendsto T atTop atTop) (hε : Tendsto ε atTop (𝓝 0))
    (hnear : ∀ n, ∀ h : r n ∈ physicalWindow (ρ n),
      ENNReal.ofReal (1 - ε n / 2) < ((B.measures (ρ n)).probability ⟨r n, h⟩).toMeasure
        (riemannianClosedBallOf (M := S.Space) (Seq.physicalMetricFamily (B.index (ρ n)) (r n))
          (m n) (rad n)))
    (V : TopologicalSpace.Opens K.lim.Carrier) [PathConnectedSpace V]
    (hV : IsCompact (closure (V : Set K.lim.Carrier))) {L : Set V} (hL : IsCompact L)
    (hne : (interior (Subtype.val '' L : Set K.lim.Carrier)).Nonempty) :
    ∀ᶠ n in atTop, ∀ x ∈ L, B.chartPointAt K n (r n) x ∈
      riemannianClosedBallOf (M := S.Space) (Seq.physicalMetricFamily (B.index (ρ n)) (r n))
        (m n) (rad n + T n) := by
  let x₀' := hne.choose
  let G (n : ℕ) : SmoothRiemannianMetric I₄ S.Space :=
    Seq.physicalMetricFamily (B.index (ρ n)) (r n)
  let f (n : ℕ) : K.lim.Carrier → S.Space := B.chartPointAt K n (r n)
  obtain ⟨D,hD,hdiam⟩ := B.exists_chartPointAt_diameter_bound (ρ := ρ) K ht hr x₀' V hV hL
  obtain ⟨δ,hδ,hmass⟩ := B.eventually_chartPointAt_mass (ρ := ρ) K ht hr hS
    (hL.image continuous_subtype_val) hne
  have hfrac : Tendsto (fun n => ENNReal.ofReal (1-ε n/2) + δ) atTop (𝓝 (1+δ)) := by
    have h' : Tendsto (fun n => 1-ε n/2) atTop (𝓝 (1 : ℝ)) := by
      simpa using ((hε).div_const 2).const_sub 1
    simpa only [ENNReal.ofReal_one] using (ENNReal.tendsto_ofReal h').add_const δ
  have hlarge : (1 : ℝ≥0∞) < 1+δ := by
    simpa only [add_zero] using ENNReal.add_lt_add_left ENNReal.one_ne_top hδ
  filter_upwards [hmass,hdiam,hT.eventually_ge_atTop D,
    hfrac.eventually_const_lt hlarge] with n hn hd hbuffer hsum
  obtain ⟨hs,hcore⟩ := hn
  let ν : Measure S.Space := ((B.measures (ρ n)).probability ⟨r n,hs⟩).toMeasure
  let : IsProbabilityMeasure ν := ((B.measures (ρ n)).probability ⟨r n,hs⟩).property
  let Br := riemannianClosedBallOf (M := S.Space) (G n) (m n) (rad n)
  have hm : ENNReal.ofReal (1-ε n/2) < ν Br := hnear n hs
  have hcore' : δ < ν ((fun x : V => f n x) '' L) := by
    change δ < ν (f n '' (Subtype.val '' L)) at hcore
    simpa only [Set.image_image] using hcore
  change ∀ x ∈ L, f n x ∈ riemannianClosedBallOf (G n) (m n)
    (rad n + T n)
  apply image_subset_buffered_ball_of_mass (G n) ν (m n) (hR n)
    hD hbuffer (fun x : V => f n x) (L := L)
  · exact hsum.trans_le (add_le_add hm.le hcore'.le)
  · intro x hx y hy
    exact hd x hx y hy

end BryantBlueprint.SmoothCylindricalModel
