/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.PreterminalNashConvergence

/-!
# Original-reference real infima on strict-preterminal cylinders

The accepted whole-sequence uniform convergence gives the real-infimum
consequence of Claim 10.7 on each fixed closed window strictly between the
original reference and terminal time zero. The original full canonical kernel
and the open terminal ball are retained. A genuine point at the lower target
face witnesses nonemptiness, including singleton target windows. The same uniform
estimate at that actual point provides the upper squeeze. No terminal-face conclusion or revised
source contract is asserted.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Bamler.Regularity
universe u uE
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

/-- The real infimum of the SAME original-reference entropy converges to zero
on every positive-radius OPEN terminal ball times a CLOSED strictly preterminal
window, including equal target faces. The source flows and manifolds may vary;
all analytic inputs come from the actual Ricci geometry and base entropy. -/
theorem tendsto_sInf_original_nash_on_preterminal_open_cylinder
    (hn : 2 ≤ Module.finrank ℝ E)
    (X : PointedRiemannianSeq.{u, uE, uE} 𝓘(ℝ, E)) {D : RealTimeInterval}
    (S : ∀ j, SolutionOn (I := 𝓘(ℝ, E)) (M := (X.obj j).M) D)
    (hcompact : ∀ j, CompactSpace (X.obj j).M)
    (hconn : ∀ j, ConnectedSpace (X.obj j).M)
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hflow : ∀ j, RicciFlow.Geometry.Flow.IsRicciFlowOn (S j).base.metric D.carrier)
    {ρ : ℝ} (hρ0 : ρ < 0) (hcarrier : Icc ρ 0 ⊆ D.carrier)
    (hterminal : ∀ j, (S j).base.metric 0 = (X.obj j).metric) :
    letI : ∀ j, CompactSpace (X.obj j).M := hcompact
    letI : ∀ j, ConnectedSpace (X.obj j).M := hconn
    let g := fun j s => (S j).base.metric s
    let K := fun j => intervalHeatKernel (g j) hinterval (hflow j).metric_local_extension
    Tendsto (fun j => pointedNashEntropy (g j) (K j) ρ 0
      (X.obj j).basepoint) atTop (𝓝 0) →
    ∀ A c d : ℝ, 0 < A → ρ < c → c ≤ d → d < 0 →
      Tendsto (fun j => sInf {z : ℝ | ∃ t ∈ Icc c d,
        ∃ x ∈ riemannianBallOf (X.obj j).metric (X.obj j).basepoint A,
          z = pointedNashEntropy (g j) (K j) ρ t x}) atTop (𝓝 0) := by
  let : ∀ j, CompactSpace (X.obj j).M := hcompact
  let : ∀ j, ConnectedSpace (X.obj j).M := hconn
  dsimp only
  intro hN A c d hA hρc hcd hd
  let g := fun j s => (S j).base.metric s
  let K := fun j => intervalHeatKernel (g j) hinterval (hflow j).metric_local_extension
  let V (j : ℕ) : Set ℝ := {z | ∃ t ∈ Icc c d,
    ∃ x ∈ riemannianBallOf (X.obj j).metric (X.obj j).basepoint A,
      z = pointedNashEntropy (g j) (K j) ρ t x}
  have hbase (j : ℕ) : pointedNashEntropy (g j) (K j) ρ c (X.obj j).basepoint ∈ V j := by
    refine ⟨c, ⟨le_rfl, hcd⟩, (X.obj j).basepoint, ?_, rfl⟩
    simp only [riemannianBallOf, mem_ofPred_eq, riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hA
  have hsmall := eventually_original_nash_small_on_preterminal_cylinder hn X S
    hcompact hconn hinterval hregular hflow hρ0 hcarrier hterminal hN
    A c d hA.le hρc hcd hd
  apply Metric.tendsto_nhds.mpr
  intro a ha
  filter_upwards [hsmall (a / 2) (half_pos ha)] with j hj
  have hlower : ∀ z ∈ V j, -(a / 2) ≤ z := by
    rintro z ⟨t, ht, x, hx, rfl⟩
    have hball : x ∈ riemannianClosedBallOf (X.obj j).metric (X.obj j).basepoint A := by
      change riemannianEDistOf (X.obj j).metric (X.obj j).basepoint x ≤ ENNReal.ofReal A
      change riemannianEDistOf (X.obj j).metric (X.obj j).basepoint x < ENNReal.ofReal A at hx
      exact hx.le
    exact (abs_lt.mp (hj t ht x hball)).1.le
  have hne : (V j).Nonempty := ⟨_, hbase j⟩
  have hbdd : BddBelow (V j) := ⟨-(a / 2), hlower⟩
  have hlow : -(a / 2) ≤ sInf (V j) := le_csInf hne hlower
  have hbase_small := hj c ⟨le_rfl, hcd⟩ (X.obj j).basepoint
    (by simp [riemannianClosedBallOf, riemannianEDistOf_self])
  have hupp : sInf (V j) < a / 2 :=
    (csInf_le hbdd (hbase j)).trans_lt (abs_lt.mp hbase_small).2
  change dist (sInf (V j)) 0 < a
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith

end RicciFlow.Bamler.Regularity
