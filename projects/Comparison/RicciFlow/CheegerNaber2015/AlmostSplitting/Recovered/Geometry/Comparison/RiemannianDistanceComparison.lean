/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Analysis.Elliptic.LocalLipschitzDistribution
import DifferentialGeometry.Geometry.Comparison.Volume.LocalRicci
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Comparison.Distance.Calabi
import DifferentialGeometry.Geometry.Comparison.Busemann.Support.SmoothDistanceLaplacian
import DifferentialGeometry.Geometry.Geodesic.Ray
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Analysis.Elliptic.WeakLaplacian

/-! Local Ricci comparison for actual distance, including its cut locus. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian Geometry.Riemannian.Exponential
open Geometry.Riemannian.VolumeComparison Integral.Measure Integral.DivergenceTheorem
open Analysis.Sobolev.IntrinsicLp
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

/-- Actual distance has a smooth upper support with unit gradient and a local
Ricci Laplacian bound. The comparison includes cut-locus points. -/
theorem exists_upper_riemannian_distance_support_of_local_ricci
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {R q : ℝ} (hq : 0 ≤ q)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o R)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {x : M} (hox : o ≠ x) (hx : (riemannianEDistOf g o x).toReal < R) :
    ∃ ρ : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ρ x ∧
      ρ x = (riemannianEDistOf g o x).toReal ∧
      (∀ᶠ y in 𝓝 x, (riemannianEDistOf g o y).toReal ≤ ρ y) ∧
      normGradSqFun g ρ x = 1 ∧
      laplacian (LeviCivita g) g ρ x ≤
        2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) /
          (riemannianEDistOf g o x).toReal + ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q := by
  have hn : Module.finrank ℝ E ≠ 0 := by
    intro hz
    let : Subsingleton M := subsingleton_of_preconnected_of_finrank_eq_zero I hz
    exact hox (Subsingleton.elim o x)
  let : NeZero (Module.finrank ℝ E) := ⟨hn⟩
  let : ConnectedSpace M := { toNonempty := ⟨o⟩ }
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro y v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  let : CompleteSpace M := hg.complete
  have hEnorm : IsMetricNorm g :=
    fun y v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g y v
  obtain ⟨tail, _, hρ, hρx, hupper, _, _, hunit, hlap⟩ :=
    exists_calabiData_lt g hEnorm q hq (R := R)
      (fun _ y hy v => by
        have hy' : y ∈ riemannianBallOf g o R := by
          change riemannianEDist I y o < ENNReal.ofReal R at hy
          change riemannianEDist I o y < ENNReal.ofReal R
          rwa [riemannianEDist_comm] at hy
        simpa only [mul_neg] using hRic y hy' v)
      hox (riemannianEDistOf_ne_top g o x) hx
  exact ⟨_, hρ, hρx, hupper, hunit, hlap⟩

private theorem distance_lower_test_le
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {R q : ℝ} (hq : 0 ≤ q)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o R)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {x : M} (hox : o ≠ x) (hx : (riemannianEDistOf g o x).toReal < R)
    {ψ : M → ℝ} (hψ : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ x)
    (hm : IsLocalMin (fun y => (riemannianEDistOf g o y).toReal - ψ y) x) :
    laplacian (LeviCivita g) g ψ x ≤
      2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) /
        (riemannianEDistOf g o x).toReal + ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q := by
  obtain ⟨ρ, hρ, heq, hup, _, hlap⟩ :=
    exists_upper_riemannian_distance_support_of_local_ricci g hg o hq hRic hox hx
  let ψ' := fun y => ψ y - (ψ x - ρ x)
  have hψ' : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ' x := hψ.sub contMDiffAt_const
  have hcontact : ψ' x = ρ x := by dsimp only [ψ']; ring
  have hle : ∀ᶠ y in 𝓝 x, ψ' y ≤ ρ y := by
    filter_upwards [hup, hm] with y hy hm
    change (riemannianEDistOf g o x).toReal - ψ x ≤
      (riemannianEDistOf g o y).toReal - ψ y at hm
    dsimp only [ψ']
    linarith
  have hh := Geometry.Topology.laplacian_le_of_smooth_upper_support g hψ' hρ hcontact hle
  have hl := Geometry.Topology.laplacian_sub_of_contMDiffAt (LeviCivita g) g hψ
    (contMDiffAt_const (c := ψ x - ρ x))
  change laplacian (LeviCivita g) g ψ' x = _ at hl
  rw [hl, laplacian_const, sub_zero] at hh
  exact hh.trans hlap

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On a Ricci-controlled annulus, the actual distance has the distributional
upper Laplacian bound, through the cut locus. All weak tests are actual compact
smooth functions and all measures are the Riemannian volume. -/
theorem riemannian_distance_isLaplacianLEDistributionalOn_annulus
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {a R q : ℝ} (ha : 0 < a) (hq : 0 ≤ q)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o R)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) :
    IsLaplacianLEDistributionalOn g (fun y => (riemannianEDistOf g o y).toReal)
      (fun _ => 2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / a +
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q)
      {y | a < (riemannianEDistOf g o y).toReal ∧ (riemannianEDistOf g o y).toReal < R} := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let r := fun y => (riemannianEDistOf g o y).toReal
  let U := {y | a < r y ∧ r y < R}
  have hr : Continuous r := continuous_const.dist continuous_id
  have hU : IsOpen U := (isOpen_lt continuous_const hr).inter (isOpen_lt hr continuous_const)
  have hlip : ∀ x y, edist (r x) (r y) ≤ (1 : ℝ≥0) * riemannianEDistOf g x y :=
    fun x y => LipschitzWith.dist_right o x y
  apply isLaplacianLEDistributionalOn_of_lipschitz_lower_tests g hlip hU
  intro x hx ψ hψ hm
  have hox : o ≠ x := by
    intro h
    have h0 : r x = 0 := by simp only [r, ← h, riemannianEDistOf_self, ENNReal.toReal_zero]
    linarith [hx.1]
  have hh := distance_lower_test_le g hg o hq hRic hox hx.2 hψ hm
  have hdiv : 2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / r x ≤
      2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / a :=
    div_le_div_of_nonneg_left (by positivity) ha hx.1.le
  dsimp only [r] at hdiv
  linarith
end DifferentialGeometry
