/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.UniformNormalChartVolume
import HarmonicMaps.Analysis.Sobolev.ParametricH1
import HarmonicMaps.Analysis.Sobolev.OpenIntrinsicEnergy

import HarmonicMaps.Topology.Manifold.PartialDiffeomorphCorestriction

/-! # Retained H1 witness on a prescribed normal ball

The full twice-radius chart comes from the original geometry; its half-radius
ball has compact closure inside the source. Every original intrinsic H1 map in arbitrary dimension
then has an actual coordinate witness with the same gradient coefficients.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {d : ℕ}
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The prescribed half-radius ball has an actual H1 witness in a chart chosen
before the rough map, and its weak gradient is explicitly retained. -/
theorem exists_uniform_normal_chart_memH1_restrictOpen
    (g : SmoothRiemannianMetric I M) (p : M)
    (U : TopologicalSpace.Opens M) (hBU : riemannianBallOf g p 2 ⊆ U) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ z ∈ riemannianBallOf g p (3 / 2), ENNReal.ofReal ι ≤ framedInjRadius g z)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (x : M) (hx : x ∈ riemannianBallOf g p (3 / 2)) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I
      (EuclideanSpace ℝ (Fin d)) U ∞,
      Φ.source = Metric.ball (0 : (EuclideanSpace ℝ (Fin d))) (2 * ρ) ∧
      Φ.target = Subtype.val ⁻¹' riemannianBallOf g x (2 * ρ) ∧
      (∀ z ∈ Φ.source, (Φ z : M) = framedExpMap g x z) ∧
      (∀ z ∈ Φ.source, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I Φ z =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I (framedExpMap g x) z) ∧
      ∀ (u : U → ℝ) (G : (x : U) → TangentSpace I x),
        HasWeakRiemannianGradLp (g.restrictOpen U) u G →
        MemLp u 2 (riemannianVolumeMeasure I U (g.restrictOpen U)) →
        MemLp (fun x => Real.sqrt ((g.restrictOpen U).inner x (G x) (G x))) 2
          (riemannianVolumeMeasure I U (g.restrictOpen U)) →
        ∃ hv : DeGiorgi.MemW1pWitness 2 (fun z => u (Φ z))
            (Metric.ball (0 : (EuclideanSpace ℝ (Fin d))) (ρ)),
          ∀ z i, hv.weakGrad z i = (g.restrictOpen U).inner (Φ z) (G (Φ z))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I Φ z (EuclideanSpace.single i 1)) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  obtain ⟨ambient, hasrc, hatgt, hamap, _⟩ :=
    exists_uniform_normal_chart_volume g p hK hι hinj hsec
      (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))) x hx
  have hρsmall : ρ ≤ 1 / 16 := min_le_left _ _
  have htarget : ambient.target ⊆ (U : Set M) := by
    rw [hatgt]
    intro q hq
    apply hBU
    calc riemannianEDistOf g p q
        ≤ riemannianEDistOf g p x + riemannianEDistOf g x q :=
          riemannianEDistOf_triangle g p x q
      _ < ENNReal.ofReal (3 / 2 : ℝ) + ENNReal.ofReal (2 * ρ) :=
        ENNReal.add_lt_add hx hq
      _ = ENNReal.ofReal (3 / 2 + 2 * ρ) :=
        (ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 3 / 2) (by positivity)).symm
      _ ≤ ENNReal.ofReal (2 : ℝ) := ENNReal.ofReal_le_ofReal (by linarith)
  have hU : Nonempty U := by
    have h0 : (0 : (EuclideanSpace ℝ (Fin d))) ∈ ambient.source := by
      rw [hasrc]
      exact Metric.mem_ball_self (mul_pos (by norm_num) hρ)
    exact ⟨⟨ambient 0, htarget (ambient.map_source' h0)⟩⟩
  obtain ⟨Φ, hsrc', htgt', hval, _, hdiff⟩ :=
    DifferentialGeometry.Topology.PartialDiffeomorph.exists_corestrictOpen ambient U hU htarget
  have hsrc : Φ.source = Metric.ball (0 : (EuclideanSpace ℝ (Fin d))) (2 * ρ) := hsrc'.trans hasrc
  refine ⟨Φ, hsrc, htgt'.trans (congrArg (fun S => Subtype.val ⁻¹' S) hatgt), ?_, ?_, ?_⟩
  · intro z hz
    rw [hval z (hsrc' ▸ hz)]
    exact congrFun hamap z
  · intro z hz
    rw [hdiff z (hsrc' ▸ hz)]
    change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I ambient.toFun z = _
    rw [hamap]
  · intro u G hG hu hGn
    have hc : IsCompact (closure (Metric.ball (0 : (EuclideanSpace ℝ (Fin d))) (ρ))) :=
      (isCompact_closedBall (0 : (EuclideanSpace ℝ (Fin d))) (ρ)).of_isClosed_subset
        isClosed_closure Metric.closure_ball_subset_closedBall
    have hs : closure (Metric.ball (0 : (EuclideanSpace ℝ (Fin d))) (ρ)) ⊆ Φ.source := by
      rw [hsrc]
      exact Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball
        (by linarith))
    exact ⟨hG.parametricMemH1Witness hu hGn Φ Metric.isOpen_ball hc hs,
      fun z i => hG.parametricMemH1Witness_weakGrad hu hGn Φ Metric.isOpen_ball hc hs z i⟩

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
