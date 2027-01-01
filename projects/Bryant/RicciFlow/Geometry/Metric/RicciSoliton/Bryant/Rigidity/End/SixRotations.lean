/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.WeakRotation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.StrainDistribution
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.RotationEnvelope
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.CartesianTangency

/-! # The six spherical rotations from the weak linear extension theorem

The original field is corrected by the one Ricci coefficient in Law's weighted
integral. Mixed transport identifies the angular limit distributionally. Smooth
polynomial jets of the original metric then give exponential control of the
rotation strain. The fixed great circle eliminates the radial drift constant.
-/

noncomputable section
open Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold RealInnerProductSpace Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯} {C : NormalEndChart g f} {A : Euc 4 →L[ℝ] Euc 4}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every simple rotation is pointwise perpendicular to the radius. -/
theorem inner_planeGenerator_self (u v x : Euc 4) : inner ℝ x (planeGenerator u v x) = 0 := by
  rw [planeGenerator_apply, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm x u, real_inner_comm x v]
  ring

/-- All fixed slots of the genuine rotation plus its constant radial residual. -/
theorem LawRotationData.strain_jets_with_constant (D : LawRotationData C A)
    (hg : C.WeakSphericalGeometry) (hs : PositiveSolitonChart g f)
    (hneg : Integrable (fun p => Real.exp (-(f p / 2))) (riemannianVolumeMeasure I₄ M g))
    (hA : ∀ x, inner ℝ x (A x) = 0) (c : ℝ)
    (hconst : ∀ p, mvfderiv I₄ f p (D.corrected p) = c - divergenceG g D.corrected p)
    (u v : Euc 4) : ShellJetDecay (fun x => cartesianStrain C.gram
      (fun y => A y + c • radialDirection y) x u v) :=
  shellJetDecay_rotationWithRadialConstant A c ⟨(C.gram_coefficient hg).smooth, hg.gram_jets⟩
    D.corrected_exterior_smooth (D.angular_distribution hg hs hneg hA c hconst)
    (D.weighted_radial_action hg hs hneg c hconst)
    (fun a b => D.weighted_strain hg hs hneg (FluxCoefficient.const a)
      (FluxCoefficient.const b)) u v

/-- The corrected strain controls the pure coordinate rotation after its residual
constant is eliminated on its fixed great circle. This statement also applies
on the regular representative of the orbifold end. -/
theorem LawRotationData.coordinate_strain_jets (i j : Fin 4) (hij : i < j)
    (D : LawRotationData C (planeGenerator
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j 1)))
    (hg : C.WeakSphericalGeometry) (hs : PositiveSolitonChart g f)
    (hneg : Integrable (fun p => Real.exp (-(f p / 2))) (riemannianVolumeMeasure I₄ M g))
    (c : ℝ) (hconst : ∀ p, mvfderiv I₄ f p (D.corrected p) = c - divergenceG g D.corrected p)
    (u v : Euc 4) : ShellJetDecay (fun x => cartesianStrain C.gram
      (fun y => planeGenerator (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j 1) y)
        x u v) := by
  have h := D.strain_jets_with_constant hg hs hneg (inner_planeGenerator_self _ _) c hconst
  have hc := BryantOrbifold.c_eq_zero_of_fixed_cartesian_strain C hg.round i j hij c h
  simpa only [hc, zero_smul, add_zero] using h u v

/-- The six pure angular strains follow from weak spherical geometry, the six
global linear extensions, their stability law and polynomial sublevel volume. -/
theorem sixRotationStrainJets_of_law (C : NormalEndChart g f) (hg : C.WeakSphericalGeometry)
    (hs : NormalizedSmoothSoliton g f) (hstable : LawStrainStability g f)
    (hLaw : SixLawRotations C) {K : ℝ} (hK : 0 ≤ K) (N : ℕ)
    (hvol : ∀ᶠ n : ℕ in atTop, (riemannianVolumeMeasure I₄ M g).real
      {p | f p ≤ n + 1} ≤ K * (n + 1 : ℝ) ^ N) : SixRotationStrainJets C.gram := by
  intro i j hij
  obtain ⟨D⟩ := hLaw i j hij
  obtain ⟨c, hc, _⟩ :=
    D.exists_constant_weighted hs hstable (inner_planeGenerator_self _ _) hK N hvol
  exact D.coordinate_strain_jets i j hij hg hs.toChart (hs.integrable_exp_neg_half hK N hvol) c hc

end BryantBlueprint
