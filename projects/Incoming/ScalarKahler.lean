/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming scalar trace in the Chow–Lu argument.
-/
import ScalarStokes
import RicciFlow.Analysis.Complex.CanonicalPotentialGeometricRicci

/-! # Tracing the complex line tests and the comparison pole

The real Laplacian is twice the complex trace of ddᶜ. Both bounds use
the auxiliary metric on the isomorphism open of the resolution.
-/

open Bundle Manifold Set MeasureTheory ComplexManifold
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold

noncomputable section
namespace MMPCheck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

local notation "II" => 𝓘(ℝ, E)
local notation "J" => canonicalRealTangentJ (E := E) (M := M)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

/-- In the preferred chart of the point the two real Hessian terms give
twice the manifold ddᶜ on (v,Jv). -/
theorem scalar_ddc_of_plane (q : Sc) (x : M)
    (hline : let f := fun z : E => q ((extChartAt II x).symm z)
             let z := extChartAt II x x
             ∀ v : E, fderiv ℝ (fderiv ℝ f) z v v +
               fderiv ℝ (fderiv ℝ f) z (Complex.I • v) (Complex.I • v) = 0)
    (u : TangentSpace II x) :
    manifoldDdc J q q.contMDiff x ![u, J x u] = 0 := by
  rw [FCapacityPotentialRicciFlowProof.manifoldDdc_eq_modelDdc]
  let v : E := u
  have hj := FCapacityNineConsumers.canonicalRealTangentJ_eq_smul (E := E) x v
  change FCapacityPotentialRicciFlowProof.modelDdc (fun z : E => q ((extChartAt II x).symm z))
    (extChartAt II x x) v (J x v) = 0
  rw [hj, FCapacityPotentialRicciFlowProof.modelDdc, smul_smul, Complex.I_mul_I, neg_one_smul,
    map_neg]
  dsimp only at hline
  linarith only [hline v]

open private trace_eq_orthonormal_sum from
  RicciFlow.Analysis.Complex.CanonicalKahlerPotentialLaplacian

variable [T2Space M]

private theorem scalar_laplacian_sum (g : SmoothRiemannianMetric II M)
    (hg : CanonicalKahlerPotential.IsKahler g) (q : Sc) (x : M) :
    ΔG g q x = ∑ i, manifoldDdc J q q.contMDiff x
      ![smoothOrthoFrameBasis g x i, J x (smoothOrthoFrameBasis g x i)] := by
  let e := smoothOrthoFrameBasis g x
  have ho : ∀ i j, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    simpa only [e, smoothOrthoFrameBasis_apply, CurvedMapEnergy.frame] using
      CurvedMapEnergy.frame_orthonormal g x i j
  have hdc : DifferentialForm.exteriorDerivative (canonicalDC q) =
      manifoldDdc J q q.contMDiff := by
    rw [manifoldDdc, eq_manifoldDc_of_apply J q.contMDiff (canonicalDC_apply q)]
  rw [laplacian_canonicalDC g hg.1 hg.2, hdc, ← MixedTrace.realTrace_eq_two_mul,
    MixedTrace.realTrace, trace_eq_orthonormal_sum g x e ho]
  exact Finset.sum_congr rfl fun i _ =>
    MixedTrace.inner_raisedEndomorphism g _ x (e i) (e i)

variable [SigmaCompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The last two assumptions use a single proper time r. The pole is
the one in the positive-time comparison. The smooth background A + rχ
extends to the compact resolution and hence is bounded above by Cg. -/
theorem scalar_constant_of_kahler_pole (g : SmoothRiemannianMetric II M)
    (hg : CanonicalKahlerPotential.IsKahler g)
    (hvol : IsFiniteMeasure (riemannianVolumeMeasure II M g))
    (q P : Sc) {B C r : ℝ} (hC : 0 ≤ C) (hb : ∀ x, q x ≤ B)
    (hq : ∀ x, ∀ u : TangentSpace II x, manifoldDdc J q q.contMDiff x ![u, J x u] = 0)
    (hk : ∀ t : ℝ, IsCompact {x | t ≤ P x}) (A χ : DifferentialForm II M 2)
    (hp : ∀ x, ∀ u : TangentSpace II x, let v := ![u, J x u]
      0 ≤ A x v + r * χ x v + manifoldDdc J P P.contMDiff x v)
    (hA : ∀ x, ∀ u : TangentSpace II x, let v := ![u, J x u]
      A x v + r * χ x v ≤ C * g.inner x u u) :
    ∃ c : ℝ, ∀ x, q x = c := by
  refine scalar_constant_of_pole g hvol q P (C := (Module.finrank ℝ E : ℝ) * C)
    (mul_nonneg (Nat.cast_nonneg _) hC) hb ?_ hk ?_
  · intro x
    rw [scalar_laplacian_sum g hg]
    exact Finset.sum_eq_zero fun _ _ => hq _ _
  · intro x
    rw [scalar_laplacian_sum g hg]
    have he : -((Module.finrank ℝ E : ℝ) * C) =
        ∑ _i : Fin (Module.finrank ℝ E), -C := by simp
    rw [he]
    refine Finset.sum_le_sum fun i _ => ?_
    let u := smoothOrthoFrameBasis g x i
    have hnorm : g.inner x u u = 1 := by
      simpa only [u, smoothOrthoFrameBasis_apply, CurvedMapEnergy.frame] using
        (CurvedMapEnergy.frame_orthonormal g x i i).trans (ite_eq_left rfl)
    have h1 := hp x u
    have h2 := hA x u
    dsimp only at h1 h2
    rw [hnorm, mul_one] at h2
    change -C ≤ manifoldDdc J P P.contMDiff x ![u, J x u]
    linarith only [h1, h2]

end MMPCheck
end
