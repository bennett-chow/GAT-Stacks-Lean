/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.UniformOpenNormalH1Bounds
import HarmonicMaps.Analysis.Sobolev.OpenIntrinsicEnergy
import HarmonicMaps.Geometry.Riemannian.OrthonormalFrame
import HarmonicMaps.QuantitativeStratification.ParametricFrameCovariance
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! # Frame covariance for the map on its original normal domain

Geometry chooses one full chart, then each original map supplies one retained
Sobolev witness family. Every orthonormal frame uses that same family.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology RealInnerProductSpace
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {d : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
local notation "E" => EuclideanSpace ℝ (Fin d)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- One geometry-selected chart and one original-map H1 witness family support
all metric-orthonormal frames with exact symmetry score and predicate covariance. -/
theorem exists_uniform_open_normal_chart_frame_covariance
    (g : SmoothRiemannianMetric I M) (p : M)
    (U : TopologicalSpace.Opens M) (hBU : riemannianBallOf g p 2 ⊆ U)
    {K ι : ℝ} (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ z ∈ riemannianBallOf g p (3 / 2), ENNReal.ofReal ι ≤ framedInjRadius g z)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (x : M) (hx : x ∈ riemannianBallOf g p (3 / 2)) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E U ∞,
      Ψ.source = Metric.ball (0 : E) (2 * ρ) ∧
      Ψ.target = Subtype.val ⁻¹' riemannianBallOf g x (2 * ρ) ∧
      (∀ z ∈ Ψ.source, (Ψ z : M) = framedExpMap g x z) ∧
      ∀ {n : ℕ} {u : U → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ a, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun q => u q a)),
        ∃ hv : ∀ a, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψ z) a) Ψ.source,
          (∀ a z i, (hv a).weakGrad z i = (g.restrictOpen U).inner (Ψ z)
            ((hu a).weakGrad (Ψ z))
            (mfderiv 𝓘(ℝ, E) I Ψ z (EuclideanSpace.single i 1))) ∧
          ∀ (B : E ≃L[ℝ] TangentSpace I x),
          (∀ v w, g.inner x (B v) (B w) = inner ℝ v w) →
          ∃ Q : E ≃ₗᵢ[ℝ] E, ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) I E U ∞,
            (∀ v, normalFrame g x (Q v) = B v) ∧
            (∀ z, Φ z = Ψ (Q z)) ∧ (∀ q, Φ.symm q = Q.symm (Ψ.symm q)) ∧
            Φ.source = Ψ.source ∧ Φ.target = Ψ.target ∧
            (∀ z ∈ Φ.source, (Φ z : M) = expMap g x (B z)) ∧
            ∃ hw : ∀ a, DeGiorgi.MemW1pWitness 2 (fun z => u (Φ z) a) Φ.source,
              (∀ a z, (hw a).weakGrad z =
                Q.toContinuousLinearEquiv.toContinuousLinearMap.adjoint
                  ((hv a).weakGrad (Q z))) ∧
              (∀ z ∈ Φ.source, ∀ w a, (DeGiorgi.weakDifferential hw z w) a =
                (g.restrictOpen U).inner (Φ z) ((hu a).weakGrad (Φ z))
                  (mfderiv 𝓘(ℝ, E) I Φ z w)) ∧
              (∀ P a r, DeGiorgi.weakSymmetryEnergy hw P a r =
                DeGiorgi.weakSymmetryEnergy hv
                  (P.map Q.toLinearEquiv.toLinearMap) (Q a) r) ∧
              (∀ k ε a r, DeGiorgi.IsQuantitativelySymmetric hw k ε a r ↔
                DeGiorgi.IsQuantitativelySymmetric hv k ε (Q a) r) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  obtain ⟨Ψ, hsrc, htgt, hval, _, hmaps⟩ :=
    exists_uniform_normal_chart_memH1_bounds_restrictOpen g p U hBU hK hι hinj hsec x hx
  refine ⟨Ψ, hsrc, htgt, hval, ?_⟩
  intro n u hu
  obtain ⟨hv, hgrad, _⟩ := hmaps n u (fun a => (hu a).weakGrad)
    (fun a => (hu a).hasWeakGrad)
    (MemLp.of_eval_piLp fun a => (hu a).memLp_self) (fun a => (hu a).memLp_grad)
  refine ⟨hv, hgrad, ?_⟩
  intro B hB
  obtain ⟨Q, hQ, _⟩ := existsUnique_linearIsometryEquiv_between_orthonormal_frames
    g x (normalFrame g x) B (normalFrame_inner g x) hB
  obtain ⟨Φ, hforward, hinverse, hsource, htarget, hReframe⟩ :=
    exists_parametric_memH1_frame_covariance Ψ Q
  obtain ⟨hw, hgw, hpair, hscore, hsymm⟩ := hReframe hv hgrad
  have hsource' : Φ.source = Ψ.source := by
    rw [hsource, hsrc]
    ext z
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Q.norm_map]
  refine ⟨Q, Φ, hQ, hforward, hinverse, hsource', htarget, ?_,
    hw, hgw, hpair, hscore, hsymm⟩
  intro z hz
  have hQz : z ∈ Q ⁻¹' Ψ.source := hsource ▸ hz
  rw [hforward, hval (Q z) hQz]
  change expMap g x (normalFrame g x (Q z)) = expMap g x (B z)
  rw [hQ]

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
