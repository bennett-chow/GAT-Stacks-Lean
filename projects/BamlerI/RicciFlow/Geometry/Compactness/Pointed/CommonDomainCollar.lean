/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Compactness.Pointed.CommonSource

/-!
# Collar convergence on an actual common domain

Full-source pointed partial diffeomorphisms and intrinsic convergence of their
actual pulled metrics give the existing collar interface. The limit manifold
need not be complete. The source flow sequence may be a time restriction of a
larger analytic sequence; this construction asserts convergence only on its
stated carrier. No kernel, moment, or coefficient estimate is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped ContDiff Topology

namespace DifferentialGeometry.CheegerGromovCompactness

universe u uP uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.t2 PointedFlowData.sigmaCompact PointedFlowData.t2TangentBundle

variable {X : PointedFlowSeq.{u, uE, uH} I}
  {P : PointedRiemannianManifold.{uP, uE, uH} I} {nu : ℕ → ℕ}

/-- Package the given full-source embeddings, without selecting another
subsequence or changing their values. -/
def PointedCGHMaps.ofCommonDomain
    (Psi : ∀ n, PartialDiffeomorph I I P.M (X.term (nu n)).M ∞)
    (hsource : ∀ n, (Psi n).source = univ)
    (hbase : ∀ n, Psi n P.basepoint = (X.term (nu n)).basepoint) :
    PointedCGHMaps X P nu where
  partialDiffeomorph := Psi
  source_exhausts := {
    isOpen := fun n => (Psi n).open_source
    mono_step := by intro n; simp only [hsource, subset_refl]
    subset := by
      intro K _
      exact ⟨0, fun n _ => by simp only [hsource, subset_univ]⟩ }
  base_mem n := by rw [hsource]; trivial
  basepoint_map := hbase

/-- The common-domain construction retains the literal original map. -/
@[simp] theorem PointedCGHMaps.ofCommonDomain_map
    (Psi : ∀ n, PartialDiffeomorph I I P.M (X.term (nu n)).M ∞)
    (hsource : ∀ n, (Psi n).source = univ)
    (hbase : ∀ n, Psi n P.basepoint = (X.term (nu n)).basepoint)
    (n : ℕ) (x : P.M) :
    (PointedCGHMaps.ofCommonDomain Psi hsource hbase).map n x = Psi n x := rfl

/-- Every point of the common domain remains in every map source. -/
@[simp] theorem PointedCGHMaps.ofCommonDomain_source
    (Psi : ∀ n, PartialDiffeomorph I I P.M (X.term (nu n)).M ∞)
    (hsource : ∀ n, (Psi n).source = univ)
    (hbase : ∀ n, Psi n P.basepoint = (X.term (nu n)).basepoint) (n : ℕ) :
    (PointedCGHMaps.ofCommonDomain Psi hsource hbase).source n = univ := hsource n

/-- The collar norm on a full source is exactly the intrinsic norm of the
actual pullback on the common manifold, with the same derivative reference. -/
theorem PointedCGHMaps.fixedReference_derivNormSupOn_eq_of_common_domain
    (Phi : PointedCGHMaps X P nu) (hsource : ∀ n, Phi.source n = univ)
    (R : SmoothRiemannianMetric I P.M) (G : ℝ → SmoothRiemannianMetric I P.M)
    (A : ℕ → ℝ → SmoothRiemannianMetric I P.M)
    (hA : ∀ n t (x : P.M) (v w : TangentSpace I x),
      (A n t).inner x v w = ((X.term (nu n)).S.family.metric t).inner (Phi.map n x)
        (mfderiv I I (Phi.map n) x v) (mfderiv I I (Phi.map n) x w))
    (n : ℕ) (t : ℝ) (K : Set P.M) (p : ℕ) :
    (Phi.fixedReferenceMetricData R G n).derivNormSupOn K p t =
      metricDerivNormSupOn K p (A n t) (G t) R := by
  let U : Opens P.M := sourceOpen Phi n
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let B : SmoothRiemannianMetric I U := (Phi.fixedReferenceMetricData R G n).pullbackMetric t
  have hmetric : B = (A n t).restrictOpen U := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    have hpull := (Phi.fixedReferenceMetricData R G n).pullback_inner t x v w
    have hval : MDifferentiableAt I I (Subtype.val : U → P.M) x :=
      (contMDiff_subtype_val (I := I) (U := U) (n := ∞)).mdifferentiable (by simp) x
    have hmap : MDifferentiableAt I I (Phi.map n) x.val :=
      (Phi.partialDiffeomorph n).mdifferentiableAt (by simp) x.property
    have hd (z : TangentSpace I x) :
        mfderiv I I (fun y : U => Phi.map n y.val) x z =
          mfderiv I I (Phi.map n) x.val z :=
      (mfderiv_comp_apply x hmap hval z).trans
        (congrArg (mfderiv I I (Phi.map n) x.val)
          (mfderiv_subtype_val_apply (I := I) U x z))
    exact hpull.trans ((congrArg₂
      (fun z w' => ((X.term (nu n)).S.family.metric t).inner (Phi.map n x.val) z w')
      (hd v) (hd w)).trans (hA n t x.val v w).symm)
  change metricDerivNormSupOn (Subtype.val ⁻¹' K : Set U) p
    B
    ((G t).restrictOpen U) (R.restrictOpen U) = _
  rw [hmetric, metricDerivNormSupOn_restrictOpen]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨⟨x, by change x ∈ Phi.source n; rw [hsource]; trivial⟩, hx, rfl⟩

/-- Intrinsic convergence of the actual common-domain pullbacks produces the
existing full collar convergence certificate, on precisely the given carrier.
In applications that carrier is the later geometric window, not the larger
original heat-kernel interval. -/
theorem PointedCGHMaps.sourceSpacetimeConvergence_of_common_domain
    (Phi : PointedCGHMaps X P nu) (hsource : ∀ n, Phi.source n = univ)
    (R : SmoothRiemannianMetric I P.M) (G : ℝ → SmoothRiemannianMetric I P.M)
    (A : ℕ → ℝ → SmoothRiemannianMetric I P.M)
    (hA : ∀ n t (x : P.M) (v w : TangentSpace I x),
      (A n t).inner x v w = ((X.term (nu n)).S.family.metric t).inner (Phi.map n x)
        (mfderiv I I (Phi.map n) x v) (mfderiv I I (Phi.map n) x w))
    (hconv : ∀ K : Set P.M, IsCompact K → ∀ p : ℕ, ∀ epsilon : ℝ,
      0 < epsilon → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ X.D.carrier,
        metricDerivNormSupOn K p (A n t) (G t) R < epsilon) :
    SourceSpacetimeConvergenceData Phi (Phi.fixedReferenceMetricData R G) := by
  apply SourceSpacetimeConvergenceData.of_derivNormSupOn
  intro K hK p a b hwin epsilon hepsilon
  obtain ⟨N, hN⟩ := hconv K hK p epsilon hepsilon
  refine ⟨N, fun n hn t ht => ?_⟩
  rw [Phi.fixedReference_derivNormSupOn_eq_of_common_domain hsource R G A hA]
  exact hN n hn t (hwin ht)

end DifferentialGeometry.CheegerGromovCompactness
