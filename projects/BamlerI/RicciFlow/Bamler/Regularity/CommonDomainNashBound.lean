/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Bamler.Regularity.CommonDomainCollarMoments
import RicciFlow.Bamler.Regularity.CollarReferenceNashBound

/-!
# Fixed later-reference entropy bounds on a local common domain

Actual pullback convergence on a later closed window produces kernel moments.
An eventual original basepoint entropy lower bound gives an all-index scalar
baseline after absorbing the finite prefix. The comparison uses the same full
kernel on its original analytic interval. The local limit need not be complete,
and its universe is independent of the source universe.

The constant depends on the actual sequence and compact set. No uniformity as
the later reference approaches the original reference, and no original-reference
entropy propagation or convergence to zero, is asserted.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped ContDiff Topology

namespace RicciFlow.Bamler.Regularity

universe u uP uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.t2 PointedFlowData.sigmaCompact PointedFlowData.t2TangentBundle

variable {X : PointedFlowSeq.{u, uE, uH} I}
  {P : PointedRiemannianManifold.{uP, uE, uH} I} {nu : ℕ → ℕ}
  [PreconnectedSpace P.M] [∀ i, CompactSpace (X.term i).M]
  [∀ i, PreconnectedSpace (X.term i).M]

/-- Actual common-domain geometry and an eventual original basepoint entropy
lower bound give an all-index bound at each fixed later reference on every
compact set. The original analytic interval and later geometric window remain
separate; no scalar, energy, moment or local entropy bound is supplied. -/
theorem exists_uniform_shiftedNash_bound_of_common_domain_convergence
    {a₀ b₀ a b ρ σ θ Y : ℝ} (ha : a₀ ≤ a) (hb : b ≤ b₀)
    (hρ : a₀ ≤ ρ) (hρσ : ρ < σ) (hσθ : σ < θ) (haθ : a ≤ θ) (hθb : θ < b)
    (hcarrier : Icc a₀ b₀ ⊆ X.D.carrier) (hregular : Ioo a₀ b₀ ⊆ X.D.regular)
    (hg : ∀ i, MetricFamilyLocallySmoothOn (X.term i).S.family.metric a₀ b₀)
    (K : ∀ i, KernelFunction (X.term i).M)
    (hK : ∀ i, IsEvolvingHeatKernel (X.term i).S.family.metric a₀ b₀ (K i))
    (Psi : ∀ n, PartialDiffeomorph I I P.M (X.term (nu n)).M ∞)
    (hsource : ∀ n, (Psi n).source = univ)
    (hbase : ∀ n, Psi n P.basepoint = (X.term (nu n)).basepoint)
    (R : SmoothRiemannianMetric I P.M)
    (G : SolutionOn (I := I) (M := P.M)
      (RealTimeInterval.closed a b (haθ.trans hθb.le)))
    (hG : IsSolutionOn G) (A : ℕ → ℝ → SmoothRiemannianMetric I P.M)
    (hA : ∀ n t (x : P.M) (v w : TangentSpace I x),
      (A n t).inner x v w = ((X.term (nu n)).S.family.metric t).inner (Psi n x)
        (mfderiv I I (Psi n) x v) (mfderiv I I (Psi n) x w))
    (hconv : ∀ Q : Set P.M, IsCompact Q → ∀ p : ℕ, ∀ epsilon : ℝ,
      0 < epsilon → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a b,
        metricDerivNormSupOn Q p (A n t) (G.base.metric t) R < epsilon)
    (hN : ∀ᶠ n in atTop, -Y ≤ pointedNashEntropy (X.term (nu n)).S.family.metric
      (K (nu n)) ρ b (X.term (nu n)).basepoint) :
    ∀ Q : Set P.M, IsCompact Q → ∃ C : ℝ, 0 ≤ C ∧
      ∀ n, ∀ t ∈ Icc θ b, ∀ p ∈ Q,
        pointedNashEntropy (X.term (nu n)).S.family.metric
          (K (nu n)) σ t (Psi n p) ∈ Icc (-C) 0 := by
  intro Q hQ
  obtain ⟨M₀, _, hm⟩ := exists_uniform_kernel_secondMoment_bound_of_common_domain_convergence
    (haθ.trans_lt hθb) ha hb hcarrier hregular hg K hK Psi hsource hbase R G hG A hA hconv hQ
  let Phi : PointedCGHMaps X P nu := PointedCGHMaps.ofCommonDomain Psi hsource hbase
  let : ∀ i, CompactSpace (X.term (nu i)).M :=
    fun i => inferInstanceAs (CompactSpace (X.term (nu i)).M)
  let : ∀ i, PreconnectedSpace (X.term (nu i)).M :=
    fun i => inferInstanceAs (PreconnectedSpace (X.term (nu i)).M)
  have hbaseline : BddBelow (range (fun n =>
      pointedNashEntropy (X.term (nu n)).S.family.metric
        (K (nu n)) ρ b (X.term (nu n)).basepoint)) :=
    (Filter.isBoundedUnder_of_eventually_ge hN).bddBelow_range
  apply exists_uniform_shiftedNash_bound_of_kernel_moments Phi hρ hρσ hσθ hθb hb
    hcarrier hregular (fun n => hg (nu n)) (fun n => K (nu n))
    (fun n => hK (nu n)) hbaseline
  refine ⟨M₀, ?_⟩
  intro n t ht p hp
  exact hm n t ⟨haθ.trans ht.1, ht.2⟩ p hp

end RicciFlow.Bamler.Regularity
