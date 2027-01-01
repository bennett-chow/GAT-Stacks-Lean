/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Compactness.Pointed.CommonDomainCollar
import RicciFlow.Geometry.Compactness.Pointed.FlowMaps
import RicciFlow.Bamler.Regularity.CollarMomentConvergence
import RicciFlow.Analysis.Heat.Evolving.KernelRestriction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Restriction

/-!
# Actual kernel moments on a local common domain

The original analytic flow and kernel are retained on their full interval.
Only the geometric convergence is restricted to the later closed window.
The limiting metric is allowed to be incomplete. Intrinsic pullback convergence
and the actual Ricci solutions produce the moments; no moment, curvature,
distance, entropy, or coefficient bound is supplied by the caller.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Transport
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

private local instance (i : ℕ) : MeasurableSpace (X.term i).M := borel (X.term i).M
private local instance (i : ℕ) : BorelSpace (X.term i).M := ⟨rfl⟩

/-- Common-domain geometric convergence on `[a,b]` gives one all-index moment
bound for each compact source set, for the same original kernel certified on
`[a₀,b₀]`. The terminal measure is included. The original analytic reference
window is not replaced by the geometric window. -/
theorem exists_uniform_kernel_secondMoment_bound_of_common_domain_convergence
    {a₀ b₀ a b : ℝ} (hab : a < b) (ha : a₀ ≤ a) (hb : b ≤ b₀)
    (hcarrier : Icc a₀ b₀ ⊆ X.D.carrier) (hregular : Ioo a₀ b₀ ⊆ X.D.regular)
    (hg : ∀ i, MetricFamilyLocallySmoothOn (X.term i).S.family.metric a₀ b₀)
    (K : ∀ i, KernelFunction (X.term i).M)
    (hK : ∀ i, IsEvolvingHeatKernel (X.term i).S.family.metric a₀ b₀ (K i))
    (Psi : ∀ n, PartialDiffeomorph I I P.M (X.term (nu n)).M ∞)
    (hsource : ∀ n, (Psi n).source = univ)
    (hbase : ∀ n, Psi n P.basepoint = (X.term (nu n)).basepoint)
    (R : SmoothRiemannianMetric I P.M)
    (G : SolutionOn (I := I) (M := P.M) (RealTimeInterval.closed a b hab.le))
    (hG : IsSolutionOn G) (A : ℕ → ℝ → SmoothRiemannianMetric I P.M)
    (hA : ∀ n t (x : P.M) (v w : TangentSpace I x),
      (A n t).inner x v w = ((X.term (nu n)).S.family.metric t).inner (Psi n x)
        (mfderiv I I (Psi n) x v) (mfderiv I I (Psi n) x w))
    (hconv : ∀ Q : Set P.M, IsCompact Q → ∀ p : ℕ, ∀ epsilon : ℝ,
      0 < epsilon → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a b,
        metricDerivNormSupOn Q p (A n t) (G.base.metric t) R < epsilon)
    {Q : Set P.M} (hQ : IsCompact Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ t (ht : t ∈ Icc a b), ∀ x ∈ Q,
      (∫ y, (riemannianEDistOf ((X.term (nu n)).S.family.metric t)
        (Psi n x) y).toReal ^ 2
        ∂(conjugateKernelProbability (X.term (nu n)).S.family.metric (K (nu n))
          (hK (nu n)) (ha.trans ht.1) ht.2 hb (X.term (nu n)).basepoint :
          Measure (X.term (nu n)).M)) ≤ C := by
  let Dloc := RealTimeInterval.closed a b hab.le
  have hcar : Dloc.carrier ⊆ X.D.carrier := (Icc_subset_Icc ha hb).trans hcarrier
  have hreg : Dloc.regular ⊆ X.D.regular := (Ioo_subset_Ioo ha hb).trans hregular
  let Slocal (i : ℕ) := (X.term i).S.timeRestrict Dloc
  have hSlocal (i : ℕ) : IsSolutionOn (Slocal i) :=
    isSolutionOn_timeRestrict (X.term i).isSolution hcar hreg
  let Y := (X.atTime b).withFlow Slocal hSlocal
  let : ∀ i, CompactSpace (Y.term (nu i)).M :=
    fun i => inferInstanceAs (CompactSpace (X.term (nu i)).M)
  let : ∀ i, PreconnectedSpace (Y.term (nu i)).M :=
    fun i => inferInstanceAs (PreconnectedSpace (X.term (nu i)).M)
  let Phi : PointedCGHMaps Y P nu := PointedCGHMaps.ofCommonDomain Psi hsource hbase
  have hfull : ∀ n, Phi.source n = univ := hsource
  have hc : SourceSpacetimeConvergenceData Phi
      (Phi.fixedReferenceMetricData R G.base.metric) :=
    Phi.sourceSpacetimeConvergence_of_common_domain hfull R G.base.metric A hA hconv
  have hgLocal (i : ℕ) : MetricFamilyLocallySmoothOn
      (Y.term (nu i)).S.family.metric a b :=
    RicciFlow.Geometry.Metric.Family.LocallySmoothOn.mono (hg (nu i))
      (Icc_subset_Icc ha hb)
  have hKLocal (i : ℕ) :
      IsEvolvingHeatKernel (Y.term (nu i)).S.family.metric a b (K (nu i)) :=
    (hK (nu i)).restrict (hg (nu i)) ha hab hb
  obtain ⟨C, hC, hm⟩ := exists_uniform_kernel_secondMoment_bound_of_collar_convergence
    Phi R G.base.metric hc hab le_rfl le_rfl (Subset.refl _) (Subset.refl _)
    hgLocal hG.smoothMetric.metricTensor_cont (fun i => K (nu i)) hKLocal hQ
  exact ⟨C, hC, fun n t ht x hx => hm n t ht x hx⟩

end RicciFlow.Bamler.Regularity
