/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Bamler.Regularity.EntropyConnectedCompactCapture
import RicciFlow.Bamler.Regularity.CommonDomainCollarMoments

/-!
# Original kernel moments on captured terminal balls

One connected local extraction supplies a fixed compact inverse core. Actual
common-domain convergence gives one all-index moment bound on this core,
and the literal inverse identities transfer it to the captured terminal
closed ball. The original full kernel and reference time remain unchanged.
The common local limit need not be complete.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal

universe u uE
namespace RicciFlow.Bamler.Regularity
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.t2 PointedFlowData.sigmaCompact PointedFlowData.t2TangentBundle

/-- Original entropy and curvature yield the full connected local geometry,
a fixed compact inverse core, and one bound for all original-kernel second
moments about points in the captured terminal closed ball. The moment bound
holds for every selected index, including the finite prefix, and through
the terminal Dirac face of the same closed later half-window. -/
theorem
  exists_connected_local_flow_with_captured_collar_moments_of_curvature_and_pointedNashEntropy
    (X : PointedRiemannianSeq.{u, uE, uE} 𝓘(ℝ, E)) {D : RealTimeInterval}
    (S : ∀ j : ℕ, SolutionOn (I := 𝓘(ℝ, E)) (M := (X.obj j).M) D)
    (hS : ∀ j, IsSolutionOn (S j))
    (hcompact : ∀ j, CompactSpace (X.obj j).M)
    (hconn : ∀ j, ConnectedSpace (X.obj j).M)
    {a b s t τ R r C Y : ℝ}
    (K : ∀ j, KernelFunction (X.obj j).M)
    (hK : ∀ j, letI : CompactSpace (X.obj j).M := hcompact j;
      IsEvolvingHeatKernel (S j).family.metric a b (K j))
    (hg : ∀ j, MetricFamilyLocallySmoothOn (S j).family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hτ : 0 < τ) (hpast : a ≤ t - τ)
    (hr : 0 ≤ r) (hrR : r < R / 4) (hC : 0 < C)
    (hterminal : ∀ j, (S j).base.metric t = (X.obj j).metric)
    (hcurv : ∀ᶠ j in atTop, ∀ v ∈ Icc s t,
      ∀ x ∈ riemannianClosedBallOf (X.obj j).metric (X.obj j).basepoint R,
        curvDerivNormSq 0 ((S j).base.metric v) x ≤ C ^ 2)
    (hN : ∀ᶠ j in atTop,
      letI : CompactSpace (X.obj j).M := hcompact j;
      -Y ≤ pointedNashEntropy (S j).family.metric (K j) (t - τ) t (X.obj j).basepoint) :
    ∃ nu : ℕ → ℕ, StrictMono nu ∧
      ∃ P : PointedRiemannianManifold.{uE, uE, uE} 𝓘(ℝ, E), ConnectedSpace P.M ∧
        ∃ (Psi : ∀ n, PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) P.M (X.obj (nu n)).M ∞)
          (A : ℕ → SolutionOn (I := 𝓘(ℝ, E)) (M := P.M) D)
          (G : SolutionOn (I := 𝓘(ℝ, E)) (M := P.M)
            (RealTimeInterval.closed ((s + t) / 2) t (by linarith))) (core : Set P.M),
          (∀ n, (Psi n).source = univ) ∧
          (∀ n, Psi n P.basepoint = (X.obj (nu n)).basepoint) ∧
          (∀ n (x : P.M), Psi n x ∈ riemannianBallOf ((S (nu n)).base.metric t)
            (X.obj (nu n)).basepoint (R / 4)) ∧
          (∀ n, IsSolutionOn (A n)) ∧ IsSolutionOn G ∧ G.base.metric t = P.metric ∧
          (∀ n v (x : P.M) (z w : TangentSpace 𝓘(ℝ, E) x),
            ((A n).base.metric v).inner x z w = ((S (nu n)).base.metric v).inner (Psi n x)
              (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Psi n) x z)
              (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Psi n) x w)) ∧
          (∀ W : Set P.M, IsCompact W → ∀ m : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
            ∃ N : ℕ, ∀ n ≥ N, ∀ v ∈ Icc ((s + t) / 2) t,
              metricDerivNormSupOn W m ((A n).base.metric v) (G.base.metric v)
                P.metric < epsilon) ∧
          IsCompact core ∧ core.Nonempty ∧ P.basepoint ∈ core ∧
          (∀ n, ∀ y ∈ riemannianClosedBallOf ((S (nu n)).base.metric t)
              (X.obj (nu n)).basepoint r,
            y ∈ (Psi n).target ∧ (Psi n).symm y ∈ core ∧ Psi n ((Psi n).symm y) = y) ∧
          (∀ v ∈ Icc ((s + t) / 2) t, ∀ x : P.M,
            curvDerivNorm 0 (G.base.metric v) x ≤ C) ∧
          ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ∀ v ∈ Icc ((s + t) / 2) t,
            ∀ y ∈ riemannianClosedBallOf ((S (nu n)).base.metric t)
                (X.obj (nu n)).basepoint r,
              letI : MeasurableSpace (X.obj (nu n)).M := borel (X.obj (nu n)).M;
              letI : BorelSpace (X.obj (nu n)).M := ⟨rfl⟩;
              (∫ z, (riemannianEDistOf ((S (nu n)).family.metric v) y z).toReal ^ 2
                ∂conjugateKernelMeasure (S (nu n)).family.metric (K (nu n)) t
                  (X.obj (nu n)).basepoint v) ≤ B := by
  obtain ⟨nu, hnu, P, hP, Psi, A, G, core, hsource, hbase, himage,
    hA, hG, hGt, hpull, hconv, hcore, hcorene, hcorebase, hcapture, hcurvlim⟩ :=
    exists_connected_local_flow_with_compact_capture_of_curvature_and_pointedNashEntropy
      X S hS hcompact hconn K hK hg hflow hcarrier has hst htb hτ hpast hr hrR hC
      hterminal hcurv hN
  let : ConnectedSpace P.M := hP
  let Yflow := X.withFlow S hS
  let : ∀ j, CompactSpace (Yflow.term j).M := fun j => hcompact j
  let : ∀ j, PreconnectedSpace (Yflow.term j).M :=
    fun j => (hconn j).toPreconnectedSpace
  obtain ⟨B, hB, hm⟩ :=
    exists_uniform_kernel_secondMoment_bound_of_common_domain_convergence
      (X := Yflow) (P := P) (nu := nu)
      (by linarith : (s + t) / 2 < t) (by linarith : a ≤ (s + t) / 2) htb
      hcarrier hflow hg K hK Psi hsource hbase P.metric G hG
      (fun n v => (A n).base.metric v) hpull hconv hcore
  refine ⟨nu, hnu, P, hP, Psi, A, G, core, hsource, hbase, himage,
    hA, hG, hGt, hpull, hconv, hcore, hcorene, hcorebase, hcapture, hcurvlim,
    B, hB, ?_⟩
  intro n v hv y hy
  let : MeasurableSpace (X.obj (nu n)).M := borel (X.obj (nu n)).M
  let : BorelSpace (X.obj (nu n)).M := ⟨rfl⟩
  have hc := hcapture n y hy
  have he := hm n v hv ((Psi n).symm y) hc.2.1
  change (∫ z, (riemannianEDistOf ((S (nu n)).family.metric v)
    (Psi n ((Psi n).symm y)) z).toReal ^ 2
      ∂conjugateKernelMeasure (S (nu n)).family.metric (K (nu n)) t
        (X.obj (nu n)).basepoint v) ≤ B at he
  rwa [hc.2.2] at he

end RicciFlow.Bamler.Regularity
