/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Bamler.Regularity.EntropyLocalCompactCapture
import RicciFlow.Geometry.Compactness.Pointed.ComponentCompactCapture
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph
import DifferentialGeometry.Topology.Manifold.ConnectedComponent
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.PartialDiffeomorph
import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.TensorConvergence

/-!
# Connected local flow extraction with fixed compact capture

Actual entropy and a larger curvature cylinder produce a connected common
source, closed-time flow convergence and a fixed compact inverse core. The
maps and single subsequence come from one nested local extraction. Restriction
to the outer basepoint component changes neither the source kernel nor its
reference time. The actual limit curvature retains the original coefficient.

No completeness or moment bound is assumed or asserted for the local limit.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold TopologicalSpace DifferentialGeometry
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

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private theorem subtype_trans_source
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace E N]
    (U : Opens M) (hU : Nonempty U)
    (F : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞)
    (hsource : (U : Set M) ⊆ F.source) :
    ((DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal U hU).trans F).source =
      univ := by
  ext x
  change (x ∈ (univ : Set U) ∧ x.val ∈ F.source) ↔ x ∈ (univ : Set U)
  simp only [mem_univ, true_and, iff_true]
  exact hsource x.property

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private theorem mfderiv_subtype_trans
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    (U : Opens M) (hU : Nonempty U)
    (F : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞)
    (hsource : (U : Set M) ⊆ F.source) (x : U) (v : TangentSpace 𝓘(ℝ, E) x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
      ((DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal U hU).trans F) x v =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F x.val v := by
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F ∘ (Subtype.val : U → M)) x v = _
  rw [mfderiv_comp_apply x (F.mdifferentiableAt (by simp) (hsource x.property))
    ((contMDiff_subtype_val (I := 𝓘(ℝ, E)) (U := U) (n := ∞)).mdifferentiable
      (by simp) x), mfderiv_subtype_val_apply]

/-- Original entropy and curvature produce a connected common-source flow
on any strictly buffered time slab and with arbitrary strictly nested terminal
radii. The same compact inverse core, maps, subsequence and actual limit flow
retain all geometry of the original connected extraction. -/
theorem
  exists_buffered_connected_local_flow_with_compact_capture_of_curvature_and_pointedNashEntropy
    (X : PointedRiemannianSeq.{u, uE, uE} 𝓘(ℝ, E)) {D : RealTimeInterval}
    (S : ∀ j : ℕ, SolutionOn (I := 𝓘(ℝ, E)) (M := (X.obj j).M) D)
    (hS : ∀ j, IsSolutionOn (S j))
    (hcompact : ∀ j, CompactSpace (X.obj j).M)
    (hconn : ∀ j, ConnectedSpace (X.obj j).M)
    {a b s α t τ Rout Rmid r C Y : ℝ}
    (K : ∀ j, KernelFunction (X.obj j).M)
    (hK : ∀ j, letI : CompactSpace (X.obj j).M := hcompact j;
      IsEvolvingHeatKernel (S j).family.metric a b (K j))
    (hg : ∀ j, MetricFamilyLocallySmoothOn (S j).family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hsα : s < α) (hαt : α < t) (htb : t ≤ b)
    (hτ : 0 < τ) (hpast : a ≤ t - τ)
    (hr : 0 ≤ r) (hrR : r < Rmid) (hmidR : Rmid < Rout) (hC : 0 < C)
    (hterminal : ∀ j, (S j).base.metric t = (X.obj j).metric)
    (hcurv : ∀ᶠ j in atTop, ∀ v ∈ Icc s t,
      ∀ x ∈ riemannianClosedBallOf (X.obj j).metric (X.obj j).basepoint Rout,
        curvDerivNormSq 0 ((S j).base.metric v) x ≤ C ^ 2)
    (hN : ∀ᶠ j in atTop,
      letI : CompactSpace (X.obj j).M := hcompact j;
      -Y ≤ pointedNashEntropy (S j).family.metric (K j) (t - τ) t (X.obj j).basepoint) :
    ∃ nu : ℕ → ℕ, StrictMono nu ∧
      ∃ P : PointedRiemannianManifold.{uE, uE, uE} 𝓘(ℝ, E), ConnectedSpace P.M ∧
        ∃ (Psi : ∀ n, PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) P.M (X.obj (nu n)).M ∞)
          (A : ℕ → SolutionOn (I := 𝓘(ℝ, E)) (M := P.M) D)
          (G : SolutionOn (I := 𝓘(ℝ, E)) (M := P.M)
            (RealTimeInterval.closed α t (by linarith))) (core : Set P.M),
          (∀ n, (Psi n).source = univ) ∧
          (∀ n, Psi n P.basepoint = (X.obj (nu n)).basepoint) ∧
          (∀ n (x : P.M), Psi n x ∈ riemannianBallOf ((S (nu n)).base.metric t)
            (X.obj (nu n)).basepoint (Rmid)) ∧
          (∀ n, IsSolutionOn (A n)) ∧ IsSolutionOn G ∧ G.base.metric t = P.metric ∧
          (∀ n v (x : P.M) (z w : TangentSpace 𝓘(ℝ, E) x),
            ((A n).base.metric v).inner x z w = ((S (nu n)).base.metric v).inner (Psi n x)
              (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Psi n) x z)
              (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Psi n) x w)) ∧
          (∀ W : Set P.M, IsCompact W → ∀ m : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
            ∃ N : ℕ, ∀ n ≥ N, ∀ v ∈ Icc α t,
              metricDerivNormSupOn W m ((A n).base.metric v) (G.base.metric v)
                P.metric < epsilon) ∧
          IsCompact core ∧ core.Nonempty ∧ P.basepoint ∈ core ∧
          (∀ n, ∀ y ∈ riemannianClosedBallOf ((S (nu n)).base.metric t)
              (X.obj (nu n)).basepoint r,
            y ∈ (Psi n).target ∧ (Psi n).symm y ∈ core ∧ Psi n ((Psi n).symm y) = y) ∧
          ∀ v ∈ Icc α t, ∀ x : P.M,
            curvDerivNorm 0 (G.base.metric v) x ≤ C := by
  classical
  let rcap := (r + Rmid) / 2
  have hrcap : r < rcap := by dsimp only [rcap]; linarith only [hrR]
  have hcapR : rcap < Rmid := by dsimp only [rcap]; linarith only [hrR]
  have hcap : 0 < rcap := hr.trans_lt hrcap
  obtain ⟨nu, hnu, Q, top, he⟩ :=
  exists_buffered_local_flow_limit_with_compact_capture_of_curvature_and_pointedNashEntropy
      X S hS hcompact hconn K hK hg hflow hcarrier has hsα hαt htb hτ hpast
      hcap.le hcapR hmidR hC hterminal hcurv hN
  let := top
  obtain ⟨charts, he⟩ := he
  let := charts
  obtain ⟨hman, he⟩ := he
  let := hman
  obtain ⟨hT2, he⟩ := he
  let := hT2
  obtain ⟨hSecond, gQ, V, U, q, Phi, Gseq, L, g, hV, _hU, hVU, hq, hsource,
    hbase, hcapture, hupper, _hterminalPull, _hterminalConv, hL, hinner,
    _hLterminal, hgt, hlimit, hconv, _hcore, _hcorene, _hinverse⟩ := he
  let := hSecond
  let : LocallyCompactSpace Q := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  let : SigmaCompactSpace Q := sigmaCompactSpace_of_locallyCompact_secondCountable
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) U.isOpen)
  let qU : U := ⟨q, hVU (subset_closure hq)⟩
  let O := connectedComponentOpen (I := 𝓘(ℝ, E)) qU
  let : SigmaCompactSpace O := (isClosed_connectedComponent (x := qU)).sigmaCompactSpace
  let : ConnectedSpace O := connectedComponentOpen_connectedSpace (I := 𝓘(ℝ, E)) qU
  have hUne : Nonempty U := ⟨qU⟩
  have hOne : Nonempty O := ⟨connectedComponentPoint (I := 𝓘(ℝ, E)) qU⟩
  have hUsrc (n : ℕ) : (U : Set Q) ⊆ (Phi n).source :=
    subset_closure.trans (hsource n)
  let F (n : ℕ) :=
    (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal U hUne).trans (Phi n)
  have hFsrc (n : ℕ) : (F n).source = univ :=
    subtype_trans_source U hUne (Phi n) (hUsrc n)
  let Psi (n : ℕ) :=
    (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal O hOne).trans (F n)
  have hOsrc (n : ℕ) : (O : Set U) ⊆ (F n).source := by
    rw [hFsrc]
    exact subset_univ _
  have hPsisrc (n : ℕ) : (Psi n).source = univ :=
    subtype_trans_source O hOne (F n) (hOsrc n)
  have hPsidiff (n : ℕ) (x : O) (z : TangentSpace 𝓘(ℝ, E) x) :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Psi n) x z =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Phi n) x.val.val z :=
    (mfderiv_subtype_trans O hOne (F n) (hOsrc n) x z).trans
      (mfderiv_subtype_trans U hUne (Phi n) (hUsrc n) x.val z)
  let P : PointedRiemannianManifold.{uE, uE, uE} 𝓘(ℝ, E) := {
    M := O
    topology := inferInstance
    charted := inferInstance
    smooth := inferInstance
    sigmaCompact := inferInstance
    t2 := inferInstance
    t2TangentBundle := inferInstance
    basepoint := connectedComponentPoint (I := 𝓘(ℝ, E)) qU
    metric := (gQ.restrictOpen U).restrictOpen O }
  let A (n : ℕ) := solutionOnRestrictOpen (L n) O
  let Glocal : SolutionOn (I := 𝓘(ℝ, E)) (M := U)
      (RealTimeInterval.closed α t (by linarith)) := {base.metric := g}
  let G := solutionOnRestrictOpen Glocal O
  let core : Set O := (fun z : O => z.val.val) ⁻¹' closure (V : Set Q)
  have hcomp (n : ℕ) :=
    DifferentialGeometry.PartialDiffeomorph.compact_core_in_component_of_ball_capture
      (Phi n) ((S (nu n)).base.metric t)
      V U q hq hV hVU (hUsrc n) hr hrcap (by
        rw [hbase n]
        intro y hy
        apply hcapture n
        change riemannianEDistOf ((S (nu n)).base.metric t)
          (X.obj (nu n)).basepoint y < ENNReal.ofReal rcap at hy
        change riemannianEDistOf ((S (nu n)).base.metric t)
          (X.obj (nu n)).basepoint y ≤ ENNReal.ofReal rcap
        exact hy.le)
  have hcore : IsCompact core := (hcomp 0).1
  have hcorebase : P.basepoint ∈ core := subset_closure hq
  have hcoreinverse (n : ℕ) (y : (X.obj (nu n)).M)
      (hy : y ∈ riemannianClosedBallOf ((S (nu n)).base.metric t)
        (X.obj (nu n)).basepoint r) :
      y ∈ (Psi n).target ∧ (Psi n).symm y ∈ core ∧ Psi n ((Psi n).symm y) = y := by
    have hy' : y ∈ riemannianClosedBallOf ((S (nu n)).base.metric t) (Phi n q) r := by
      rwa [hbase n]
    obtain ⟨_, z, hz, _, hzy⟩ := (hcomp n).2.2 y hy'
    have hzsource : z ∈ (Psi n).source := by rw [hPsisrc]; trivial
    have hvalue : Psi n z = y := hzy
    have hinv : (Psi n).symm y = z := by
      rw [← hvalue]
      exact (Psi n).left_inv hzsource
    refine ⟨hvalue ▸ (Psi n).map_source hzsource, ?_, ?_⟩
    · rw [hinv]
      exact hz
    · rw [hinv]
      exact hvalue
  have hcurvlim : ∀ v ∈ Icc α t, ∀ x : U,
      curvDerivNorm 0 (g v) x ≤ C := by
    intro v hv x
    have hc : MetricCPConvergenceOn {x} 2 (fun n => (L n).base.metric v)
        (g v) (gQ.restrictOpen U) := by
      intro epsilon hepsilon
      obtain ⟨N, hN⟩ := hconv {x} isCompact_singleton 2 epsilon hepsilon
      exact ⟨N, fun n hn => hN n hn v hv⟩
    apply le_of_tendsto (hc.tendsto_curvDerivNorm_zero isCompact_singleton (mem_singleton x))
    filter_upwards [hnu.tendsto_atTop.eventually hcurv] with n hn
    rw [curvDerivNorm_eq_of_partialDiffeomorph_restriction (Phi n) U (hUsrc n)
      ((L n).base.metric v) ((S (nu n)).base.metric v) (hinner n v) 0 x]
    have hxR : Phi n x ∈ riemannianClosedBallOf (X.obj (nu n)).metric
        (X.obj (nu n)).basepoint Rout := by
      have hx := hupper n ⟨x.val, subset_closure x.property, rfl⟩
      rw [hterminal] at hx
      change riemannianEDistOf (X.obj (nu n)).metric (X.obj (nu n)).basepoint
        (Phi n x) < ENNReal.ofReal (Rmid) at hx
      exact hx.le.trans (ENNReal.ofReal_le_ofReal hmidR.le)
    exact Real.sqrt_le_iff.mpr ⟨hC.le, hn v ⟨hsα.le.trans hv.1, hv.2⟩ (Phi n x) hxR⟩
  refine ⟨nu, hnu, P, inferInstanceAs (ConnectedSpace O), Psi, A, G, core,
    hPsisrc, (fun n => hbase n), ?_, (fun n => isSolutionOn_restrictOpen (L n) (hL n) O),
    isSolutionOn_restrictOpen Glocal hlimit O, ?_, ?_, ?_, hcore,
    ⟨P.basepoint, hcorebase⟩, hcorebase, hcoreinverse, ?_⟩
  · intro n x
    exact hupper n ⟨x.val.val, subset_closure x.val.property, rfl⟩
  · change (g t).restrictOpen O = (gQ.restrictOpen U).restrictOpen O
    rw [hgt]
  · intro n v x z w
    rw [hPsidiff, hPsidiff]
    exact hinner n v x.val z w
  · intro W hW m epsilon hepsilon
    obtain ⟨N, hN⟩ := hconv (Subtype.val '' W) (hW.image continuous_subtype_val)
      m epsilon hepsilon
    refine ⟨N, fun n hn v hv => ?_⟩
    change metricDerivNormSupOn W m (((L n).base.metric v).restrictOpen O)
      ((g v).restrictOpen O) ((gQ.restrictOpen U).restrictOpen O) < epsilon
    rw [metricDerivNormSupOn_restrictOpen]
    exact hN n hn v hv
  · intro v hv x
    change curvDerivNorm 0 ((g v).restrictOpen O) x ≤ C
    rw [curvDerivNorm_restrictOpen]
    exact hcurvlim v hv x.val


/-- Original entropy and curvature produce a connected common-source flow
with one fixed compact inverse core for the prescribed terminal closed ball.
The source manifolds and extracted model may have different universes. Every
pullback uses the same displayed map and original subsequence, at all real
times; convergence and the limit equation use the closed later half-window. -/
theorem
  exists_connected_local_flow_with_compact_capture_of_curvature_and_pointedNashEntropy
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
          ∀ v ∈ Icc ((s + t) / 2) t, ∀ x : P.M,
            curvDerivNorm 0 (G.base.metric v) x ≤ C := by
  have hR : 0 < R := by linarith only [hr, hrR]
  exact
    exists_buffered_connected_local_flow_with_compact_capture_of_curvature_and_pointedNashEntropy
    X S hS hcompact hconn K hK hg hflow hcarrier has
    (by linarith only [hst] : s < (s + t) / 2)
    (by linarith only [hst] : (s + t) / 2 < t) htb hτ hpast hr hrR
    (by linarith only [hR] : R / 4 < R) hC hterminal hcurv hN

end RicciFlow.Bamler.Regularity
