/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.CurvatureRadiusCollar
import RicciFlow.Bamler.Regularity.CommonDomainCurvatureRadius
import RicciFlow.Bamler.Regularity.EntropyConnectedCompactCapture
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel

/-!
# Actual canonical extraction and original-domain curvature collars

One canonical kernel on the full original domain is used for both entropy
extraction and the subsequent curvature radius. The fixed inverse core of the
same extraction produces radii on the entire captured closed ball, hence a
strict spatial collar and an extended time window. All extraction geometry is
retained with arbitrary strict spatial and time margins. The old quarter-radius
and half-time interface is a projection. No exhaustion or original-reference
entropy convergence is claimed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped ContDiff Topology ENNReal

namespace RicciFlow.Bamler.Regularity
universe u uE
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.t2 PointedFlowData.sigmaCompact PointedFlowData.t2TangentBundle

/-- Actual original-domain Ricci geometry, a curvature cylinder, and original
basepoint entropy tending to zero produce ONE connected extraction together
with a strictly enlarged curvature collar. The fixed-model universal epsilon precedes all
sequence geometry. Neither capture, shifted entropy convergence nor radii are
assumed. Every geometric conclusion of the connected extraction is retained. -/
theorem exists_canonical_buffered_connected_curvature_collar :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ (X : PointedRiemannianSeq.{u, uE, uE} 𝓘(ℝ, E)) {D : RealTimeInterval}
        (S : ∀ j, SolutionOn (I := 𝓘(ℝ, E)) (M := (X.obj j).M) D)
        (hS : ∀ j, IsSolutionOn (S j))
        (hcompact : ∀ j, CompactSpace (X.obj j).M)
        (hconn : ∀ j, ConnectedSpace (X.obj j).M)
        (hinterval : OrdConnected D.carrier),
        interior D.carrier ⊆ D.regular →
        ∀ (hflow : ∀ j, RicciFlow.Geometry.Flow.IsRicciFlowOn
          (S j).base.metric D.carrier),
        let K : ∀ j, KernelFunction (X.obj j).M := fun j =>
          let : CompactSpace (X.obj j).M := hcompact j
          let : ConnectedSpace (X.obj j).M := hconn j
          intervalHeatKernel (S j).base.metric hinterval (hflow j).metric_local_extension
        ∀ (a b s α t τ Rout Rmid A C σ θ : ℝ),
          Icc a b ⊆ D.carrier → a ≤ s → s < α → ∀ (hαt : α < t), t ≤ b →
          0 < τ → a ≤ t - τ → t - τ < σ → σ < θ → α < θ → θ < t →
          0 ≤ A → A < Rmid → Rmid < Rout → 0 < C →
          (∀ j, (S j).base.metric t = (X.obj j).metric) →
          (∀ᶠ j in atTop, ∀ v ∈ Icc s t,
            ∀ x ∈ riemannianClosedBallOf (X.obj j).metric (X.obj j).basepoint Rout,
              curvDerivNormSq 0 ((S j).base.metric v) x ≤ C ^ 2) →
          Tendsto (fun j =>
            let : CompactSpace (X.obj j).M := hcompact j
            pointedNashEntropy (S j).family.metric (K j) (t - τ) t (X.obj j).basepoint)
            atTop (𝓝 0) →
          let r := ε * Real.sqrt (θ - σ) / 2
          let d := curvatureRadiusCollarWidth (Module.finrank ℝ E) r θ t
          ∃ nu : ℕ → ℕ, StrictMono nu ∧
            ∃ P : PointedRiemannianManifold.{uE, uE, uE} 𝓘(ℝ, E), ConnectedSpace P.M ∧
              ∃ (Psi : ∀ n, PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) P.M (X.obj (nu n)).M ∞)
                (L : ℕ → SolutionOn (I := 𝓘(ℝ, E)) (M := P.M) D)
                (G : SolutionOn (I := 𝓘(ℝ, E)) (M := P.M)
                  (RealTimeInterval.closed α t (by linarith))) (core : Set P.M),
                (∀ n, (Psi n).source = univ) ∧
                (∀ n, Psi n P.basepoint = (X.obj (nu n)).basepoint) ∧
                (∀ n (x : P.M), Psi n x ∈ riemannianBallOf ((S (nu n)).base.metric t)
                  (X.obj (nu n)).basepoint Rmid) ∧
                (∀ n, IsSolutionOn (L n)) ∧ IsSolutionOn G ∧ G.base.metric t = P.metric ∧
                (∀ n v (x : P.M) (z w : TangentSpace 𝓘(ℝ, E) x),
                  ((L n).base.metric v).inner x z w = ((S (nu n)).base.metric v).inner
                    (Psi n x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Psi n) x z)
                    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Psi n) x w)) ∧
                (∀ W : Set P.M, IsCompact W → ∀ m : ℕ, ∀ δ : ℝ, 0 < δ →
                  ∃ N : ℕ, ∀ n ≥ N, ∀ v ∈ Icc α t,
                    metricDerivNormSupOn W m ((L n).base.metric v) (G.base.metric v)
                      P.metric < δ) ∧
                IsCompact core ∧ core.Nonempty ∧ P.basepoint ∈ core ∧
                (∀ n, ∀ y ∈ riemannianClosedBallOf ((S (nu n)).base.metric t)
                    (X.obj (nu n)).basepoint A,
                  y ∈ (Psi n).target ∧ (Psi n).symm y ∈ core ∧ Psi n ((Psi n).symm y) = y) ∧
                (∀ v ∈ Icc α t, ∀ x : P.M,
                  curvDerivNorm 0 (G.base.metric v) x ≤ C) ∧
                0 < r ∧ 0 < d ∧
                ∀ᶠ n in atTop,
                  (∀ v ∈ Icc θ t,
                    ∀ q ∈ riemannianClosedBallOf ((S (nu n)).base.metric t)
                        (X.obj (nu n)).basepoint A,
                      IsCurvatureRadius (S (nu n)) q v r) ∧
                  (∀ v ∈ D.carrier, v ∈ Icc (θ - r ^ 2) (t + r ^ 2) →
                    ∀ z ∈ riemannianBallOf ((S (nu n)).base.metric t)
                        (X.obj (nu n)).basepoint (A + d),
                      curvDerivNorm 0 ((S (nu n)).base.metric v) z ≤ r⁻¹ ^ 2) ∧
                  (∀ v ∈ D.carrier, v ∈ Icc (θ - r ^ 2) (t + r ^ 2) →
                    ∀ z ∈ riemannianClosedBallOf ((S (nu n)).base.metric t)
                        (X.obj (nu n)).basepoint (A + d / 2),
                      curvDerivNorm 0 ((S (nu n)).base.metric v) z ≤ r⁻¹ ^ 2 ∧
                      curvDerivNormSq 0 ((S (nu n)).base.metric v) z ≤ (r⁻¹ ^ 2) ^ 2) := by
  obtain ⟨ε₀, hε₀, hstep⟩ := exists_eventually_common_domain_curvatureRadius.{u, uE, uE, uE}
    (I := 𝓘(ℝ, E))
  let ε := min ε₀ 1
  have hε : 0 < ε := lt_min hε₀ zero_lt_one
  refine ⟨ε, hε, min_le_right _ _, ?_⟩
  intro X D S hS hcompact hconn hinterval hregular hflow K
    a b s α t τ Rout Rmid A C σ θ hcarrier has hsα hαt htb hτ hpast hρσ hσθ hαθ hθt
    hA hAR hmidR hC hterminal hcurv hN r d
  let : ∀ j, CompactSpace (X.obj j).M := hcompact
  let : ∀ j, ConnectedSpace (X.obj j).M := hconn
  have hst : s < t := hsα.trans hαt
  have hab : a < b := has.trans_lt (hst.trans_le htb)
  have hg (j : ℕ) : MetricFamilyLocallySmoothOn (S j).family.metric a b :=
    (hflow j).metric_local_extension.mono hcarrier
  have hK (j : ℕ) : IsEvolvingHeatKernelOn (S j).base.metric D.carrier (K j) :=
    isEvolvingHeatKernelOn_intervalHeatKernel (S j).base.metric hinterval
      (hflow j).metric_local_extension
  have hKslab (j : ℕ) : IsEvolvingHeatKernel (S j).family.metric a b (K j) :=
    hK j a b hab hcarrier
  have hregslab : Ioo a b ⊆ D.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr
      (Ioo_subset_Icc_self.trans hcarrier)).trans hregular
  have hNlower : ∀ᶠ j in atTop,
      -(1 : ℝ) ≤ pointedNashEntropy (S j).family.metric (K j) (t - τ) t (X.obj j).basepoint := by
    filter_upwards [hN.eventually (lt_mem_nhds (by norm_num : -(1 : ℝ) < 0))] with j hj
    exact hj.le
  obtain ⟨nu, hnu, P, hP, Psi, L, G, core, hsource, hbase, himage,
    hL, hG, hGt, hpull, hconv, hcore, hcorene, hcorebase, hcapture, hcurvlim⟩ :=
    exists_buffered_connected_local_flow_with_compact_capture_of_curvature_and_pointedNashEntropy
      X S hS hcompact hconn K hKslab hg hregslab hcarrier has hsα hαt htb hτ hpast
      hA hAR hmidR hC hterminal hcurv hNlower
  let : ConnectedSpace P.M := hP
  let Xflow := X.withFlow S hS
  let : ∀ j, CompactSpace (Xflow.term j).M := hcompact
  let : ∀ j, ConnectedSpace (Xflow.term j).M := hconn
  have hrad := hstep Xflow P nu hinterval hregular hflow
    a b α t (t - τ) σ θ (by linarith) htb hpast hρσ hσθ hαθ hθt
    hcarrier K hK Psi hsource hbase P.metric (by linarith) G hG
    (fun n v => (L n).base.metric v) hpull hconv (hN.comp hnu.tendsto_atTop) core hcore
  have hr : 0 < r := half_pos (mul_pos hε (Real.sqrt_pos.mpr (sub_pos.mpr hσθ)))
  have hd : 0 < d := curvatureRadiusCollarWidth_pos _ hr
  have hθcarrier : Icc θ t ⊆ D.carrier :=
    (Icc_subset_Icc (by linarith : a ≤ θ) htb).trans hcarrier
  have hθregular : Ioo θ t ⊆ D.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr
      (Ioo_subset_Icc_self.trans hθcarrier)).trans hregular
  refine ⟨nu, hnu, P, hP, Psi, L, G, core, hsource, hbase, himage,
    hL, hG, hGt, hpull, hconv, hcore, hcorene, hcorebase, hcapture, hcurvlim, hr, hd, ?_⟩
  filter_upwards [hrad] with n hn
  have hball : ∀ v ∈ Icc θ t,
      ∀ q ∈ riemannianClosedBallOf ((S (nu n)).base.metric t) (X.obj (nu n)).basepoint A,
        IsCurvatureRadius (S (nu n)) q v r := by
    intro v hv q hq
    obtain ⟨_, hqin, hqi⟩ := hcapture n q hq
    have hh := (hn v hv ((Psi n).symm q) hqin).2
    have hhsmall := hh.mono hr
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left ε₀ 1) (Real.sqrt_nonneg _)) (by norm_num))
    simpa only [hqi] using! hhsmall
  exact ⟨hball, curvDerivNorm_zero_le_on_enlarged_ball_of_curvatureRadius
    (S (nu n)) (hS (nu n)) (X.obj (nu n)).basepoint hθt.le hA hr
    hθcarrier hθregular hball,
    curvDerivNorm_zero_le_on_closed_collar_of_curvatureRadius
      (S (nu n)) (hS (nu n)) (X.obj (nu n)).basepoint hθt.le hA hr
      hθcarrier hθregular hball⟩


/-- Legacy quarter-radius and half-time interface, with its exact original contract. -/
theorem exists_canonical_connected_curvature_collar :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (X : PointedRiemannianSeq.{u, uE, uE} 𝓘(ℝ, E)) {D : RealTimeInterval}
        (S : ∀ j, SolutionOn (I := 𝓘(ℝ, E)) (M := (X.obj j).M) D)
        (hS : ∀ j, IsSolutionOn (S j))
        (hcompact : ∀ j, CompactSpace (X.obj j).M)
        (hconn : ∀ j, ConnectedSpace (X.obj j).M)
        (hinterval : OrdConnected D.carrier),
        interior D.carrier ⊆ D.regular →
        ∀ (hflow : ∀ j, RicciFlow.Geometry.Flow.IsRicciFlowOn
          (S j).base.metric D.carrier),
        let K : ∀ j, KernelFunction (X.obj j).M := fun j =>
          let : CompactSpace (X.obj j).M := hcompact j
          let : ConnectedSpace (X.obj j).M := hconn j
          intervalHeatKernel (S j).base.metric hinterval (hflow j).metric_local_extension
        ∀ (a b s t τ R A C σ θ : ℝ),
          Icc a b ⊆ D.carrier → a ≤ s → ∀ (hst : s < t), t ≤ b →
          0 < τ → a ≤ t - τ → t - τ < σ → σ < θ → (s + t) / 2 < θ → θ < t →
          0 ≤ A → A < R / 4 → 0 < C →
          (∀ j, (S j).base.metric t = (X.obj j).metric) →
          (∀ᶠ j in atTop, ∀ v ∈ Icc s t,
            ∀ x ∈ riemannianClosedBallOf (X.obj j).metric (X.obj j).basepoint R,
              curvDerivNormSq 0 ((S j).base.metric v) x ≤ C ^ 2) →
          Tendsto (fun j =>
            let : CompactSpace (X.obj j).M := hcompact j
            pointedNashEntropy (S j).family.metric (K j) (t - τ) t (X.obj j).basepoint)
            atTop (𝓝 0) →
          let r := ε * Real.sqrt (θ - σ) / 2
          let d := curvatureRadiusCollarWidth (Module.finrank ℝ E) r θ t
          ∃ nu : ℕ → ℕ, StrictMono nu ∧
            ∃ P : PointedRiemannianManifold.{uE, uE, uE} 𝓘(ℝ, E), ConnectedSpace P.M ∧
              ∃ (Psi : ∀ n, PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) P.M (X.obj (nu n)).M ∞)
                (L : ℕ → SolutionOn (I := 𝓘(ℝ, E)) (M := P.M) D)
                (G : SolutionOn (I := 𝓘(ℝ, E)) (M := P.M)
                  (RealTimeInterval.closed ((s + t) / 2) t (by linarith))) (core : Set P.M),
                (∀ n, (Psi n).source = univ) ∧
                (∀ n, Psi n P.basepoint = (X.obj (nu n)).basepoint) ∧
                (∀ n (x : P.M), Psi n x ∈ riemannianBallOf ((S (nu n)).base.metric t)
                  (X.obj (nu n)).basepoint (R / 4)) ∧
                (∀ n, IsSolutionOn (L n)) ∧ IsSolutionOn G ∧ G.base.metric t = P.metric ∧
                (∀ n v (x : P.M) (z w : TangentSpace 𝓘(ℝ, E) x),
                  ((L n).base.metric v).inner x z w = ((S (nu n)).base.metric v).inner
                    (Psi n x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Psi n) x z)
                    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Psi n) x w)) ∧
                (∀ W : Set P.M, IsCompact W → ∀ m : ℕ, ∀ δ : ℝ, 0 < δ →
                  ∃ N : ℕ, ∀ n ≥ N, ∀ v ∈ Icc ((s + t) / 2) t,
                    metricDerivNormSupOn W m ((L n).base.metric v) (G.base.metric v)
                      P.metric < δ) ∧
                IsCompact core ∧ core.Nonempty ∧ P.basepoint ∈ core ∧
                (∀ n, ∀ y ∈ riemannianClosedBallOf ((S (nu n)).base.metric t)
                    (X.obj (nu n)).basepoint A,
                  y ∈ (Psi n).target ∧ (Psi n).symm y ∈ core ∧ Psi n ((Psi n).symm y) = y) ∧
                (∀ v ∈ Icc ((s + t) / 2) t, ∀ x : P.M,
                  curvDerivNorm 0 (G.base.metric v) x ≤ C) ∧
                0 < r ∧ 0 < d ∧
                ∀ᶠ n in atTop,
                  (∀ v ∈ Icc θ t,
                    ∀ q ∈ riemannianClosedBallOf ((S (nu n)).base.metric t)
                        (X.obj (nu n)).basepoint A,
                      IsCurvatureRadius (S (nu n)) q v r) ∧
                  (∀ v ∈ D.carrier, v ∈ Icc (θ - r ^ 2) (t + r ^ 2) →
                    ∀ z ∈ riemannianBallOf ((S (nu n)).base.metric t)
                        (X.obj (nu n)).basepoint (A + d),
                      curvDerivNorm 0 ((S (nu n)).base.metric v) z ≤ r⁻¹ ^ 2) ∧
                  (∀ v ∈ D.carrier, v ∈ Icc (θ - r ^ 2) (t + r ^ 2) →
                    ∀ z ∈ riemannianClosedBallOf ((S (nu n)).base.metric t)
                        (X.obj (nu n)).basepoint (A + d / 2),
                      curvDerivNorm 0 ((S (nu n)).base.metric v) z ≤ r⁻¹ ^ 2 ∧
                      curvDerivNormSq 0 ((S (nu n)).base.metric v) z ≤ (r⁻¹ ^ 2) ^ 2) := by
  obtain ⟨ε, hε, _, h⟩ :=
    exists_canonical_buffered_connected_curvature_collar (E := E)
  refine ⟨ε, hε, ?_⟩
  intro X D S hS hcompact hconn hinterval hregular hflow K
    a b s t τ R A C σ θ hcarrier has hst htb hτ hpast hρσ hσθ hhalf hθt
    hA hAR hC hterminal hcurv hN
  have hR : 0 < R := by linarith only [hA, hAR]
  exact h X S hS hcompact hconn hinterval hregular hflow
    a b s ((s + t) / 2) t τ R (R / 4) A C σ θ hcarrier has
    (by linarith only [hst]) (by linarith only [hst]) htb hτ hpast hρσ hσθ hhalf hθt
    hA hAR (by linarith only [hR]) hC hterminal hcurv hN

end RicciFlow.Bamler.Regularity
