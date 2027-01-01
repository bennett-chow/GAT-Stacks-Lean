/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Strain.Ricci

/-! # Divergence of the curvature tensor of a gradient soliton

This is the contracted second Bianchi argument used in the pinned foundation's weighted Ricci
equation, with the final curvature slot left free. It cancels the zeroth-order term
in the commutation of covariant differentiation with the drift Laplacian.
-/

noncomputable section
open Bundle Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle

namespace BryantBlueprint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Tensor.RicciIdentity

omit [I.Boundaryless] in
/-- Contract the derivative slot and the first curvature slot in the second Bianchi
identity. The two terms on the right are the indicated derivatives of Ricci. -/
theorem trace_nablaRm_fst_eq_nablaRic (g : SmoothRiemannianMetric I M)
    (x : M) {n : ℕ} (e : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (v w z : TangentSpace I x) :
    let D := totalNabla0SFun 4 (LeviCivita g) (metricRm04 g) x
    let B := totalNabla0SFun 2 (LeviCivita g) (metricRicci g) x
    (∑ i, D (vec5 (I := I) (e i) (e i) v w z)) =
      B (vec3 (I := I) z w v) - B (vec3 (I := I) w z v) := by
  classical
  let D := totalNabla0SFun 4 (LeviCivita g) (metricRm04 g) x
  let B := totalNabla0SFun 2 (LeviCivita g) (metricRicci g) x
  have hs : NablaRmSymmAt (I := I) D := levi_civita_covariant_riemann_symmetries g
  have hb : SecondBianchiAt (I := I) D := levi_civita_second_bianchi g
  have ht : NablaRicTraceAt e (identityInvMetric (Idx := Fin n)) D B :=
    levi_civita_covariant_ricci_eq_riemann_trace g e _ (metricInverseInBasis_of_orthonormal g e he)
  have traceRic (a b c : TangentSpace I x) :
      B (vec3 (I := I) a b c) = ∑ i, D (vec5 (I := I) a (e i) b c (e i)) := by
    simpa [identityInvMetric, diagonalInvMetric] using ht a b c
  dsimp only
  change _ = B _ - B _
  rw [traceRic, traceRic, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have b := hb (e i) w z (e i) v
  rw [← hs.2.2 (e i) (e i) v w z, hs.2.1 w (e i) z (e i) v,
    hs.1 w (e i) z (e i) v, hs.1 z (e i) w (e i) v] at b
  change D _ = D _ - D _
  linarith only [b]

/-- The curvature tensor of any gradient Ricci soliton has vanishing divergence with
respect to the weight `exp(-p)`. There is no curvature-sign hypothesis. -/
theorem gradientRicciSoliton_weighted_divergence_Rm {g : SmoothRiemannianMetric I M}
    {p : C^∞⟮I, M; ℝ⟯} {σ : ℝ} (h : gradientRicciSoliton g p σ)
    (x : M) {n : ℕ} (e : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (v w z : TangentSpace I x) :
    (∑ i, totalNabla0SFun 4 (LeviCivita g) (metricRm04 g) x
      (vec5 (I := I) (e i) (e i) v w z)) =
      metricRm04StandardAt g x (gradFun g p x) v w z := by
  rw [trace_nablaRm_fst_eq_nablaRic g x e he]
  have hc := gradientRicciSoliton_nablaRic_comm h x z w v
  have hd := differential1FormFun_eq_metric_dual_gradientFun g p x
  change duSec (I := I) p p.contMDiff x = _ at hd
  rw [hd] at hc
  let K := metricCurvatureSections g
  let G := gradFun g p x
  have hl := rm04LowersRm13At_of_realizes g (LeviCivita g) (metricRm13 g)
    (metricRm04 g) K.rm13Realizes K.rm04Realizes x z w v G
  have hp := rm04PairSymmAt_of_leviCivita_realizes g (metricRm04 g) K.rm04Realizes
    (x := x) z w v G
  have hi := rm04InputSkewAt_of_leviCivita_realizes g (metricRm04 g) K.rm04Realizes
    (x := x) G v z w
  have ho := rm04OutputSkewAt_of_leviCivita_realizes g (metricRm04 g) K.rm04Realizes
    (x := x) G v z w
  exact (hc.trans hl.symm).trans (hp.trans (hi.trans ((congrArg Neg.neg ho).trans (neg_neg _))))

end BryantBlueprint
