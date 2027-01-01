/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.Manifold.ClosedNeighborhood
import RicciFlow.Geometry.Metric.ImmersionProduct
import DifferentialGeometry.Geometry.Metric.Family.Product
import DifferentialGeometry.Geometry.Metric.Family.Pullback
import DifferentialGeometry.Geometry.Metric.Family.Stationary
import DifferentialGeometry.Geometry.Metric.Euclidean

/-!
# Compact metric families agreeing near a prescribed compact core

The target is constructed, together with its topology, smooth structure, actual
product embedding and one fixed neighborhood diffeomorphism. Their composition
is the displayed constant-height graph, so projection returns the original point. Its metric family
is induced from the original family and the fixed Euclidean line. It has the
same joint regular-set smoothness, carrier continuity and nonnegative quadratic
within-time derivative bound. The neighborhood metrics agree for every time.

No completeness, connectedness, positive dimension or Ricci-flow equation is
assumed. The target may be disconnected. This theorem does not assert an
ordinary smooth extension past time endpoints, an inner-product model on the
finite-coordinate target, or any heat-kernel law.
-/

noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff

universe uM
namespace RicciFlow.Geometry.Metric.Family
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Construct a compact family agreeing on one neighborhood of a compact core,
with the same quadratic derivative bound. The actual induced product metric is
retained in the conclusion for later projection and transport arguments. -/
theorem exists_closed_metric_family_of_abs_deriv_le
    {K : Set M} (hK : IsCompact K) {D : RealTimeInterval}
    (g : ℝ → SmoothRiemannianMetric I M) (hg : MetricFamilySmoothOn D g)
    {C : ℝ} (hC : 0 ≤ C)
    (hderiv : ∀ r ∈ D.carrier, ∀ x : M, ∀ v : TangentSpace I x,
      ∃ d : ℝ, HasDerivWithinAt (fun t => (g t).inner x v v) d D.carrier r ∧
        |d| ≤ C * (g r).inner x v v) :
    ∃ (N : Type uM) (tN : TopologicalSpace N),
      let := tN
      ∃ cN : ChartedSpace (Fin (Module.finrank ℝ E) → ℝ) N,
        let := cN
        ∃ mN : IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) ∞ N,
          let := mN
          ∃ hTN : T2Space N,
            let := hTN
            CompactSpace N ∧
            ∃ (j : N → M × ℝ)
              (hj : IsSmoothEmbedding 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ)
                (I.prod 𝓘(ℝ, ℝ)) ∞ j)
              (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) N),
              MetricFamilySmoothOn D G ∧
              (∀ t, G t = immersionInducedMetric ((g t).prod (euclideanMetric (E := ℝ)))
                hj.isImmersion) ∧
              (∀ r ∈ D.carrier, ∀ x : N,
                ∀ v : TangentSpace 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) x,
                ∃ d : ℝ, HasDerivWithinAt (fun t => (G t).inner x v v) d D.carrier r ∧
                  |d| ≤ C * (G r).inner x v v) ∧
              ∃ (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N) (c : ℝ),
                K ⊆ U ∧ ∃ Φ : Diffeomorph I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) U V ∞,
                  (∀ x : U, j (Φ x).val = (x.val, c)) ∧
                  ∀ t, Diffeomorph.pullbackMetricCross ((G t).restrictOpen V) Φ =
                    (g t).restrictOpen U := by
  classical
  obtain ⟨N, tN, cN, hTN, hCN, mN, j, hj, c, U, V, hKU, Φ, hjΦ⟩ :=
    RicciFlow.Topology.Manifold.exists_closed_neighborhood_embedding (I := I) hK
  let := tN
  let := cN
  let := hTN
  let := hCN
  let := mN
  let G := fun t => immersionInducedMetric ((g t).prod (euclideanMetric (E := ℝ)))
    hj.isImmersion
  have heuc : MetricFamilySmoothOn D (fun _ => euclideanMetric (E := ℝ)) :=
    metricFamilySmoothOn_stationary (euclideanMetric (E := ℝ)) D
  have hprod := hg.prod heuc
  have hG : MetricFamilySmoothOn D G :=
    hprod.of_pullback G j hj.isImmersion.contMDiff
      (fun t x v w => immersionInducedMetric_inner _ _ x v w)
  refine ⟨N, tN, cN, mN, hTN, hCN, j, hj, G, hG, fun _ => rfl, ?_, U, V, c, hKU, Φ, hjΦ, ?_⟩
  · intro r hr x v
    exact RicciFlow.Geometry.Metric.exists_derivWithin_immersionInducedMetric_prod_le
      g (euclideanMetric (E := ℝ)) hj.isImmersion hC hderiv hr x v
  · intro t
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [Diffeomorph.pullbackMetricCross_inner, SmoothRiemannianMetric.restrictOpen_inner,
      SmoothRiemannianMetric.restrictOpen_inner]
    have he : ContMDiff I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) ∞
        (fun x : U => (Φ x).val) := contMDiff_subtype_val.comp Φ.contMDiff
    have h := RicciFlow.Geometry.Metric.immersionInducedMetric_prod_inner_of_comp_eq_const
      (g t) (euclideanMetric (E := ℝ)) hj.isImmersion he (Subtype.val : U → M) c hjΦ x v w
    have hd := mfderiv_comp x
      ((contMDiff_subtype_val (I := 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ))
        (U := V) (n := ∞)).mdifferentiableAt (by simp))
      (Φ.contMDiff.mdifferentiableAt (by simp))
    rw [mfderiv_subtype_val] at hd
    change mfderiv I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ)
        (fun x : U => (Φ x).val) x =
        mfderiv I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) Φ x at hd
    rw [hd, mfderiv_subtype_val] at h
    exact h
end RicciFlow.Geometry.Metric.Family
