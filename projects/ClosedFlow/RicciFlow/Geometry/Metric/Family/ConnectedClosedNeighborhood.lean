/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.ClosedNeighborhood
import RicciFlow.Topology.Manifold.ConnectedCoreNeighborhood
import RicciFlow.Geometry.Metric.ImmersionProduct
import DifferentialGeometry.Geometry.Metric.Family.Product
import DifferentialGeometry.Geometry.Metric.Family.Pullback
import DifferentialGeometry.Geometry.Metric.Family.Stationary
import DifferentialGeometry.Geometry.Metric.Euclidean

/-! # Connected compact metric families retaining the same connected core -/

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

omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem induced_metric_core_pullback
    {N : Type*} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (Fin (Module.finrank ℝ E) → ℝ) N]
    [IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) ∞ N]
    {j : N → M × ℝ}
    (hj : IsSmoothEmbedding 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ)
      (I.prod 𝓘(ℝ, ℝ)) ∞ j)
    (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N) (c : ℝ)
    (Φ : Diffeomorph I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) U V ∞)
    (hjΦ : ∀ x : U, j (Φ x).val = (x.val, c)) :
    Diffeomorph.pullbackMetricCross
      ((immersionInducedMetric (g.prod (euclideanMetric (E := ℝ)))
        hj.isImmersion).restrictOpen V) Φ = g.restrictOpen U := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [Diffeomorph.pullbackMetricCross_inner, SmoothRiemannianMetric.restrictOpen_inner,
    SmoothRiemannianMetric.restrictOpen_inner]
  have he : ContMDiff I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) ∞
      (fun x : U => (Φ x).val) := contMDiff_subtype_val.comp Φ.contMDiff
  have h := RicciFlow.Geometry.Metric.immersionInducedMetric_prod_inner_of_comp_eq_const
    g (euclideanMetric (E := ℝ)) hj.isImmersion he (Subtype.val : U → M) c hjΦ x v w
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

/-- Construct a compact family agreeing on one neighborhood of a compact core,
with the same quadratic derivative bound. The actual induced product metric is
retained in the conclusion for later projection and transport arguments. -/
theorem exists_connected_closed_metric_family_of_abs_deriv_le
    {K : Set M} (hK : IsCompact K) (hKconn : IsPreconnected K)
    (p : M) (hp : p ∈ K) {D : RealTimeInterval}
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
            CompactSpace N ∧ ConnectedSpace N ∧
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
  obtain ⟨N₀, tN₀, cN₀, hTN₀, hCN₀, mN₀, j₀, hj₀, c, U₀, V₀, hKU₀, Φ₀, hjΦ₀⟩ :=
    RicciFlow.Topology.Manifold.exists_closed_neighborhood_embedding (I := I) hK
  let := tN₀
  let := cN₀
  let := hTN₀
  let := hCN₀
  let := mN₀
  let q : N₀ := (Φ₀ ⟨p, hKU₀ hp⟩).val
  let N := connectedComponentOpen (I := 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ)) q
  obtain ⟨hCN, hconnN, U, hUU₀, hKU, V, Φ, hΦ⟩ :=
    RicciFlow.Topology.Manifold.exists_connected_core_neighborhood hKconn p hp
      U₀ V₀ hKU₀ Φ₀
  let : CompactSpace N := hCN
  let : ConnectedSpace N := hconnN
  let j : N → M × ℝ := j₀ ∘ Subtype.val
  have hj : IsSmoothEmbedding 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ)
      (I.prod 𝓘(ℝ, ℝ)) ∞ j := by
    refine ⟨isImmersion_of_injective_mfderiv (by simp)
      (hj₀.contMDiff.comp (contMDiff_subtype_val (n := ∞))) ?_,
      hj₀.isEmbedding.comp _root_.Topology.IsEmbedding.subtypeVal⟩
    intro x
    rw [mfderiv_comp x (hj₀.contMDiff.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)),
      mfderiv_subtype_val]
    change Function.Injective (fun v => mfderiv _ _ j₀ x.val v)
    exact hj₀.isImmersion.mfderiv_injective (by simp) x.val
  have hjΦ (x : U) : j (Φ x).val = (x.val, c) := by
    change j₀ ((Φ x).val : N₀) = _
    rw [hΦ x]
    exact hjΦ₀ ⟨x.val, hUU₀ x.property⟩
  let G := fun t => immersionInducedMetric ((g t).prod (euclideanMetric (E := ℝ)))
    hj.isImmersion
  have heuc : MetricFamilySmoothOn D (fun _ => euclideanMetric (E := ℝ)) :=
    metricFamilySmoothOn_stationary (euclideanMetric (E := ℝ)) D
  have hprod := hg.prod heuc
  have hG : MetricFamilySmoothOn D G :=
    hprod.of_pullback G j hj.isImmersion.contMDiff
      (fun t x v w => immersionInducedMetric_inner _ _ x v w)
  refine ⟨N, inferInstance, inferInstance, inferInstance, inferInstance,
    hCN, hconnN, j, hj, G, hG, fun _ => rfl, ?_, U, V, c, hKU, Φ, hjΦ, ?_⟩
  · intro r hr x v
    exact RicciFlow.Geometry.Metric.exists_derivWithin_immersionInducedMetric_prod_le
      g (euclideanMetric (E := ℝ)) hj.isImmersion hC hderiv hr x v
  · intro t
    exact induced_metric_core_pullback hj (g t) U V c Φ hjΦ
end RicciFlow.Geometry.Metric.Family
