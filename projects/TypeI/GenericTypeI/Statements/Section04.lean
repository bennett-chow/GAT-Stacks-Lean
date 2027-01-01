/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DGExt.Geometry.Flow.RicciFlow.Extension.Maximal.MaximalTime
public import DGExt.Geometry.Metric.SpaceOfMetrics.Defs
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance
public import DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.RHS.Defs

/-!
# Statement of Section 4 (`thm:access`, simultaneous regular-time perturbations)

This file defines:
- `IsRicciDeTurckWithBackground`: a smooth solution `G(t)` on `[0, t_*]` to the Ricci–DeTurck
  equation with a time-dependent background metric `g_bg(t)`, reusing DG's
  `DifferentialGeometry.RicciFlow.deTurckRicciRHS` (`paper/generic-type-i.tex`, lines 583,
  602–606);
- `ThmAccessStatement`: Theorem `thm:access` (`paper/generic-type-i.tex`, lines 585–593),
  simultaneous regular-time perturbations of `∫_M ψ_i R(G_b(t_*)) dV_{g(t_*)}`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace GenericTypeI

open Bundle MeasureTheory Set
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology BigOperators
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.SpaceOfMetrics
open DifferentialGeometry.Tensor.Coordinates

universe u

/-- A family `G : ℝ → SmoothRiemannianMetric I M` solves the Ricci–DeTurck equation on
`[0, t_star]` with time-dependent background `g_bg : ℝ → SmoothRiemannianMetric I M` and initial
metric `g_init` (`paper/generic-type-i.tex`, lines 583, 602–606):
- `0 < t_star`,
- `G 0 = g_init`,
- `G` is jointly smooth on `[0, t_star] × M` in chart Gram coordinates, and
- `∂_t G(t) = -2 Ric_{G(t)} + L_{W(G(t), g_bg(t))} G(t) = deTurckRicciRHS (g_bg t) (G t)` on
  `[0, t_star]`, reusing `DifferentialGeometry.RicciFlow.deTurckRicciRHS`. -/
structure IsRicciDeTurckWithBackground
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    (g_bg : ℝ → SmoothRiemannianMetric I M)
    (g_init : SmoothRiemannianMetric I M) (t_star : ℝ)
    (G : ℝ → SmoothRiemannianMetric I M) : Prop where
  time_pos : 0 < t_star
  start : G 0 = g_init
  jointSmooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => chartGramMatrix (I := I) (G p.1) x₀ p.2 i j)
      (Icc 0 t_star ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)
  pde : ∀ t ∈ Icc (0 : ℝ) t_star, ∀ (x : M) (v w : TangentSpace I x),
    HasDerivWithinAt (fun s : ℝ => (G s).inner x v w)
      (deTurckRicciRHS (I := I) (g_bg t) (G t) x v w) (Icc (0 : ℝ) t_star) t

private local instance : MeasurableSpace (EuclideanSpace ℝ (Fin 3)) := borel _

/-- Theorem `thm:access` (`paper/generic-type-i.tex`, lines 585–593): on a closed connected smooth
three-manifold `M` with initial metric `g0` and regular time `0 < t_* < T(g0)`, for any linearly
independent smooth test functions `ψ_1, ..., ψ_m` whose union of supports has complement with
nonempty interior, there exist smooth symmetric two-tensors `v_1, ..., v_m` and an open
neighborhood `U` of `0 ∈ ℝ^m` on which the time-dependent-background Ricci–DeTurck solution `G_b`
with background `g(t) = maximalFlowMetric g0 t` and initial metric `g0 + ∑ b_j v_j` exists uniquely
on `[0, t_*]`, and the observation map `b ↦ (∫_M ψ_i R(G_b(t_*)) dV_{g(t_*)})_{i=1}^m` is a
smooth local diffeomorphism at `0 ∈ ℝ^m` (`ContDiffOn ℝ ∞ obs U` on one open neighborhood `U` of
`0` with invertible Fréchet derivative at `0`). -/
def ThmAccessStatement : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
    [ConnectedSpace M],
    letI : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
      IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
        (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    letI : MeasurableSpace M := borel M
    ∀ (g0 : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (t_star : ℝ),
      0 < t_star → ENNReal.ofReal t_star < maximalTime g0.toMetric →
      ∀ (m : ℕ) (ψ : Fin m → C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), M; ℝ⟯),
        LinearIndependent ℝ (fun i => (ψ i : M → ℝ)) →
        (interior (⋃ i : Fin m, tsupport (ψ i))ᶜ).Nonempty →
        ∃ (v : Fin m → SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
          (U : Set (Fin m → ℝ)),
          IsOpen U ∧ (0 : Fin m → ℝ) ∈ U ∧
          ∃ (hpos : ∀ b ∈ U,
              IsPosDefTensor02 (g0.toSymmTensor02Field + ∑ j : Fin m, b j • v j))
            (G : (Fin m → ℝ) → ℝ → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M),
            (∀ (b : Fin m → ℝ) (hb : b ∈ U),
              IsRicciDeTurckWithBackground
                (fun t => maximalFlowMetric g0.toMetric t)
                ((g0.toSymmTensor02Field + ∑ j : Fin m, b j • v j).toSmoothRiemannianMetric
                  (hpos b hb))
                t_star (G b) ∧
              ∀ G', IsRicciDeTurckWithBackground
                (fun t => maximalFlowMetric g0.toMetric t)
                ((g0.toSymmTensor02Field + ∑ j : Fin m, b j • v j).toSmoothRiemannianMetric
                  (hpos b hb))
                t_star G' →
                ∀ t ∈ Icc (0 : ℝ) t_star, G' t = G b t) ∧
            let obs : (Fin m → ℝ) → (Fin m → ℝ) := fun b i =>
              ∫ x, ψ i x * metricScalarAt (G b t_star) x
                ∂riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M
                  (maximalFlowMetric g0.toMetric t_star)
            ContDiffOn ℝ (∞ : ℕ∞ω) obs U ∧
              ∃ L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ),
                HasFDerivAt obs (L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) 0

end GenericTypeI
