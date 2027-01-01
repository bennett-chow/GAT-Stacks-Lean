/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.FlatChartDistanceChildren
import DifferentialGeometry.Geometry.Metric.DistancePullback
import DifferentialGeometry.Geometry.Metric.RestrictionDistance
import DifferentialGeometry.Geometry.Measure.Area.ManifoldEuclidean
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open
import DifferentialGeometry.Topology.Manifold.OpenSubtype

/-! # (β1a-1a) flat charts are distance-Euclidean, over the isometric-chart child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7138.
`flatChartDistance_of_children` proves the frozen
`FlatChartDistanceStatement`
(`FlatIsometricActionGeneratorChildren.lean`) over (β1a-1a-i) `FlatIsometricChartStatement`
(`FlatChartDistanceChildren.lean`): a smooth chart `Ψ` with `g = Ψ^* δ`.

*Proof.* Let `U = Ψ.source` and `V = Ψ.target`.

* `Ψ : U → ℝ^d` is a local diffeomorphism with `Ψ^* δ = g`, so it does not increase lengths:
  `|Ψ y - Ψ y'| ≤ d_{g|U}(y, y')` (`edistOf_le_of_quad_of_localDiffeomorph`).
* `Ψ⁻¹ : V → M` is a local diffeomorphism with `(Ψ⁻¹)^* g = δ` (chain rule
  `dΨ ∘ dΨ⁻¹ = id`), so `d_g(Ψ⁻¹ a, Ψ⁻¹ b) ≤ d_{δ|V}(a, b)`.
* Near `x₀` and near `Ψ x₀` the restricted distances agree with the ambient ones
  (`exists_mem_nhds_riemannianEDistOf_restrictOpen_eq`), and `d_δ` is `edist`.

Restricting `Ψ` to the preimage of a small Euclidean ball `B(Ψ x₀, r)` inside both neighbourhoods
gives the chart, with convex target `B(Ψ x₀, r)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal NNReal Topology RealInnerProductSpace
universe u
namespace RicciFlow.Bamler.Structure

namespace FlatChartDist

variable {d : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [T2Space M]

/-- The Euclidean metric on `ℝ^d` evaluates to the inner product. -/
theorem std_inner (z v w : EuclideanSpace ℝ (Fin d)) :
    (Geometry.standardEuclideanMetric (EuclideanSpace ℝ (Fin d))).inner z v w = ⟪v, w⟫ :=
  rfl

omit [IsManifold (𝓡 d) ∞ M] [T2Space M] in
/-- `dΨ ∘ dΨ⁻¹ = id` on the chart target. -/
theorem mfderiv_comp_symm
    (Ψ : PartialDiffeomorph (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) M
      (EuclideanSpace ℝ (Fin d)) ∞)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ Ψ.target) (v : EuclideanSpace ℝ (Fin d)) :
    mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Ψ (Ψ.symm z)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) Ψ.symm z v) = v := by
  have hd : Ψ.toOpenPartialHomeomorph.MDifferentiable (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) :=
    ⟨Ψ.mdifferentiableOn (by simp), Ψ.symm.mdifferentiableOn (by simp)⟩
  exact congrArg (fun D => D v) (hd.comp_symm_deriv hz)

/-- The chart does not increase lengths: `|Ψ y - Ψ y'| ≤ d_{g|U}(y, y')`. -/
theorem edist_le_restrict (g : SmoothRiemannianMetric (𝓡 d) M)
    (Ψ : PartialDiffeomorph (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) M
      (EuclideanSpace ℝ (Fin d)) ∞)
    (hiso : ∀ y ∈ Ψ.source, ∀ v w : TangentSpace (𝓡 d) y,
      g.inner y v w =
        @inner ℝ (EuclideanSpace ℝ (Fin d)) _
          (mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Ψ y v)
          (mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Ψ y w))
    (x y : (⟨Ψ.source, Ψ.open_source⟩ : Opens M)) :
    edist (Ψ x) (Ψ y) ≤
      riemannianEDistOf (g.restrictOpen ⟨Ψ.source, Ψ.open_source⟩) x y := by
  have hloc : IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞
      (fun y : (⟨Ψ.source, Ψ.open_source⟩ : Opens M) => Ψ y) :=
    isLocalDiffeomorph_restrict_open _ (fun y => Ψ.isLocalDiffeomorphAt (I := 𝓡 d)
      (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) (n := ∞) y.2)
  have h := Geometry.Metric.edistOf_le_of_quad_of_localDiffeomorph
    (g.restrictOpen ⟨Ψ.source, Ψ.open_source⟩)
    (Geometry.standardEuclideanMetric (EuclideanSpace ℝ (Fin d))) _ hloc
    one_pos ?_ x y
  · rw [Geometry.riemannianEDistOf_standardEuclideanMetric, Real.sqrt_one, ENNReal.ofReal_one,
      one_mul] at h
    exact h
  · intro z v
    rw [one_mul, mfderiv_restrict_open]
    exact le_of_eq (hiso z z.2 v v).symm

omit [T2Space M] in
/-- The inverse chart does not increase lengths: `d_g(Ψ⁻¹ a, Ψ⁻¹ b) ≤ d_{δ|V}(a, b)`. -/
theorem le_restrict_euclidean (g : SmoothRiemannianMetric (𝓡 d) M)
    (Ψ : PartialDiffeomorph (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) M
      (EuclideanSpace ℝ (Fin d)) ∞)
    (hiso : ∀ y ∈ Ψ.source, ∀ v w : TangentSpace (𝓡 d) y,
      g.inner y v w =
        @inner ℝ (EuclideanSpace ℝ (Fin d)) _
          (mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Ψ y v)
          (mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Ψ y w))
    (a b : (⟨Ψ.target, Ψ.open_target⟩ : Opens (EuclideanSpace ℝ (Fin d)))) :
    riemannianEDistOf g (Ψ.symm a) (Ψ.symm b) ≤
      riemannianEDistOf
        ((Geometry.standardEuclideanMetric (EuclideanSpace ℝ (Fin d))).restrictOpen
          ⟨Ψ.target, Ψ.open_target⟩) a b := by
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) ∞
      (fun z : (⟨Ψ.target, Ψ.open_target⟩ : Opens (EuclideanSpace ℝ (Fin d))) =>
        Ψ.symm z) :=
    isLocalDiffeomorph_restrict_open _ (fun z => Ψ.symm.isLocalDiffeomorphAt
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) (J := 𝓡 d) (n := ∞) z.2)
  have h := Geometry.Metric.edistOf_le_of_quad_of_localDiffeomorph
    ((Geometry.standardEuclideanMetric (EuclideanSpace ℝ (Fin d))).restrictOpen
      ⟨Ψ.target, Ψ.open_target⟩) g _ hloc one_pos ?_ a b
  · rw [Real.sqrt_one, ENNReal.ofReal_one, one_mul] at h
    exact h
  · intro z v
    have hz : (z : EuclideanSpace ℝ (Fin d)) ∈ Ψ.target := z.2
    rw [mfderiv_restrict_open, SmoothRiemannianMetric.restrictOpen_inner,
      hiso (Ψ.symm z) (Ψ.toOpenPartialHomeomorph.map_target hz), one_mul]
    have hc := mfderiv_comp_symm Ψ hz v
    exact le_of_eq ((congrArg₂ (fun a b : EuclideanSpace ℝ (Fin d) => ⟪a, b⟫) hc hc).trans
      (std_inner _ _ _).symm)

end FlatChartDist

/-- **(β1a-1a) over (β1a-1a-i).** Flat charts are distance-Euclidean, given a smooth chart with
`g = Ψ^* δ` at every point. -/
theorem flatChartDistance_of_children (hchild : FlatIsometricChartStatement.{u}) :
    FlatChartDistanceStatement.{u} := by
  intro d _ M _ _ _ _ g hflat x₀
  obtain ⟨Ψ, hx₀, hiso⟩ := hchild d M g hflat x₀
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) M
  set e := Ψ.toOpenPartialHomeomorph with he
  set U : Opens M := ⟨Ψ.source, Ψ.open_source⟩ with hU
  set V : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Ψ.target, Ψ.open_target⟩ with hV
  set δ := Geometry.standardEuclideanMetric (EuclideanSpace ℝ (Fin d)) with hδ
  have hz₀ : Ψ x₀ ∈ Ψ.target := e.map_source hx₀
  obtain ⟨W₁, hW₁, hW₁eq⟩ :=
    Geometry.Metric.exists_mem_nhds_riemannianEDistOf_restrictOpen_eq g U ⟨x₀, hx₀⟩
  obtain ⟨W₂, hW₂, hW₂eq⟩ :=
    Geometry.Metric.exists_mem_nhds_riemannianEDistOf_restrictOpen_eq δ V ⟨Ψ x₀, hz₀⟩
  have hN : W₂ ∩ Ψ.target ∩ Ψ.symm ⁻¹' W₁ ∈ 𝓝 (Ψ x₀) := by
    refine inter_mem (inter_mem hW₂ (Ψ.open_target.mem_nhds hz₀)) ?_
    have hcont : ContinuousAt e.symm (Ψ x₀) := e.continuousAt_symm hz₀
    apply hcont.preimage_mem_nhds
    change W₁ ∈ 𝓝 (e.symm (e x₀))
    rw [e.left_inv hx₀]
    exact hW₁
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hN
  let Ψ' : PartialDiffeomorph (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) M
      (EuclideanSpace ℝ (Fin d)) ∞ :=
    { toFun := Ψ
      invFun := Ψ.symm
      source := Ψ.source ∩ Ψ ⁻¹' Metric.ball (Ψ x₀) r
      target := Metric.ball (Ψ x₀) r
      map_source' := fun _ hy => hy.2
      map_target' := fun z hz => by
        have hzt : z ∈ Ψ.target := (hball hz).1.2
        refine ⟨e.map_target hzt, ?_⟩
        change e (e.symm z) ∈ Metric.ball (Ψ x₀) r
        rw [e.right_inv hzt]
        exact hz
      left_inv' := fun _ hy => e.left_inv hy.1
      right_inv' := fun _ hz => e.right_inv (hball hz).1.2
      open_source := e.isOpen_inter_preimage Metric.isOpen_ball
      open_target := Metric.isOpen_ball
      contMDiffOn_toFun := Ψ.contMDiffOn.mono inter_subset_left
      contMDiffOn_invFun := Ψ.symm.contMDiffOn.mono fun _ hz => (hball hz).1.2 }
  refine ⟨Ψ', ⟨hx₀, Metric.mem_ball_self hr⟩, convex_ball _ _, ?_⟩
  intro y hy y' hy'
  have ha : Ψ y ∈ W₂ ∩ Ψ.target ∩ Ψ.symm ⁻¹' W₁ := hball hy.2
  have hb : Ψ y' ∈ W₂ ∩ Ψ.target ∩ Ψ.symm ⁻¹' W₁ := hball hy'.2
  have hyy : Ψ.symm (Ψ y) = y := e.left_inv hy.1
  have hyy' : Ψ.symm (Ψ y') = y' := e.left_inv hy'.1
  apply le_antisymm
  · have h1 := FlatChartDist.le_restrict_euclidean g Ψ hiso ⟨Ψ y, ha.1.2⟩ ⟨Ψ y', hb.1.2⟩
    rw [hW₂eq ⟨Ψ y, ha.1.2⟩ ⟨Ψ y', hb.1.2⟩ ha.1.1 hb.1.1,
      Geometry.riemannianEDistOf_standardEuclideanMetric] at h1
    change riemannianEDistOf g (Ψ.symm (Ψ y)) (Ψ.symm (Ψ y')) ≤ edist (Ψ y) (Ψ y') at h1
    rw [hyy, hyy'] at h1
    exact h1
  · have h2 := FlatChartDist.edist_le_restrict g Ψ hiso ⟨y, hy.1⟩ ⟨y', hy'.1⟩
    have hy₁ : y ∈ W₁ := by
      have := ha.2
      rwa [mem_preimage, hyy] at this
    have hy₁' : y' ∈ W₁ := by
      have := hb.2
      rwa [mem_preimage, hyy'] at this
    rw [hW₁eq ⟨y, hy.1⟩ ⟨y', hy'.1⟩ hy₁ hy₁'] at h2
    exact h2

end RicciFlow.Bamler.Structure
