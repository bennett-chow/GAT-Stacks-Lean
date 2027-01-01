/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WindowChartLevelFlatSegmentSplit
import RicciFlow.Bamler.Structure.FlatIsometricChartChildren
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import DifferentialGeometry.Geometry.Metric.Distance.Basic
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Chart

/-! # (F-2a) a flat eikonal chart (job J432)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7140,
with the identities `eq_y_infty_identities` (line 5336). Target:
`WindowChartFlatEikonalBoundStatement` (`WindowChartLevelFlatSegmentSplit.lean:104`).

*Proof.*

* `exists_flatChart_iso`: the chart of `flatIsometricChart` (`g = Ψ^* δ`) restricted to a small
  Euclidean ball, as in `flatChartDistance_of_children`, keeps both `g = Ψ^* δ` and the equality
  of distances `d_g = d_Euclid` on its source.
* `eikonal_comp_symm`: if `g(∇h, ∇h) = 1` at `p = Ψ⁻¹ z`, then `h` is differentiable at `p`
  (otherwise `mfderiv h p = 0`, so `∇h = 0`), and for `v = dΨ⁻¹(u)`,
  `|dh(v)| = |g(∇h, v)| ≤ |∇h|_g |v|_g = |u|` (Cauchy–Schwarz and `g = Ψ^* δ`).
* `c.dim = 0`: the identities force `k = 0` (a unit vector in `ℝ⁰` does not exist); the chart
  is the manifold chart of `b`, whose source is a point.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology RealInnerProductSpace
universe u
namespace RicciFlow.Bamler.Structure

namespace WindowChartFlatEikonal

variable {d : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [T2Space M]

/-- **A flat chart that is both a Riemannian isometry and distance-Euclidean.** On a flat
Riemannian manifold every point lies in the source of a smooth chart `Ψ` with target a Euclidean
ball, `g = Ψ^* δ` on the source, and `d_g(y, y') = |Ψ y - Ψ y'|` on the source (the construction
of `flatChartDistance_of_children`, keeping the pointwise identity). -/
theorem exists_flatChart_iso [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))]
    (g : SmoothRiemannianMetric (𝓡 d) M) (hflat : ∀ x, metricRm04At g x = 0) (x₀ : M) :
    ∃ (Ψ : PartialDiffeomorph (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) M
        (EuclideanSpace ℝ (Fin d)) ∞) (r : ℝ),
      x₀ ∈ Ψ.source ∧ 0 < r ∧ Ψ.target = Metric.ball (Ψ x₀) r ∧
      (∀ y ∈ Ψ.source, ∀ y' ∈ Ψ.source, riemannianEDistOf g y y' = edist (Ψ y) (Ψ y')) ∧
      ∀ y ∈ Ψ.source, ∀ v w : TangentSpace (𝓡 d) y,
        g.inner y v w =
          @inner ℝ (EuclideanSpace ℝ (Fin d)) _
            (mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Ψ y v)
            (mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Ψ y w) := by
  obtain ⟨Ψ, hx₀, hiso⟩ := flatIsometricChart d M g hflat x₀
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
  refine ⟨Ψ', r, ⟨hx₀, Metric.mem_ball_self hr⟩, hr, rfl, ?_, fun y hy v w => hiso y hy.1 v w⟩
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

omit [T2Space M] in
/-- **Eikonal functions read in an isometric chart.** If `g = Ψ^* δ` on `Ψ.source` and
`g(∇h, ∇h) = 1` at `Ψ⁻¹ z`, `z ∈ Ψ.target`, then `h ∘ Ψ⁻¹` is differentiable at `z` with
`‖d(h ∘ Ψ⁻¹)(z)‖ ≤ 1`. Differentiability: off it `mfderiv h = 0`, so `∇h = 0`. Bound:
`|dh(v)| = |g(∇h, v)| ≤ |∇h|_g |v|_g = |u|` for `v = dΨ⁻¹(u)`. -/
theorem eikonal_comp_symm (g : SmoothRiemannianMetric (𝓡 d) M)
    (Ψ : PartialDiffeomorph (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) M
      (EuclideanSpace ℝ (Fin d)) ∞)
    (hiso : ∀ y ∈ Ψ.source, ∀ v w : TangentSpace (𝓡 d) y,
      g.inner y v w =
        @inner ℝ (EuclideanSpace ℝ (Fin d)) _
          (mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Ψ y v)
          (mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Ψ y w))
    (h : M → ℝ) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ Ψ.target)
    (hgrad : g.inner (Ψ.symm z) (gradientFun g h (Ψ.symm z)) (gradientFun g h (Ψ.symm z)) = 1) :
    DifferentiableAt ℝ (fun w => h (Ψ.symm w)) z ∧
      ‖fderiv ℝ (fun w => h (Ψ.symm w)) z‖ ≤ 1 := by
  have hmd : MDifferentiableAt (𝓡 d) 𝓘(ℝ, ℝ) h (Ψ.symm z) := by
    by_contra hn
    have h0 := gradientFun_eq_zero_of_mfderiv_eq_zero g h (mfderiv_zero_of_not_mdifferentiableAt hn)
    rw [h0] at hgrad
    simp at hgrad
  have hsymm : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) Ψ.symm z :=
    (Ψ.symm.mdifferentiableOn (by simp)).mdifferentiableAt (Ψ.open_target.mem_nhds hz)
  have hcomp : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, ℝ) (h ∘ Ψ.symm) z :=
    hmd.comp z hsymm
  refine ⟨mdifferentiableAt_iff_differentiableAt.1 hcomp, ?_⟩
  have hval : ∀ u : EuclideanSpace ℝ (Fin d), (fderiv ℝ (fun w => h (Ψ.symm w)) z u : ℝ) =
      (mfderiv (𝓡 d) 𝓘(ℝ, ℝ) h (Ψ.symm z)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) Ψ.symm z u) : ℝ) := by
    intro u
    have e1 := mfderiv_comp_apply z hmd hsymm u
    have e2 : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, ℝ) (h ∘ Ψ.symm) z u : ℝ) =
        fderiv ℝ (h ∘ Ψ.symm) z u := by
      rw [mfderiv_eq_fderiv]
      rfl
    exact e2.symm.trans e1
  have hpsrc : Ψ.symm z ∈ Ψ.source := Ψ.toOpenPartialHomeomorph.map_target hz
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  have hvv : g.inner (Ψ.symm z) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) Ψ.symm z u)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) Ψ.symm z u) = ‖u‖ ^ 2 := by
    rw [hiso _ hpsrc, FlatChartDist.mfderiv_comp_symm Ψ hz u]
    exact real_inner_self_eq_norm_sq u
  have hdv : g.inner (Ψ.symm z) (gradientFun g h (Ψ.symm z))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) Ψ.symm z u) =
      (mfderiv (𝓡 d) 𝓘(ℝ, ℝ) h (Ψ.symm z)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) Ψ.symm z u) : ℝ) := by
    rw [inner_gradientFun, mvfderiv_real_eq_mfderiv]
    rfl
  have hcs := SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq g (Ψ.symm z)
    (gradientFun g h (Ψ.symm z)) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) Ψ.symm z u)
  rw [hgrad, hvv, hdv, one_mul] at hcs
  rw [one_mul, Real.norm_eq_abs, hval u]
  exact abs_le_of_sq_le_sq hcs (norm_nonneg u)

end WindowChartFlatEikonal

/-- **(F-2a) a flat eikonal chart** (Bamler III line 7140, identities `eq_y_infty_identities`,
line 5336), with no remaining child. For `c.dim ≥ 1`, `exists_flatChart_iso` gives the chart and
`eikonal_comp_symm` the bound, using `g(∇u'_a, ∇u'_a) = 1` from `identities`. For `c.dim = 0` the
identities admit no coordinate (`k = 0`), and the manifold chart of `b` has a one-point source. -/
theorem windowChartFlatEikonalBound : WindowChartFlatEikonalBoundStatement.{u} := by
  intro I F k u' Ψ hS c τ hτ _ hτneg hflat b
  have hgrad : ∀ (a : Fin k) (p : c.Carrier),
      (c.metric τ).inner p
        (gradientFun (c.metric τ) (fun q => u' a (c.toSpaceTime (q, ⟨τ, hτ⟩))) p)
        (gradientFun (c.metric τ) (fun q => u' a (c.toSpaceTime (q, ⟨τ, hτ⟩))) p) = 1 := by
    intro a p
    have h := (hS.identities.1 c τ hτ hτneg).1 a a p
    exact h.trans (by simp)
  rcases Nat.eq_zero_or_pos c.dim with h0 | hpos
  · -- `c.dim = 0`: no unit gradient exists, and the chart of `b` has source `{b}`
    have hz : ∀ v : EuclideanSpace ℝ (Fin c.dim), v = 0 := fun v => by
      ext i
      exact absurd i.2 (by omega)
    have hk : ∀ a : Fin k, False := fun a => by
      have h := hgrad a b
      have hg0 : gradientFun (c.metric τ) (fun q => u' a (c.toSpaceTime (q, ⟨τ, hτ⟩))) b =
          (0 : TangentSpace (𝓡 c.dim) b) := hz _
      rw [hg0] at h
      simp at h
    refine ⟨DifferentialGeometry.PartialDiffeomorph.extChartAt (𝓡 c.dim) ∞ b, 1,
      mem_extChartAt_source b, one_pos, ?_, ?_, fun a => (hk a).elim⟩
    · intro z _
      have hzb : z = extChartAt (𝓡 c.dim) b b := (hz z).trans (hz _).symm
      rw [hzb]
      exact mem_extChartAt_target b
    · intro y hy y' hy'
      have hyy : y = y' := by
        have e1 := (extChartAt (𝓡 c.dim) b).left_inv hy
        have e2 := (extChartAt (𝓡 c.dim) b).left_inv hy'
        have e3 : extChartAt (𝓡 c.dim) b y = extChartAt (𝓡 c.dim) b y' :=
          (hz _).trans (hz _).symm
        rw [← e1, ← e2, e3]
      subst hyy
      rw [riemannianEDistOf_self, edist_self]
  · -- `c.dim ≥ 1`: the flat isometric chart and the eikonal bound
    have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    obtain ⟨Φ, r, hb, hr, htgt, hdist, hiso⟩ :=
      WindowChartFlatEikonal.exists_flatChart_iso (c.metric τ) hflat b
    refine ⟨Φ, r, hb, hr, htgt ▸ subset_rfl, hdist, fun a z hz => ?_⟩
    have hzt : z ∈ Φ.target := htgt ▸ hz
    exact WindowChartFlatEikonal.eikonal_comp_symm (c.metric τ) Φ hiso
      (fun q => u' a (c.toSpaceTime (q, ⟨τ, hτ⟩))) hzt (hgrad a _)

/-- **(P-a-1) over (F-2b) alone**, with (F-2a) proved (`windowChartFlatEikonalBound`). -/
theorem windowChartLevelFlatSegment_of_orbitDirection
    (hB : WindowChartFlatOrbitDirectionStatement.{u}) :
    WindowChartLevelFlatSegmentStatement.{u} :=
  windowChartLevelFlatSegment_of_leaves windowChartFlatEikonalBound hB

end RicciFlow.Bamler.Structure
