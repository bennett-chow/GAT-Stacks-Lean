/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.ExactParallelSplitting
import DifferentialGeometry.Geometry.Flow.RicciFlow.Soliton.Classification
import DifferentialGeometry.Geometry.Metric.RicciSoliton.PotentialSplitting
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Operations

/-! # Classification of a complete four-dimensional shrinker with an exact direction

A given exact parallel unit field gives a global product even if the shrinker
is multiply connected. The logarithmic shrinker potential is a quadratic in
the line coordinate plus the potential of the complete three-dimensional
factor. The geometric alternatives for its normalized cover follow from
Ziyang Qin's formal three-dimensional classification.
-/
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace BryantBlueprint.SphericalEnd
universe u
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "D₃" => DifferentialGeometry.Topology.Morse.MorseModel 3
local notation "D₄" => DifferentialGeometry.Topology.Morse.MorseModel 4
local notation "J₃" => 𝓘(ℝ, D₃)
local notation "J₄" => 𝓘(ℝ, D₄)
private local instance : Fact (Module.finrank ℝ E₄ = 3 + 1) := ⟨by simp⟩
private local instance : Fact (Module.finrank ℝ E₃ = 2 + 1) := ⟨by simp⟩

/-- Covering alternatives for the actual normalized three-dimensional factor
metric, with equality of the normalized potentials included in the cover. -/
def HasClassifiedThreeCover {N : Type*} [TopologicalSpace N] [ChartedSpace D₃ N]
    [IsManifold J₃ ∞ N] [T2Space N] [SigmaCompactSpace N] (h : SmoothRiemannianMetric J₃ N)
    (b : C^∞⟮J₃, N; ℝ⟯) : Prop :=
  (∃ cover : E₃ → N, solitonModelCovering (euclideanMetric (E := E₃))
    (gaussianPotential (E := E₃)) h b cover) ∨
  (∃ cover : Metric.sphere (0 : E₄) 1 → N,
    solitonModelCovering roundThreeSphereShrinkerMetric roundThreeSphereShrinkerPotential
      h b cover) ∨
  ∃ cover : Metric.sphere (0 : E₃) 1 × ℝ → N,
    solitonModelCovering roundThreeCylinderShrinkerMetric roundThreeCylinderShrinkerPotential
      h b cover

/-- The complete factor, the isometry to the original metric before scaling,
and the two distinct normalizations of the potential. -/
structure ClassifiedShrinkerProduct {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (σ : ℝ) (hσ : 0 < σ) where
  Factor : Type u
  [topology : TopologicalSpace Factor]
  [charts : ChartedSpace D₃ Factor]
  [manifold : IsManifold J₃ ∞ Factor]
  [hausdorff : T2Space Factor]
  [sigmaCompact : SigmaCompactSpace Factor]
  [connected : ConnectedSpace Factor]
  metric : SmoothRiemannianMetric J₃ Factor
  complete : RiemannianMetricComplete metric
  productMap : (Factor × ℝ) ≃ₘ⟮(J₃).prod 𝓘(ℝ), I⟯ M
  isometry : Diffeomorph.pullbackMetricCross g productMap = metric.prod (euclideanMetric (E := ℝ))
  potential : C^∞⟮J₃, Factor; ℝ⟯
  center : ℝ
  separated : ∀ y s, f (productMap (y,s)) = potential y + (σ/4) * (s-center)^2
  shrinker : gradientRicciSoliton metric potential σ
  offset : ℝ
  classified : HasClassifiedThreeCover (scaleMetric σ hσ metric)
    (potential + ContMDiffMap.const (I := J₃) (I' := 𝓘(ℝ)) (n := ∞) offset)

/-- An exact parallel direction suffices for the complete smooth-slice part of
the BCDMZ reduction to the three-dimensional shrinking soliton classification. -/
theorem nonempty_classifiedShrinkerProduct_of_exact_parallel
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ D₄ H} [I.Boundaryless]
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (f : C^∞⟮I, M; ℝ⟯) {σ : ℝ} (hσ : 0 < σ) (hf : gradientRicciSoliton g f σ)
    (X : Cₛ^∞⟮I; D₄, (TangentSpace I : M → Type _)⟯)
    (hu : ∀ x, g.inner x (X x) (X x) = 1) (hp : ∀ x, LeviCivita g X x = 0)
    (b : C^∞⟮I, M; ℝ⟯)
    (hb : ∀ x (v : TangentSpace I x), mvfderiv I b x v = g.inner x (X x) v) :
    Nonempty (ClassifiedShrinkerProduct g f σ hσ) := by
  let p : M := Classical.arbitrary M
  obtain ⟨a,_,_,_,_,hc,hm,hsc,h,hh,D,_,_,hconn,hD⟩ :=
    RicciFlow.Geometry.exists_global_product_of_exact_parallel_unit_section (m := 3) (I := I)
      g hg X hu
      (fun x v => by rw [hp]; rfl) b b.contMDiff hb p
  let N := DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) a 0
  let : ChartedSpace D₃ N := hc
  let : IsManifold J₃ ∞ N := hm
  let : SigmaCompactSpace N := hsc
  let : ConnectedSpace N := hconn
  have hiso : Diffeomorph.pullbackMetricCross g D = h.prod (euclideanMetric (E := ℝ)) := by
    ext y u v
    obtain ⟨z,t⟩ := y
    obtain ⟨a,r⟩ := u
    obtain ⟨b,s⟩ := v
    have hline : (euclideanMetric (E := ℝ)).inner t r s = r * s := by
      change inner ℝ r s = r*s
      simp [mul_comm]
    exact (Diffeomorph.pullbackMetricCross_inner g D (z,t) (a,r) (b,s)).trans
      ((hD z t a b r s).trans ((congrArg (h.inner z a b + ·) hline.symm).trans
        (SmoothRiemannianMetric.prod_inner h (euclideanMetric (E := ℝ)) (z,t) (a,r) (b,s)).symm))
  have hprod := gradientRicciSoliton_pullbackCross hf D
  rw [hiso] at hprod
  obtain ⟨s,ψ,hs,hψ⟩ := gradientRicciSoliton_prod_real_line_potential_splitting hprod hσ
  obtain ⟨c,hn⟩ := gradientRicciSoliton_exists_normalized hh hψ hσ
  have hclass := normalizedGradientRicciSoliton_solitonModelCovering_trichotomy hn (by simp)
  exact ⟨⟨N,h,hh,D,hiso,ψ,s,fun y t => hs (y,t),hψ,c/σ,hclass⟩⟩

end BryantBlueprint.SphericalEnd
