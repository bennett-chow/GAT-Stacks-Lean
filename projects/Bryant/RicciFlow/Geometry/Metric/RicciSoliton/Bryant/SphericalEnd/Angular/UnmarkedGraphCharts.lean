/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.UnmarkedMarking
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.UnmarkedGraphs

/-! # Genuine level charts induced by local cylindrical graphs

A single angular ball, smoothly parametrized by all of Euclidean space, fits
inside the common graph domain. Composing its graph with each ambient local
parametrization yields the marked-sphere charts at every prescribed center.
-/

open Manifold Set Metric Function
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Connection
open BryantBlueprint.SphericalEnd
noncomputable section
namespace BryantBlueprint.NormalEndChart

local notation "V₄" => Euc 4
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "V" => E₃ × ℝ
local notation "J" => 𝓘(ℝ, E₃ × ℝ)
local notation "I₄" => 𝓘(ℝ, V₄)
local notation "I₃" => 𝓡 3
local notation "S" => sphere (0 : V₄) 1
private local instance : Fact (Module.finrank ℝ V₄ = 3 + 1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

private def ballParam (r : ℝ) (hr : 0 < r) : PartialDiffeomorph I₃ I₃ E₃ E₃ ∞ where
  toPartialEquiv := (OpenPartialHomeomorph.univBall (0 : E₃) r).toPartialEquiv
  open_source := (OpenPartialHomeomorph.univBall _ _).open_source
  open_target := (OpenPartialHomeomorph.univBall _ _).open_target
  contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
  contMDiffOn_invFun := by
    rw [OpenPartialHomeomorph.univBall_target _ hr]
    exact OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn

/-- Return the actual level charts in the normal marking and a *single* smooth
angular reparametrization, independent of the sequence index. The geometric
input is the smooth immersion and local injectivity of the spatial charts
on the graph patch, together with the equation of each physical level. -/
theorem exists_marked_charts_of_cylindrical_graphs
    {D : Set V} (hD : IsOpen D) {F : ℕ → V → ℝ} (G : CenteredCylindricalGraphs F D)
    (s : ℕ → Ioi C.start) (q : ℕ → S)
    (φ : ℕ → V → M) (hφ : ∀ n, ContMDiffOn J I₄ ∞ (φ n) D)
    (hi : ∀ n, InjOn (φ n) D) (hd : ∀ n x, x ∈ D → Injective (mfderiv J I₄ (φ n) x))
    (hlevel : ∀ n x, x ∈ D → F n x = 0 → f (φ n x) = (s n : ℝ))
    (hcenter : ∀ n, φ n 0 = C.levelSphereMap (s n) (q n)) :
    ∃ b : E₃ → E₃, ContDiff ℝ ∞ b ∧ b 0 = 0 ∧ (∀ x, b x ∈ G.angular) ∧
      (∀ x, Injective (mfderiv I₃ I₃ b x)) ∧
      ∀ n, ∃ e : CenteredLevelChart (q (n + G.start)), ∀ x,
        C.levelSphereMap (s (n + G.start)) (e.chart x) = φ (n + G.start) (G.graph n (b x)) := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp G.open_angular 0 G.center_mem
  let e := ballParam r hr
  have hx (x : E₃) : x ∈ e.source := by
    change x ∈ (OpenPartialHomeomorph.univBall (0 : E₃) r).source
    rw [OpenPartialHomeomorph.univBall_source]
    exact mem_univ _
  have him (x : E₃) : e x ∈ G.angular := by
    apply hsub
    have hh := e.map_source (hx x)
    change e x ∈ (OpenPartialHomeomorph.univBall (0 : E₃) r).target at hh
    rwa [OpenPartialHomeomorph.univBall_target _ hr] at hh
  have he₀ : e 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero (0 : E₃) r
  have he : ContDiff ℝ ∞ e := OpenPartialHomeomorph.contDiff_univBall
  have hinj : Injective e := fun x y h => e.injOn (hx x) (hx y) h
  have heI (x : E₃) : Injective (mfderiv I₃ I₃ e x) :=
    ((e.isLocalDiffeomorphAt I₃ I₃ ∞ (hx x)).mfderivToContinuousLinearEquiv (by simp)).injective
  refine ⟨e, he, he₀, him, heI, ?_⟩
  intro n
  let graph := fun x : E₃ => G.graph n (e x)
  have hgraph : ContDiff ℝ ∞ graph := contDiff_iff_contDiffAt.mpr fun x =>
    ((G.graph_smooth n).contDiffAt (G.open_angular.mem_nhds (him x))).comp x he.contDiffAt
  have him' (x : E₃) : graph x ∈ D := G.graph_in_chart n (him x)
  let N := n + G.start
  let u := φ N ∘ graph
  have hu : ContMDiff I₃ I₄ ∞ u := fun x =>
    ((hφ N).contMDiffAt (hD.mem_nhds (him' x))).comp x hgraph.contMDiff.contMDiffAt
  have hgi : Injective graph := fun x y hxy => hinj (congrArg Prod.fst hxy)
  have hdi (x : E₃) : Injective (mfderiv I₃ J graph x) := by
    have hh : (mfderiv J I₃ Prod.fst (graph x)).comp (mfderiv I₃ J graph x) =
        mfderiv I₃ I₃ e x := by
      rw [← mfderiv_comp x differentiableAt_fst.mdifferentiableAt
        (hgraph.contMDiff.mdifferentiable (by simp) x)]
      rfl
    intro v w hv
    apply heI x
    exact (congrArg (fun L : TangentSpace I₃ x →L[ℝ] TangentSpace I₃ (e x) => L v) hh).symm.trans
      ((congrArg (mfderiv J I₃ Prod.fst (graph x)) hv).trans
        (congrArg (fun L : TangentSpace I₃ x →L[ℝ] TangentSpace I₃ (e x) => L w) hh))
  apply C.exists_centered_marking_of_level_immersion (s N).prop (q N) u hu
    (fun x y hh => hgi (hi N (him' x) (him' y) hh))
  · intro x
    change Injective (mfderiv I₃ I₄ (φ N ∘ graph) x)
    rw [mfderiv_comp x (((hφ N).contMDiffAt (hD.mem_nhds (him' x))).mdifferentiableAt (by simp))
      (hgraph.contMDiff.mdifferentiable (by simp) x)]
    exact (hd N _ (him' x)).comp (hdi x)
  · intro x
    exact hlevel N _ (him' x) (G.zero n (e x) (him x))
  · change φ N (e 0, G.height n (e 0)) = _
    rw [he₀, G.center]
    exact hcenter N

end BryantBlueprint.NormalEndChart
