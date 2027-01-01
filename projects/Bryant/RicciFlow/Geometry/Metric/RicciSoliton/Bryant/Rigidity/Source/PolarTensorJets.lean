/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.PolarBounds
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.JetComposition

/-! # Substitution of tangential slots in fixed Cartesian tensor estimates

A bilinear tensor evaluated on projected slots is a finite sum of its genuine
Cartesian coefficients times smooth functions of the unit angle. This keeps the
order of the Ricci derivative required by the polar evolution unchanged. -/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint

local notation "L∞" => comap (norm : Cart → ℝ) atTop
local notation "D" => ℝ × Cart
local notation "e₄" => EuclideanSpace.basisFun (Fin 4) ℝ

/-- Finite expansion with the actual Euclidean orthonormal basis used by the chart. -/
theorem bilinear_eq_component_sum (B : CartesianBilinear) (v w : Cart) :
    B v w = ∑ i : Fin 4, ∑ j : Fin 4,
      (inner ℝ (e₄ i) v * inner ℝ (e₄ j) w) * B (e₄ i) (e₄ j) := by
  have eval (L : Cart →L[ℝ] ℝ) (u : Cart) :
      L u = ∑ i : Fin 4, inner ℝ (e₄ i) u * L (e₄ i) := by
    simpa only [map_sum, map_smul, smul_eq_mul] using (congrArg L ((e₄).sum_repr' u)).symm
  calc
    B v w = ∑ i : Fin 4, inner ℝ (e₄ i) v * B (e₄ i) w := eval (B.flip w) v
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [eval (B (e₄ i)) w, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

namespace NormalEndChart
local notation "I₄" => 𝓘(ℝ, Cart)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

theorem eventually_polar_regular (C : NormalEndChart g f) :
    ∀ᶠ x in L∞, C.start < (radialParameter x).1 ∧ (radialParameter x).2 ≠ 0 := by
  filter_upwards [tendsto_comap.eventually_gt_atTop C.start] with x hx
  have hn := norm_radialDirection (C.start_pos.trans hx)
  exact ⟨hx, norm_ne_zero_iff.mp (hn ▸ one_ne_zero)⟩

/-- Smoothness of the full polar pairing follows from fixed-component smoothness. -/
theorem polarPair_smoothAt (C : NormalEndChart g f) (B : Cart → CartesianBilinear)
    (hsB : ∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x => B x (e₄ i) (e₄ j)) C.chart.source)
    (v w : Cart) {p : D} (hs : C.start < p.1) (hy : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : D =>
      B (polarPoint z) (polarTangent z.2 v) (polarTangent z.2 w)) p := by
  simp_rw [bilinear_eq_component_sum (B (polarPoint _)) (polarTangent _ _) (polarTangent _ _)]
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  have hv := (polarTangent_smoothAt v hy).comp p contDiffAt_snd
  have hw := (polarTangent_smoothAt w hy).comp p contDiffAt_snd
  have hB := ((hsB i j).contDiffAt (C.chart.open_source.mem_nhds (C.polarPoint_mem hs hy))).comp p
    (polarPoint_smoothAt hy)
  exact ((contDiffAt_const.inner ℝ hv).mul (contDiffAt_const.inner ℝ hw)).mul hB

theorem polarPair_bounds (C : NormalEndChart g f) (B : Cart → CartesianBilinear)
    {n : ℕ} (hB : ∀ i j : Fin 4, JetBoundAlong id n (fun x => B x (e₄ i) (e₄ j)))
    (hsB : ∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x => B x (e₄ i) (e₄ j)) C.chart.source)
    (v w : Cart) : JetBoundAlong radialParameter n (fun p : D =>
      B (polarPoint p) (polarTangent p.2 v) (polarTangent p.2 w)) := by
  let term (i j : Fin 4) (p : D) :=
    (inner ℝ (e₄ i) (polarTangent p.2 v) * inner ℝ (e₄ j) (polarTangent p.2 w)) *
      B (polarPoint p) (e₄ i) (e₄ j)
  have hre : (fun p : D => B (polarPoint p) (polarTangent p.2 v) (polarTangent p.2 w)) =
      ∑ i, ∑ j, term i j := by
    funext p
    simp only [Finset.sum_apply]
    exact bilinear_eq_component_sum _ _ _
  have ht (a : Cart) (i : Fin 4) (p : D) (hy : p.2 ≠ 0) :
      ContDiffAt ℝ ∞ (fun z : D => inner ℝ (e₄ i) (polarTangent z.2 a)) p :=
    contDiffAt_const.inner ℝ ((polarTangent_smoothAt a hy).comp p contDiffAt_snd)
  have hm (i j : Fin 4) (p : D) (hp : C.start < p.1 ∧ p.2 ≠ 0) :
      ContDiffAt ℝ ∞ (fun z : D => B (polarPoint z) (e₄ i) (e₄ j)) p :=
    ((hsB i j).contDiffAt (C.chart.open_source.mem_nhds (C.polarPoint_mem hp.1 hp.2))).comp p
      (polarPoint_smoothAt hp.2)
  have hs (i j : Fin 4) (p : D) (hp : C.start < p.1 ∧ p.2 ≠ 0) :
      ContDiffAt ℝ ∞ (term i j) p := ((ht v i p hp.2).mul (ht w j p hp.2)).mul (hm i j p hp)
  have ha (a : Cart) (i : Fin 4) :
      JetBoundAlong radialParameter n (fun z : D => inner ℝ (e₄ i) (polarTangent z.2 a)) :=
    angularCoefficient_bounds _
      (fun y hy => contDiffAt_const.inner ℝ (polarTangent_smoothAt a hy)) n
  rw [hre]
  apply JetBoundAlong.finset_sum
  · intro i _
    filter_upwards [C.eventually_polar_regular] with x hx
    have he : (∑ j : Fin 4, term i j) = fun p => ∑ j : Fin 4, term i j p := by ext; simp
    rw [he]
    exact ContDiffAt.sum fun j _ => hs i j _ hx
  · intro i _
    apply JetBoundAlong.finset_sum
    · intro j _
      exact C.eventually_polar_regular.mono fun x hx => hs i j _ hx
    · intro j _
      have hab := (ha v i).bilinear (ha w j) (ContinuousLinearMap.mul ℝ ℝ)
        (C.eventually_polar_regular.mono fun x hx => ⟨ht v i _ hx.2, ht w j _ hx.2⟩)
      apply hab.bilinear (C.bounds_comp_polarPoint (hB i j) (hsB i j)) (ContinuousLinearMap.mul ℝ ℝ)
      exact C.eventually_polar_regular.mono fun x hx =>
        ⟨(ht v i _ hx.2).mul (ht w j _ hx.2), hm i j _ hx⟩

theorem polarGram_bounds [T2Space M] (C : NormalEndChart g f) {n : ℕ}
    (hG : JetBoundAlong id n C.gram) (v w : Cart) :
    JetBoundAlong radialParameter n (C.polarGram v w) := by
  let L (i j : Fin 4) := ((ContinuousLinearMap.apply ℝ ℝ) (e₄ j)).comp
    ((ContinuousLinearMap.apply ℝ (Cart →L[ℝ] ℝ)) (e₄ i))
  have hsrc := (tendsto_comap.eventually_gt_atTop C.start).mono fun x hx => (C.source_iff x).mpr hx
  apply C.polarPair_bounds C.gram _ _ v w
  · intro i j
    exact hG.clm (L i j) (hsrc.mono fun x hx =>
      C.gram_smooth.contDiffAt (C.chart.open_source.mem_nhds hx))
  · intro i j
    exact (L i j).contDiff.comp_contDiffOn C.gram_smooth

end NormalEndChart
end BryantBlueprint
