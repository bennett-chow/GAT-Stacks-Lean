/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.CoordinateJetComparison
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.MovingChartDomain

/-! # Metric component estimates at moving chart points -/

noncomputable section
open Filter Set Manifold
open scoped Topology ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open BryantBlueprint
namespace BryantLaw

namespace MovingJetBound
variable {ι D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {L : Filter ι} {p : ι → D} {n : ℕ}

theorem mul {u v : ι → D → ℝ} (hu : MovingJetBound L p n u) (hv : MovingJetBound L p n v)
    (hs : ∀ᶠ i in L, ContDiffAt ℝ ∞ (u i) (p i) ∧ ContDiffAt ℝ ∞ (v i) (p i)) :
    MovingJetBound L p n (fun i x => u i x * v i x) :=
  hu.bilinear hv (ContinuousLinearMap.mul ℝ ℝ) hs

theorem comp_fixed {u : ι → D → E} {v : E → F} {y : E} (hu : MovingJetBound L p n u)
    (hs : ∀ᶠ i in L, ContDiffAt ℝ ∞ (u i) (p i))
    (hp : Tendsto (fun i => u i (p i)) L (𝓝 y)) (hv : ContDiffAt ℝ ∞ v y)
    (hv' : ∀ᶠ i in L, ContDiffAt ℝ ∞ v (u i (p i))) :
    MovingJetBound L p n (fun i => v ∘ u i) :=
  hu.comp (fixed hv hp) (hs.and hv')

theorem bilinearForm_of_components {G : ι → D → CartesianBilinear}
    (hs : ∀ᶠ i in L, ContDiffAt ℝ ∞ (G i) (p i))
    (h : ∀ v w : Cart, MovingJetBound L p n (fun i x => G i x v w)) :
    MovingJetBound L p n G := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  let A (j : Fin 4 × Fin 4) : CartesianBilinear →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (e j.2)).comp
      (ContinuousLinearMap.apply ℝ CartesianCovector (e j.1))
  apply of_components A _ hs (fun j => h (e j.1) (e j.2))
  intro Q hzero
  have he (i j : Fin 4) : Q (e i) (e j) = 0 := hzero (i,j)
  ext v w
  change Q v w = 0
  conv_lhs => rw [← e.sum_repr' v, ← e.sum_repr' w]
  simp [map_sum, map_smul, he]

end MovingJetBound
local notation "I₄" => 𝓘(ℝ, Cart)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

theorem polarGramModel_zero (C : NormalEndChart g f) (hround : C.UniformRoundLimit)
    (hscalar : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x))
      (comap (norm : Cart → ℝ) atTop) (𝓝 (3 / 2 : ℝ)))
    {ι : Type*} {L : Filter ι} {R t : ι → ℝ} {y : ι → Cart} {T : ℝ} {Y : Cart}
    (hR : Tendsto R L atTop) (ht : Tendsto t L (𝓝 T)) (hy : Tendsto y L (𝓝 Y))
    (hT : T < 1) (hY : Y ≠ 0) :
    MovingJetBound L y 0 (fun i => polarGramModel C (R i) (t i)) := by
  have hgood := eventually_moving_levels C hR ht hy hT hY (a := 0) (b := 2 - T)
    (sub_pos.mpr hT) (by linarith)
  apply MovingJetBound.bilinearForm_of_components
    (hgood.mono fun i hi => polarGramModel_smoothAt C hi.1 hi.2.1 hi.2.2.1)
  intro v w
  apply MovingJetBound.zero_iff.mpr
  have h := (tendsto_logPolarGram C hround hscalar hR ht hy (tendsto_const_nhds (x := v))
    (tendsto_const_nhds (x := w)) hT hY).norm
  exact ⟨_,(h.eventually (gt_mem_nhds (lt_add_one _))).mono fun i hi => by
    rw [polarGramModel_apply]; exact hi.le⟩

/-- An operator-norm bound for a Gram field gives one quadratic bound in every slot. -/
theorem gram_upper_of_zero {ι : Type*} {L : Filter ι} {p : ι → Cart}
    {G : ι → Cart → CartesianBilinear} (hG : MovingJetBound L p 0 G) :
    ∃ D : ℝ, ∀ᶠ i in L, ∀ v : Cart, G i (p i) v v ≤ D * ‖v‖ ^ 2 := by
  obtain ⟨D,hD⟩ := MovingJetBound.zero_iff.mp hG
  refine ⟨D,hD.mono fun i hi v => ?_⟩
  let H := G i (p i)
  calc H v v ≤ ‖H v v‖ := le_abs_self _
       _ ≤ ‖H v‖ * ‖v‖ := (H v).le_opNorm _
       _ ≤ (D * ‖v‖) * ‖v‖ := by gcongr; exact (H.le_opNorm _).trans (by gcongr)
       _ = _ := by ring

end BryantLaw
