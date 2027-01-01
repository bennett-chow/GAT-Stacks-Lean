/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.SectionalClusterGeometry
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross

/-! The actual horizontal Hodge curvature operator, expressed by intrinsic
ambient Ricci and normal curvature contractions. This expression has no
orientation choice. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Bundle DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff BigOperators Matrix
namespace RicciFlow.VolumeDichotomy
private theorem hodge_ricci_algebra
    (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hF : ∀ a c d e, R a c d e = -R c a d e)
    (hL : ∀ a c d e, R a c d e = -R a c e d)
    (hP : ∀ a c d e, R a c d e = R d e a c) (i j : Fin 3) :
    R (Fin.succ (horizontalHodgePair i).1) (Fin.succ (horizontalHodgePair i).2)
        (Fin.succ (horizontalHodgePair j).2) (Fin.succ (horizontalHodgePair j).1) =
      ((∑ a, ∑ k, R k a a k) / 2 - ∑ k, R k 0 0 k) * (if i = j then 1 else 0) -
        (∑ k, R k i.succ j.succ k) + R 0 i.succ j.succ 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [horizontalHodgePair,Fin.sum_univ_succ] <;> grind only

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- In an actual orthonormal four-basis, the cyclic horizontal Hodge matrix is
`(S/2 − Ric(n,n)) Id − Ric_H`, where the horizontal Ricci contraction is
`Ric_H(u,w)=Ric(u,w)−Rm(n,u,w,n)`. All quantities use the same actual metric. -/
theorem pointwiseHorizontalHodgeMatrix_eq_horizontalRicci
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) (i j : Fin 3) :
    pointwiseHorizontalHodgeMatrix g x (fun k => b k.succ) i j =
      (metricScalarAt g x / 2 - ricciTensor g x (b 0) (b 0)) * (if i = j then 1 else 0) -
        ricciTensor g x (b i.succ) (b j.succ) +
          metricRm04 g x ![b 0,b i.succ,b j.succ,b 0] := by
  classical
  let R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun a b' c d =>
    metricRm04 g x ![b a,b b',b c,b d]
  let K := metricCurvatureSections g
  have hLower := rm04LowersRm13At_of_realizes g (metricCov g) (metricRm13 g) (metricRm04 g)
    K.rm13Realizes K.rm04Realizes x
  have hvec (u v w z : TangentSpace I x) : vec4 u v w z = ![u,v,w,z] := by
    funext k
    fin_cases k <;> rfl
  have hRic (a c : Fin 4) : ricciTensor g x (b a) (b c) = ∑ k, R k a c k := by
    have h := ricci_diag_eq_sum_rm04_diag_of_orthonormal g b
      (metricRicci g) (metricRm13 g) (metricRm04 g) K.ricciRealizes hLower hON a c
    simpa only [R,metricRicci_apply,metricRicciAt_apply_eq_ricciTensor,metricRm04_apply,hvec]
      using h
  have hS := metricScalarAt_eq_orthonormal_trace g x b hON
  have hA := mem_algebraicCurvatureTensorSubmodule.mp
    (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)
  have hstd (a c d e : Fin 4) :
      tensor04StandardAt (metricRm04At g x) (b a) (b c) (b d) (b e) = R a c d e := by
    change tensor04StandardAt (metricRm04At g x) (b a) (b c) (b d) (b e) =
      metricRm04 g x ![b a,b c,b d,b e]
    rw [metricRm04_apply]
    rfl
  have hF (a c d e : Fin 4) : R a c d e = -R c a d e := by
    simpa only [hstd] using hA.anti_first (b a) (b c) (b d) (b e)
  have hL (a c d e : Fin 4) : R a c d e = -R a c e d := by
    simpa only [hstd] using hA.anti_last (b a) (b c) (b d) (b e)
  have hP (a c d e : Fin 4) : R a c d e = R d e a c := by
    simpa only [hstd] using hA.pair_swap (b a) (b c) (b d) (b e)
  rw [hS]
  simp_rw [hRic]
  change R (Fin.succ (horizontalHodgePair i).1) (Fin.succ (horizontalHodgePair i).2)
      (Fin.succ (horizontalHodgePair j).2) (Fin.succ (horizontalHodgePair j).1) =
    ((∑ a, ∑ k, R k a a k) / 2 - ∑ k, R k 0 0 k) * (if i = j then 1 else 0) -
      (∑ k, R k i.succ j.succ k) + R 0 i.succ j.succ 0
  exact hodge_ricci_algebra R hF hL hP i j


end RicciFlow.VolumeDichotomy
