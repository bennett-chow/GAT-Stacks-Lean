/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalPositivity.Spatial

/-! # Persistence of positivity using a compact comparison region

The local barrier comparison follows DifferentialGeometry's initial-data argument, using the
compact support of a bump function rather than compactness of the ambient manifold.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `terminal_positive_at_of_initial_positive` from private
`scalar_dirichlet_solution_positive_at_terminal_time_of_initial_point` and
`scalar_dirichlet_solution_lower_bound_of_spatial_barrier` in
`Analysis/Parabolic/MaximumPrinciple/InitialData.lean`. Changes: the barrier comparison (half the
initial value, DifferentialGeometry's spatial barrier, comparison of u with e^{−Ct} b) is followed
without compactness of the manifold or a Dirichlet boundary, for a supersolution assumed
nonnegative in place of a solution; the comparison runs on the compact support of a bump function
at c, through DifferentialGeometry's `strict_barrier_compact`, with no reaction term, and concludes
positivity at c only; the proof text is rewritten.
-/
set_option autoImplicit false
noncomputable section
open Bundle Filter Set Manifold DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open SmoothBumpFunction
open scoped Manifold ContDiff Topology Pointwise
namespace RicciFlow.Analysis.Parabolic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A positive initial value remains positive at the same point at terminal time.
The comparison is supported in a compact neighborhood, without global bounds. -/
theorem terminal_positive_at_of_initial_positive
    [I.Boundaryless]
    [T2Space M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {T : Real} (hT : 0 < T)
    (X : Real → (x : M) → TangentSpace I x)
    (hgrad_cont : ∀ (rho : M → Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        (G.metric p.1).inner p.2
          (gradientFun (I := I) (G.metric p.1) rho p.2)
          (gradientFun (I := I) (G.metric p.1) rho p.2))
        (spacetimeSlab (M := M) T))
    (hheat_cont : ∀ (rho : M → Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        heatOperatorWithDrift (I := I) G p.1 (X p.1) rho p.2)
        (spacetimeSlab (M := M) T))
    (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hu_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ u t x)
    (hu_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc 0 T) t)
    (hu_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (u t) x)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (u t) y) x)
    (hu_super : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      0 ≤ parabolicOperatorWithDrift (I := I) G T X u t x)
    {c : M} (hc : 0 < u 0 c) :
    0 < u T c := by
  have hu0 : Continuous (u 0) :=
    hu_cont.comp_continuous (continuous_const.prodMk continuous_id)
      (fun y => ⟨⟨le_rfl, hT.le⟩, mem_univ y⟩)
  let eta : ℝ := u 0 c / 2
  have heta : 0 < eta := half_pos hc
  let bump : SmoothBumpFunction I c := Classical.choice inferInstance
  let K := tsupport bump
  have hK : IsCompact K := bump.hasCompactSupport
  have hcK : K ∈ nhds c := bump.tsupport_mem_nhds
  let V : Set M := K ∩ {x | eta < u 0 x}
  have hV : V ∈ nhds c := inter_mem hcK
    ((isOpen_lt continuous_const hu0).mem_nhds (by dsimp [eta]; linarith))
  obtain ⟨b, C, hb, hbc, hblt, hbV, hC, hbheat⟩ :=
    exists_spatial_barrier_positive_at G hT X hgrad_cont hheat_cont hV heta
  let v : ℝ → M → ℝ := fun t x => Real.exp (-C * t) * b x
  let w : ℝ → M → ℝ := fun t x => u t x - v t x
  have hvcont : Continuous (fun p : ℝ × M => v p.1 p.2) := by
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
      (hb.continuous.comp continuous_snd)
  have hvtime : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt ℝ (fun s => v s x) (Icc 0 T) t := by
    intro t _ _ x
    exact ((((differentiableAt_id.const_mul (-C)).exp).mul_const (b x))).differentiableWithinAt
  have hvsmooth : ∀ t, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v t) := by
    intro t
    exact contMDiff_const.mul hb
  have hvspace : ∀ t, ∀ x : M, MDifferentiableAt I 𝓘(ℝ, ℝ) (v t) x :=
    fun t => (hvsmooth t).mdifferentiable (by simp)
  have hvgrad : ∀ t, ∀ x : M,
      MDiffAt (T% fun y : M => gradientFun (G.metric t) (v t) y) x :=
    fun t x => gradientFun_mdiffAt (G.metric t) (hvsmooth t) x
  have hwout : ∀ t ∈ Icc 0 T, ∀ x ∉ K, 0 ≤ w t x := by
    intro t ht x hx
    have hbx : b x ≤ 0 := le_of_not_gt (fun h => hx (hbV x h).1)
    have hv : v t x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hbx
    exact sub_nonneg.mpr (hv.trans (hu_nonneg t ht x))
  have hw0 : ∀ x, 0 ≤ w 0 x := by
    intro x
    have hbx : b x ≤ u 0 x := by
      by_cases hpos : 0 < b x
      · exact (hblt x).le.trans (hbV x hpos).2.le
      · exact (le_of_not_gt hpos).trans (hu_nonneg 0 ⟨le_rfl, hT.le⟩ x)
    simpa [w, v] using sub_nonneg.mpr hbx
  have hwgrad : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : M,
      MDiffAt (T% fun y : M => gradientFun (G.metric t) (w t) y) x := by
    intro t ht htpos x
    have heq : (T% fun y : M => gradientFun (G.metric t) (w t) y) =
        (T% fun y : M => gradientFun (G.metric t) (u t) y -
          gradientFun (G.metric t) (v t) y) := by
      funext y
      apply congrArg (fun z => (⟨y, z⟩ : TotalSpace E (TangentSpace I : M → Type _)))
      exact gradientFun_sub (G.metric t) (hu_mdiff t ht htpos y) (hvspace t y)
    rw [heq]
    exact mdifferentiableAt_sub_section (hu_grad t ht htpos x) (hvgrad t x)
  have hnegative : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : M,
      w t x < 0 → 0 ≤ parabolicOperatorWithDrift G T X w t x := by
    intro t ht htpos x hwneg
    have hvpos : 0 < v t x := lt_of_le_of_lt (hu_nonneg t ht x) (sub_neg.mp hwneg)
    have hbpos : 0 < b x := (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hvpos
    have hbase : parabolicOperatorWithDrift G T X (fun _ => b) t x =
        -heatOperatorWithDrift G t (X t) b x := by
      simp [parabolicOperatorWithDrift]
    have hvop : parabolicOperatorWithDrift G T X v t x ≤ 0 := by
      rw [show v = (fun s y => Real.exp (-C * s) * (fun _ => b) s y) from rfl,
        parabolic_exp_rescale_identity G T C X (fun _ => b) t
          ((uniqueDiffOn_Icc hT) t ht) (hb.mdifferentiable (by simp)) x
          (gradientFun_mdiffAt (G.metric t) hb x) (differentiableWithinAt_const (b x))
          (((differentiableAt_id.const_mul (-C)).exp).differentiableWithinAt), hbase]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      linarith [hbheat t ht x hbpos]
    rw [show w = (fun s y => u s y - v s y) from rfl,
      parabolic_sub G T X u v t x (hu_time t ht htpos x) (hvtime t ht htpos x)
        (hu_mdiff t ht htpos) (hvspace t) (hu_grad t ht htpos x) (hvgrad t x)]
    exact sub_nonneg.mpr (hvop.trans (hu_super t ht htpos x))
  have hw := strict_barrier_compact G T X w K hK hwout
    ((hu_cont.sub hvcont.continuousOn).mono (fun _ hp => ⟨hp.1, mem_univ _⟩)) hw0
    (fun t ht htpos x => (hu_time t ht htpos x).sub (hvtime t ht htpos x))
    (fun t ht htpos x => (hu_mdiff t ht htpos x).sub (hvspace t x)) hwgrad hnegative
  have hvc : 0 < v T c := mul_pos (Real.exp_pos _) hbc
  exact hvc.trans_le (sub_nonneg.mp (hw T ⟨hT.le, le_rfl⟩ c))

end RicciFlow.Analysis.Parabolic
