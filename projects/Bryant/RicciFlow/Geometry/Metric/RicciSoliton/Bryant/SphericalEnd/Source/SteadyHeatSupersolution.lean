/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyHeatEscape
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Comparison on the genuine stationary semigroup with time-dependent smooth barriers -/
noncomputable section
open Set Filter MeasureTheory Function Metric Manifold Bamler Topology TopologicalSpace
open scoped ENNReal NNReal Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint.SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯)
  {J : Set ℝ} {F : MetricFlow.{v} J} {e : SliceCoordinates M F} {d : J → M → M → ℝ≥0∞}

/-- Comparison against an actual smooth supersolution bounded below on the
physical time slab. Every test on the left uses the original heat rows. -/
theorem steady_kernelEvolution_le_supersolution
    (hg : RiemannianMetricComplete g) (hsol : gradientRicciSoliton g (-f) 0)
    {B : ℝ} (hB : 0 ≤ B) (hE : ∀ x, hamiltonEnergy g f x = B ^ 2)
    (hR : ∀ x, 0 ≤ metricScalarAt g x)
    (he : IsGeometricPresentation e d (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))
    (a b : J) (hab : a < b) (hJ : Icc (a : ℝ) b ⊆ J)
    (V : ℝ → C^∞⟮I₄, M; ℝ⟯) (V' : ℝ → M → ℝ)
    (hc : ContinuousOn (fun z : ℝ × M => V z.1 z.2) (Icc (a : ℝ) b ×ˢ univ))
    (hV : ∃ k : ℝ, ∀ t ∈ Icc (a : ℝ) b, ∀ x, k ≤ V t x)
    (hd : ∀ t ∈ Ioc (a : ℝ) b, ∀ x, HasDerivWithinAt (fun r => V r x) (V' t x) (Icc (a:ℝ) b) t)
    (hL : ∀ t ∈ Ioc (a : ℝ) b, ∀ x, weightedLaplacian g (-f) (V t) x ≤ V' t x)
    {φ : M → ℝ} (hφ : ContMDiff I₄ 𝓘(ℝ) ∞ φ) (hs : HasCompactSupport φ)
    (hp : ∀ x, 0 ≤ φ x) (hinit : ∀ x, φ x ≤ V a x) :
    ∀ t ∈ Icc (a : ℝ) b, ∀ x, kernelEvolutionIn e a φ t x ≤ V t x := by
  let u := kernelEvolutionIn e a φ
  let L := fun (v : M → ℝ) x => laplacian (LeviCivita g) g v x +
    g.inner x (gradFun g f x) (gradientFun g v x)
  obtain ⟨χ,hχ,hχpos,hpr,habove⟩ := exists_steady_heat_exhaustion g f hg hsol hB hE hR
  obtain ⟨C,hC⟩ := ((hs.isCompact_range hφ.continuous).image continuous_abs).bddAbove
  obtain ⟨k,hk⟩ := hV
  have hu := he.solves a b hab hJ φ hφ hs hp
  let w := fun t x => u t x - V t x
  let dw := fun t x => L (u t) x - V' t x
  have hw := parabolic_nonpos_of_proper_contact χ hχ hχpos hpr (8+B) (by linarith) w dw
    (hu.1.sub hc) (by
      refine ⟨C-k,?_⟩
      intro t ht x
      have hr : t ∈ J ∧ (a : ℝ) ≤ t := ⟨hJ ht,ht.1⟩
      have h : u t x ≤ C := by
        dsimp only [u,kernelEvolutionIn]
        rw [dite_eq_left hr]
        apply (le_abs_self _).trans
        simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
          (μ := F.kernel a ⟨t,hr.1⟩ hr.2 (e _ x)) (f := fun z => φ ((e a).symm z))
          (C := C) (Eventually.of_forall fun z => hC ⟨φ ((e a).symm z),⟨_,rfl⟩,rfl⟩)
      exact sub_le_sub h (hk t ht x))
    (fun t ht x => ((hu.2.2 t ht).2 x).sub (hd t ht x))
    (fun x => by simpa only [w,u,kernelEvolutionIn_initial] using sub_nonpos.mpr (hinit x))
    (by
      intro t ht x c hc' hm
      obtain ⟨β,hβ,hup,hbound⟩ := habove x
      let U : C^∞⟮I₄, M; ℝ⟯ := ⟨u t,(hu.2.2 t ht).1⟩
      have hh := weighted_contact_sub g f (u := U) (v := V t) hc'.le hβ hup hm
      have heq : L (u t) x = weightedLaplacian g (-f) U x := steadyHeatOperator_eq_weighted g f U x
      change L (u t) x - V' t x ≤ _
      rw [heq]
      linarith only [hh,hL t ht x,mul_le_mul_of_nonneg_left hbound hc'.le])
  exact fun t ht x => sub_nonpos.mp (hw t ht x)

omit [ConnectedSpace M] in
/-- Nonnegative bounded smooth initial data are recovered from compact
test minorants, even if the initial datum has noncompact support. -/
theorem integral_le_of_smooth_compact_minorants [MeasurableSpace M] [BorelSpace M]
    (μ : ProbabilityMeasure M) (v : C^∞⟮I₄, M; ℝ⟯) (hn : ∀ x, 0 ≤ v x) {C : ℝ}
    (hC : ∀ x, v x ≤ C) {b : ℝ}
    (hh : ∀ u : C^∞⟮I₄, M; ℝ⟯, HasCompactSupport (u : M → ℝ) →
      (∀ x, 0 ≤ u x) → (∀ x, u x ≤ v x) → ∫ y, u y ∂(μ : Measure M) ≤ b) :
    (∫ y, v y ∂(μ : Measure M)) ≤ b := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Euc 4) M
  have hcut (n : ℕ) : ∃ φ : C^∞⟮I₄, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) ∧
      EqOn (φ : M → ℝ) 1 (compactCovering M n) ∧ ∀ x, φ x ∈ Icc 0 1 := by
    obtain ⟨L,hL,hKL,_⟩ := exists_compact_between (isCompact_compactCovering M n) isOpen_univ
      (subset_univ _)
    obtain ⟨φ,hzero,hone,h01⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) I₄
      isOpen_interior.isClosed_compl (isCompact_compactCovering M n).isClosed
      (disjoint_left.mpr fun _ hx hxK => hx (hKL hxK))
    exact ⟨φ,HasCompactSupport.intro' hL hL.isClosed
      (fun _ hx => hzero (fun h => hx (interior_subset h))),hone,h01⟩
  choose φ hs he h01 using hcut
  let vₙ := fun n => φ n * v
  have hbound (n : ℕ) (x : M) : vₙ n x ∈ Icc 0 (v x) :=
    ⟨mul_nonneg (h01 n x).1 (hn x), mul_le_of_le_one_left (hn x) (h01 n x).2⟩
  have ht := tendsto_integral_of_dominated_convergence (f := (v : M → ℝ)) (fun _ : M => C)
    (fun n => (vₙ n).contMDiff.continuous.aestronglyMeasurable)
    (integrable_const C (μ := (μ : Measure M)))
    (fun n => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hbound n x).1]
      exact (hbound n x).2.trans (hC x))
    (Eventually.of_forall fun x => by
      obtain ⟨N,hN⟩ := exists_mem_compactCovering x
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [eventually_ge_atTop N] with n hn'
      change φ n x * v x = v x
      rw [he n (compactCovering_subset M hn' hN)]
      exact one_mul _)
  exact le_of_tendsto ht (Eventually.of_forall fun n =>
    hh (vₙ n) (hs n).mul_right (fun x => (hbound n x).1) (fun x => (hbound n x).2))

end BryantBlueprint.SphericalEnd
