/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.AncientCurvatureRank
import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.ClosedKernel
import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.GlobalCurvatureLine
import DifferentialGeometry.Geometry.Curvature.DimensionThree.HamiltonIvey.Reaction
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A null plane, the parallel curvature axis and the Berger boundary metric

The geometric theorem supplies the actual parallel tangent line on every
earlier slice of a complete ancient three-dimensional flow. The scalar
second-derivative tests explain how a varying simple eigendirection enters
the heat equation, including along a horizontal geodesic of the Berger metric.
-/

noncomputable section

open Bundle Manifold Set
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open scoped ContDiff Manifold

namespace RicciFlow.NullPlaneRigidity

section Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M]

/-- A genuine null two-plane in the ancient flow yields its parallel tangent line,
including on the final carrier slice and on the whole past of the null plane. -/
theorem ancient_null_plane_parallel_axis
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 3) {T : ℝ}
    (hcarrier : Iic T ⊆ D.carrier) (hregular : Iio T ⊆ D.regular)
    (hcomplete : ∀ t ≤ T, RiemannianMetricComplete (S.base.metric t))
    (hbound : ∀ a b : ℝ, a < b → b ≤ T →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x : M,
        normSq0S (S.base.metric t) x 4 (metricRm04At (S.base.metric t) x) ≤ C)
    (hnonflat : ∃ t ≤ T, ∃ x : M, metricRm04At (S.base.metric t) x ≠ 0)
    {s : ℝ} (hs : s ≤ T) (x₀ : M) (v w : TangentSpace I x₀)
    (hplane : 0 < (S.base.metric s).inner x₀ v v * (S.base.metric s).inner x₀ w w -
      ((S.base.metric s).inner x₀ v w) ^ 2)
    (hnull : metricRm04StandardAt (S.base.metric s) x₀ v w w v = 0)
    {t : ℝ} (ht : t ≤ s) :
    (∀ x : M, Module.finrank ℝ (curvatureOperatorImageAt (S.base.metric t) x
      (metricAlgebraicCurvatureTensorAt (S.base.metric t) x)) = 1) ∧
    ∃ L : ContMDiffVectorSubbundle (I := I) (F := E) (V := TangentSpace I) (n := ∞),
      L.rank = 1 ∧
      (∀ x, L.fiber x = curvatureOperatorImageAnnihilatorAt (S.base.metric t) x
        (metricAlgebraicCurvatureTensorAt (S.base.metric t) x)) ∧
      IsParallelSubmoduleFamily (S.base.metric t) L.fiber := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hr := curvatureOperatorImageAt_finrank_eq_one_of_complete_ancient_nonflat_null_plane
    S hS hdim hcarrier hregular hcomplete hbound hnonflat hs x₀ v w hplane hnull ht
  have hT := ht.trans hs
  have HK := curvatureOperatorKernelAt_parallel_at_right_endpoint S hS hdim
    (a := t - 1) (t := t) (by linarith) (fun r hr => hcarrier (hr.2.trans hT))
    (fun r hr => hregular (hr.2.trans_le hT)) (fun r hr x =>
      curvatureOperator_nonnegative_of_complete_ancient S hS
        (fun z hz => hcarrier (hz.trans (hr.2.trans hT)))
        (fun z hz => hregular (hz.trans_le (hr.2.trans hT)))
        (fun z hz => hcomplete z (hz.trans (hr.2.trans hT))) hdim x)
  refine ⟨hr, ?_⟩
  exact exists_smooth_parallel_curvatureOperatorImageLine hdim (S.base.metric t)
    (metricRm04 (S.base.metric t))
    (metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.base.metric t)) hr HK

/-- On a simply connected ancient flow, one smooth tangent axis and its dual work
simultaneously at all regular times strictly before the null observation. -/
theorem common_axis_before_null_plane [SimplyConnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 3) {T : ℝ}
    (hcarrier : Iic T ⊆ D.carrier) (hregular : Iio T ⊆ D.regular)
    (hcomplete : ∀ t ≤ T, RiemannianMetricComplete (S.base.metric t))
    (hbound : ∀ a b : ℝ, a < b → b ≤ T →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x : M,
        normSq0S (S.base.metric t) x 4 (metricRm04At (S.base.metric t) x) ≤ C)
    (hnonflat : ∃ t ≤ T, ∃ x : M, metricRm04At (S.base.metric t) x ≠ 0)
    {s : ℝ} (hs : s ≤ T) (x₀ : M) (v w : TangentSpace I x₀)
    (hplane : 0 < (S.base.metric s).inner x₀ v v * (S.base.metric s).inner x₀ w w -
      ((S.base.metric s).inner x₀ v w) ^ 2)
    (hnull : metricRm04StandardAt (S.base.metric s) x₀ v w w v = 0) :
    ∃ Z : Cₛ^∞⟮I; E, TangentSpace I⟯,
      (∀ t < s, ∀ x, (S.family.metric t).inner x (Z x) (Z x) = 1) ∧
      (∀ t < s, ∀ x, ∀ v : TangentSpace I x, (LeviCivita (S.family.metric t)) Z x v = 0) ∧
      ∀ t < s, ∀ x, ∀ v : TangentSpace I x,
        (S.family.metric t).inner x (Z x) v = (S.family.metric (s - 1)).inner x (Z x) v := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨Z, _hmem, hunit, hparallel, hdual⟩ :=
    exists_global_parallel_unit_section_of_curvatureOperatorImage_rank_eq_one S hS hdim
      (U := Iio s) isOpen_Iio (fun _ ht => hregular (ht.trans_le hs))
      (J := Iio s) Set.ordConnected_Iio (Subset.rfl) (t₀ := s - 1) (by
        exact sub_lt_self s zero_lt_one)
      (fun t ht x => curvatureOperator_nonnegative_of_complete_ancient S hS
        (fun _ hq => hcarrier (hq.trans (le_of_lt (ht.trans_le hs))))
        (fun _ hq => hregular (hq.trans (ht.trans_le hs)))
        (fun q hq => hcomplete q (hq.trans (le_of_lt (ht.trans_le hs)))) hdim x)
      (fun _ ht => curvatureOperatorImageAt_finrank_eq_one_of_complete_ancient_nonflat_null_plane
        S hS hdim hcarrier hregular hcomplete hbound hnonflat hs x₀ v w hplane hnull ht.le)
  exact ⟨Z, hunit, hparallel, hdual⟩

end Flow

/-- The actual matrix reaction in the book's doubled curvature units. At a clean null
direction the sign of the parabolic test forces the middle eigenvalue to vanish. -/
theorem null_plane_reaction_test (upper middle : ℝ) (h₁ : 0 < upper) (h₂ : 0 ≤ middle) :
    let A := Matrix.diagonal ![upper / 2, middle / 2, 0]
    let q := 2 * hamiltonIveyMatrixReaction A 2 2
    q = upper * middle ∧ (q ≤ 0 → middle = 0) := by
  dsimp only
  rw [hamiltonIveyMatrixReaction_diagonal]
  change 2 * (2 * (0 ^ 2 + upper / 2 * (middle / 2))) = upper * middle ∧ _
  constructor
  · ring
  · intro hq
    change 2 * (2 * (0 ^ 2 + upper / 2 * (middle / 2))) ≤ 0 at hq
    apply le_antisymm _ h₂
    by_contra! hpos
    nlinarith [mul_pos h₁ hpos]

/-- The scalar test of a simple line eigenprojection gains precisely the squared turning speed. -/
theorem line_projection_second_derivative {ρ w : ℝ → ℝ}
    (hρ : ContDiff ℝ 2 ρ) (hw : ContDiff ℝ 2 w) (hzero : w 0 = 0) :
    deriv (fun x => ρ x * (w x) ^ 2) 0 = 0 ∧
      deriv (deriv (fun x => ρ x * (w x) ^ 2)) 0 = 2 * ρ 0 * (deriv w 0) ^ 2 := by
  have hρ₁ := hρ.differentiable (by decide)
  have hw₁ := hw.differentiable (by decide)
  have hρ₂ : Differentiable ℝ (deriv ρ) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hρ).2.2.differentiable (by decide)
  have hw₂ : Differentiable ℝ (deriv w) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hw).2.2.differentiable (by decide)
  have first : deriv (fun x => ρ x * (w x) ^ 2) = fun x =>
      deriv ρ x * (w x) ^ 2 + ρ x * (2 * w x * deriv w x) := by
    funext x
    have h := (hρ₁ x).hasDerivAt.fun_mul ((hw₁ x).hasDerivAt.fun_pow 2)
    convert h.deriv using 1
    ring
  rw [first]
  refine ⟨by simp [hzero], ?_⟩
  have h₁ := (hρ₂ 0).hasDerivAt.fun_mul ((hw₁ 0).hasDerivAt.fun_pow 2)
  have h₂ := (hρ₁ 0).hasDerivAt.fun_mul
    (((hw₁ 0).hasDerivAt.const_mul 2).fun_mul (hw₂ 0).hasDerivAt)
  rw [(h₁.fun_add h₂).deriv]
  rw [hzero]
  ring

/-- At a rank-one null test the vanishing trace of nonnegative squares forces each to vanish. -/
theorem parallel_of_projection_heat_test {ι : Type*} [Fintype ι]
    (c : ι → ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hheat : 2 * ρ * (∑ i, (c i) ^ 2) = 0) :
    ∀ i, c i = 0 := by
  have hsum : ∑ i, (c i) ^ 2 = 0 := (mul_eq_zero.mp hheat).resolve_left (by positivity)
  intro i
  have hle : (c i) ^ 2 ≤ ∑ j, (c j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (c j)) (Finset.mem_univ i)
  rw [hsum] at hle
  nlinarith [sq_nonneg (c i)]

/-- Along a horizontal Berger geodesic the parallel-frame test has the actual sine-square
profile and its second derivative gives one horizontal contribution to the rough Laplacian. -/
theorem berger_parallel_plane_profile (B : ℝ) (hB : 0 < B) :
    let a := Real.sqrt (4 / (3 * B))
    let upper := 8 / (3 * B)
    let F := fun s : ℝ => upper * Real.sin (a * s) ^ 2
    F 0 = 0 ∧ deriv F 0 = 0 ∧ deriv (deriv F) 0 = 64 / (9 * B ^ 2) := by
  let a := Real.sqrt (4 / (3 * B))
  let upper := 8 / (3 * B)
  let w := fun s : ℝ => Real.sin (a * s)
  have hw : HasDerivAt w a 0 := by
    simpa [w] using ((hasDerivAt_id (0 : ℝ)).const_mul a).sin
  have hs := line_projection_second_derivative (ρ := fun _ => upper) (w := w)
    contDiff_const (by dsimp [w]; fun_prop) (by simp [w])
  refine ⟨by simp, hs.1, ?_⟩
  rw [hs.2, hw.deriv]
  dsimp [a, upper]
  rw [Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- In physical time the Berger flow gives the full derivative of the horizontal curvature.
Its value equals the explicit reaction plus the two identical horizontal Hessian terms. -/
theorem berger_null_plane_heat_budget {A B : ℝ → ℝ} {t b : ℝ} (hb : 0 < b)
    (ha : A t = 4 * b / 3) (hc : B t = b)
    (hA : HasDerivAt A (-4 * (A t / B t) ^ 2) t)
    (hB : HasDerivAt B (4 * (A t / B t) - 8) t) :
    let q := fun s => A s / B s
    let ν := fun s => 2 * (4 - 3 * q s) / B s
    HasDerivAt ν (64 / (3 * b ^ 2)) t ∧
      64 / (3 * b ^ 2) = (8 / (3 * b)) ^ 2 + 2 * (64 / (9 * b ^ 2)) := by
  have hn : B t ≠ 0 := hc ▸ hb.ne'
  have hq := hA.div hB hn
  have hν := (((hasDerivAt_const t (4 : ℝ)).sub (hq.const_mul 3)).const_mul 2).div hB hn
  constructor
  · apply hν.congr_deriv
    simp only [Pi.sub_apply, Pi.div_apply]
    rw [ha, hc]
    field_simp
    ring
  · field_simp
    ring

end RicciFlow.NullPlaneRigidity
