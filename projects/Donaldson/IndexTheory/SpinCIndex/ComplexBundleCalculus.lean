import IndexTheory.Connection.ConnectionLaplacianLocality
import Mathlib.Analysis.Complex.Basic

/-!
# Complex scalar multiplication on a real-base smooth bundle

The base remains a real manifold. The same trivialization atlas is complex
linear on each fiber. This preserves local section regularity under complex
scalars and lets the original complex connection rule pass to its real-base
connection Laplacian. No real trace or replacement differential is used.
-/

noncomputable section
open Bundle Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace IndexTheory.SpinCIndex

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]

/-- A constant complex scalar preserves section regularity over the real base
on the same original complex-linear atlas. -/
theorem contMDiffWithinAt_complex_smul_section
    {n : WithTop ℕ∞} {σ : ∀ x, V x} {s : Set M} {x : M}
    (hσ : ContMDiffWithinAt I (I.prod 𝓘(ℝ, F)) n
      (fun y => (⟨y, σ y⟩ : TotalSpace F V)) s x) (c : ℂ) :
    ContMDiffWithinAt I (I.prod 𝓘(ℝ, F)) n
      (fun y => (⟨y, c • σ y⟩ : TotalSpace F V)) s x := by
  rw [contMDiffWithinAt_section] at hσ ⊢
  let e := trivializationAt F V x
  let L : F →L[ℝ] F := (c • ContinuousLinearMap.id ℂ F).restrictScalars ℝ
  have h := L.contMDiff.contMDiffAt.comp_contMDiffWithinAt x hσ
  apply h.congr_of_eventuallyEq
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (e.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F V x))] with y hy
    exact (e.linear ℂ hy).map_smul c (σ y)
  · exact (e.linear ℂ (mem_baseSet_trivializationAt F V x)).map_smul c (σ x)

/-- The point-germ version of complex scalar section regularity. -/
theorem contMDiffAt_complex_smul_section
    {n : WithTop ℕ∞} {σ : ∀ x, V x} {x : M}
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) n
      (fun y => (⟨y, σ y⟩ : TotalSpace F V)) x) (c : ℂ) :
    ContMDiffAt I (I.prod 𝓘(ℝ, F)) n
      (fun y => (⟨y, c • σ y⟩ : TotalSpace F V)) x := by
  rw [← contMDiffWithinAt_univ] at hσ ⊢
  exact contMDiffWithinAt_complex_smul_section hσ c

/-- The domain version, retaining the same section and complex scalar. -/
theorem contMDiffOn_complex_smul_section
    {n : WithTop ℕ∞} {σ : ∀ x, V x} {s : Set M}
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) n
      (fun y => (⟨y, σ y⟩ : TotalSpace F V)) s) (c : ℂ) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F)) n
      (fun y => (⟨y, c • σ y⟩ : TotalSpace F V)) s :=
  fun x hx => contMDiffWithinAt_complex_smul_section (hσ x hx) c

section Laplacian

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsManifold I ∞ M] [T2Space M] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

private local instance : IsManifold I 1 M :=
  IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)

/-- The original connection's complex scalar rule on differentiable germs
implies the same rule for its actual connection Laplacian on C² germs. The
manifold and connection are still real-base objects on the original bundle. -/
theorem rawBundleConnLap_complex_smul_at
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hcomplex : ∀ (c : ℂ) (σ : ∀ y, V y) {y : M},
      MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (fun z => (⟨z, σ z⟩ : TotalSpace F V)) y →
      cov (c • σ) y = c • cov σ y)
    {σ : ∀ y, V y} {x : M}
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2
      (fun y => (⟨y, σ y⟩ : TotalSpace F V)) x) (c : ℂ) :
    rawBundleConnLap g cov (c • σ) x = c • rawBundleConnLap g cov σ x := by
  have hcσ := contMDiffAt_complex_smul_section hσ c
  have hDσ := hcov.contMDiffAt (m := 1) hσ (by norm_num)
  have hDcσ := hcov.contMDiffAt (m := 1) hcσ (by norm_num)
  have hnear : ∀ᶠ y in 𝓝 x, cov (c • σ) y = c • cov σ y := by
    have hn := ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      (hσ.of_le (by norm_num))).mono fun _ hy => hy.mdifferentiableAt one_ne_zero
    filter_upwards [hn] with y hy
    exact hcomplex c σ hy
  have hpoint := hcomplex c σ (hσ.mdifferentiableAt (by norm_num))
  unfold rawBundleConnLap
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  let e := smoothOrthoFrame g x i
  have he : ContMDiffAt I I.tangent 1 (T% e) x :=
    (smoothOrthoFrame_smooth g x i x).of_le (by simp)
  have hσe := hDσ.clm_bundle_apply he
  have hce := hDcσ.clm_bundle_apply he
  have hfirst : cov (covApply cov e (c • σ)) x = c • cov (covApply cov e σ) x := by
    have heq : ∀ᶠ y in 𝓝 x, covApply cov e (c • σ) y =
        (c • covApply cov e σ) y := by
      filter_upwards [hnear] with y hy
      exact congrArg (fun L : TangentSpace I y →L[ℝ] V y => L (e y)) hy
    exact (cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hce.mdifferentiableAt one_ne_zero)
      ((contMDiffAt_complex_smul_section hσe c).mdifferentiableAt one_ne_zero)
      Filter.univ_mem heq).trans (hcomplex c _ (hσe.mdifferentiableAt one_ne_zero))
  change cov (covApply cov e (c • σ)) x (e x) -
    cov (c • σ) x (LeviCivita g e x (e x)) = _
  rw [hfirst, hpoint]
  simp only [smul_apply, smul_sub]
  rfl

end Laplacian

end IndexTheory.SpinCIndex
