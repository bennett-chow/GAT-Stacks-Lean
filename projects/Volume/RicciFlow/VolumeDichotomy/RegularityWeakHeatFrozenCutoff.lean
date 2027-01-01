/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityWeakHeatCutoffCalculus
import RicciFlow.VolumeDichotomy.RegularityTimeBaireNative
import RicciFlow.VolumeDichotomy.JointScalarOperators

/-! # Uniform frozen-endpoint bounds for each spatial cutoff on the common patch -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- A fixed smooth spatial test and its first two intrinsic scalar operators
have one bound throughout a compact time-space set. -/
theorem exists_uniform_spatial_test_operator_bound
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {c d : ℝ}
    (hG : MetricFamilyLocallySmoothOn G c d) (hcd : c < d)
    {K : Set M} (hK : IsCompact K) {ψ : M → ℝ} (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ t ∈ Icc c d, ∀ x ∈ K, |ψ x| ≤ P ∧
      |laplacian (LeviCivita (G t)) (G t) ψ x| ≤ P ∧ normGradSqFun (G t) ψ x ≤ P := by
  have ho := joint_scalar_operators_continuousOn G (uniqueDiffOn_Icc hcd) hG.contMDiffOn
    (fun _ x => ψ x) (hψ.comp contMDiff_snd).contMDiffOn
  have hr := ho.mono (prod_mono_right (subset_univ K))
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hψ.continuous.continuousOn
  obtain ⟨L,hL⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hr.fst
  obtain ⟨D,hD⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hr.snd
  let P := max 0 (max B (max L D))
  have hP : max B (max L D) ≤ P := le_max_right _ _
  refine ⟨P,le_max_left _ _,?_⟩
  intro t ht x hx
  exact ⟨(hB x hx).trans ((le_max_left _ _).trans hP),
    (hL (t,x) ⟨ht,hx⟩).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hP)),
    (le_abs_self _).trans ((hD (t,x) ⟨ht,hx⟩).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hP)))⟩

omit [T2Space M] in
/-- Bounding the saturated frozen-slice Laplacian uses the original Hessian
trace and squared gradient in the same chosen metric. No heat equation for
this frozen slice at the independent metric time is required. -/
theorem regularityValueTruncation_laplacian_abs_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {u : M → ℝ}
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u) {m : ℝ} (hm : 0 < m) (x : M) :
    |laplacian (LeviCivita g) g (fun y => regularityValueTruncation m (u y)) x| ≤
      |laplacian (LeviCivita g) g u x| + (2/m)*normGradSqFun g u x := by
  have hf : deriv (regularityValueTruncation m) = regularityValueTruncationSlope m :=
    funext fun z => (regularityValueTruncation_hasDerivAt hm z).deriv
  have hsl := regularityValueTruncationSlope_mem_Icc m (u x)
  have he := normGradSqFun_nonneg g u x
  rw [laplacian_comp (LeviCivita g) g
    ((regularityValueTruncation_contDiff m).differentiable (by simp))
    (by rw [hf]; exact (regularityValueTruncationSlope_hasDerivAt _ _).differentiableAt)
    (fun y => hu.mdifferentiable (by simp) y)
    ((gradientFun_contMDiffAt g hu.contMDiffAt).mdifferentiableAt (by simp)),hf,
    (regularityValueTruncationSlope_hasDerivAt _ _).deriv]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hsl.1]
  change _ + _ * |normGradSqFun g u x| ≤ _
  rw [abs_of_nonneg he]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hsl.2)
    (mul_le_mul_of_nonneg_right (regularityValueTruncationSecond_abs_le hm _) he)

omit [T2Space M] in
/-- For any common raw spatial jet bound L, the frozen cut-off test has a
bound depending on its own amplitude and spatial cutoff bound P. -/
theorem regularity_cutoff_truncation_frozen_laplacian_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {u ψ : M → ℝ}
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u) (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ)
    {m L P : ℝ} (hm : 0 < m) (x : M) (hL : |laplacian (LeviCivita g) g u x| ≤ L)
    (hE : normGradSqFun g u x ≤ L) (hP : |ψ x| ≤ P)
    (hΔ : |laplacian (LeviCivita g) g ψ x| ≤ P) (hgrad : normGradSqFun g ψ x ≤ P) :
    |laplacian (LeviCivita g) g (fun y => regularityValueTruncation m (u y)*ψ y) x| ≤
      P*(L+(2/m)*L) + (m*(Real.pi/2))*P + L + P := by
  let v := fun y => regularityValueTruncation m (u y)
  have hv := (regularityValueTruncation_spatial hu hm).1
  have hc := regularity_cutoff_laplacian_sub_le g hv hψ x 0
  simp only [mul_zero,zero_sub,abs_neg] at hc
  have hlv : |laplacian (LeviCivita g) g v x| ≤ L+(2/m)*L :=
    (regularityValueTruncation_laplacian_abs_bound g hu hm x).trans
      (add_le_add hL (mul_le_mul_of_nonneg_left hE (by positivity)))
  have hg : normGradSqFun g v x ≤ L := by
    rw [regularityValueTruncation_gradient g (hu.mdifferentiable (by simp) x) hm]
    have hs := regularityValueTruncationSlope_mem_Icc m (u x)
    apply le_trans _ hE
    apply mul_le_of_le_one_left (normGradSqFun_nonneg _ _ _)
    simpa only [sq,one_mul] using mul_self_le_mul_self hs.1 hs.2
  apply hc.trans
  exact add_le_add (add_le_add
    (add_le_add (mul_le_mul hP hlv (abs_nonneg _) ((abs_nonneg _).trans hP))
      (mul_le_mul (regularityValueTruncation_abs_le hm _) hΔ (abs_nonneg _) (by positivity))) hg)
    hgrad

end RicciFlow.VolumeDichotomy
