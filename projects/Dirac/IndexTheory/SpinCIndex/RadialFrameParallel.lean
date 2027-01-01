import IndexTheory.SpinCIndex.RadialConnectionGauge
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! # Whole-segment parallelism of the same radial frame

Identify the actual along-curve derivative with the pulled column connection
at every radial time. The genuine radial gauge equation then gives parallelism
on the entire closed segment, using the separately proved zero center
connection at time zero. No division by the radial parameter occurs there.
-/

noncomputable section
open Bundle Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex
variable {E H M F D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The original derivative of an inverse-frame vector along the actual
radial curve, expressed in the SAME coframe, equals the pulled column form. -/
theorem coframe_derivAlongWithin_inverseFrame
    (cov : CovariantDerivative I F V) (q : ∀ y, V y ≃ₗᵢ[ℝ] F)
    {Φ : D → M} (v : D) {J : Set ℝ} {t : ℝ} (ht : UniqueDiffWithinAt ℝ J t)
    (hq : ∀ ξ : F, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 1
      (fun y => (⟨y, (q y).symm ξ⟩ : TotalSpace F V)) (Φ (t • v)))
    (hΦ : MDifferentiableAt 𝓘(ℝ, D) I Φ (t • v)) (ξ : F) :
    q (Φ (t • v))
      (cov.derivAlongWithin (fun s : ℝ => Φ (s • v))
        (fun s => (q (Φ (s • v))).symm ξ) J t) =
      pulledColumnConnectionForm cov q Φ (t • v) v ξ := by
  have hr : HasDerivAt (fun s : ℝ => s • v) v t := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const v
  have hrM : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, D)
      (fun s : ℝ => s • v) J t :=
    mdifferentiableWithinAt_iff_differentiableWithinAt.mpr hr.differentiableAt.differentiableWithinAt
  have hγ := hΦ.comp_mdifferentiableWithinAt t hrM
  have hv := congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1))
    (mfderiv_comp_mfderivWithin t hΦ hrM ht.uniqueMDiffWithinAt)
  have hrd : derivWithin (fun s : ℝ => s • v) J t = v :=
    hr.hasDerivWithinAt.derivWithin ht
  simp only [Function.comp_def, ContinuousLinearMap.comp_apply,
    mfderivWithin_eq_fderivWithin, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, fderivWithin_derivWithin, hrd] at hv
  have hs := cov.derivAlongWithin_section hγ ((hq ξ).mdifferentiableAt (by simp))
  simp only [Function.comp_def] at hs
  rw [hs, hv]
  exact (columnConnectionForm_apply cov q hq _ ξ).symm


/-- Radial gauge and the actual zero center connection imply parallelism of
the SAME inverse-frame sections on the whole closed radial segment. -/
theorem inverseFrame_parallel_of_radial_gauge
    (cov : CovariantDerivative I F V) (q : ∀ y, V y ≃ₗᵢ[ℝ] F)
    (Φ : PartialDiffeomorph 𝓘(ℝ, D) I D M ∞)
    (hstar : StarConvex ℝ 0 Φ.source)
    (hq : ∀ ξ : F, ContMDiffOn I (I.prod 𝓘(ℝ, F)) 1
      (fun y => (⟨y, (q y).symm ξ⟩ : TotalSpace F V)) Φ.target)
    (hrad : ∀ z ∈ Φ.source, pulledColumnConnectionForm cov q Φ z z = 0)
    (hcenter : columnConnectionForm cov q (Φ 0) = 0)
    {v : D} (hv : v ∈ Φ.source) (ξ : F) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    cov.derivAlongWithin (fun s : ℝ => Φ (s • v))
      (fun s => (q (Φ (s • v))).symm ξ) (Icc 0 1) t = 0 := by
  have htv := hstar.smul_mem hv ht.1 ht.2
  have hq' (a : F) := (hq a).contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source htv))
  have hΦ := (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds htv)).mdifferentiableAt (by simp)
  have hcol : pulledColumnConnectionForm cov q Φ (t • v) v = 0 := by
    by_cases ht0 : t = 0
    · subst t
      rw [zero_smul]
      simp [pulledColumnConnectionForm, hcenter]
    · have h := hrad (t • v) htv
      rw [map_smul] at h
      exact (smul_eq_zero.mp h).resolve_left ht0
  apply (q (Φ (t • v))).injective
  rw [map_zero, coframe_derivAlongWithin_inverseFrame cov q v
    (uniqueDiffOn_Icc zero_lt_one t ht) hq' hΦ ξ, hcol]
  rfl

end IndexTheory.SpinCIndex
