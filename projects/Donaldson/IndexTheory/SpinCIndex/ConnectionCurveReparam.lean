import DifferentialGeometry.Geometry.Connection.ParallelTransport.Piecewise
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Reparameterization for the original covariant derivative

The scalar chain rule retains within-set and endpoint hypotheses. Uniqueness
then compares actual parallel sections on reparameterized curves; a separate
constant-curve result allows degenerate intervals. No endpoint equality or
connection identity is inserted as data.
-/

noncomputable section
open Bundle Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace IndexTheory.SpinCIndex

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

section FirstOrder

variable [ContMDiffVectorBundle 1 F V I]

omit [FiniteDimensional ℝ F] in
private theorem differentiableWithinAt_connection_curve_coordinates
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] {γ : ℝ → M} {Z : ∀ t : ℝ, V (γ t)}
    {S : Set ℝ} {t : ℝ} (he : γ t ∈ e.baseSet)
    (hZ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ s, Z s⟩ : TotalSpace F V)) S t) :
    DifferentiableWithinAt ℝ (fun s => e.continuousLinearMapAt ℝ (γ s) (Z s)) S t := by
  have h := (e.mdifferentiableWithinAt_totalSpace_iff I
    (fun s => (⟨γ s, Z s⟩ : TotalSpace F V)) (e.mem_source.mpr he)).mp hZ
  apply mdifferentiableWithinAt_iff_differentiableWithinAt.mp
  apply h.2.congr_of_eventuallyEq
  · filter_upwards [h.1.continuousWithinAt.preimage_mem_nhdsWithin
      (e.open_baseSet.mem_nhds he)] with s hs
    exact e.continuousLinearMapAt_apply_of_mem ℝ hs (Z s)
  · exact e.continuousLinearMapAt_apply_of_mem ℝ he (Z t)

/-- The original along-curve covariant derivative obeys the ordinary scalar
chain rule, retaining both interval domains and endpoint differentiability. -/
theorem derivAlongWithin_reparam
    (cov : CovariantDerivative I F V)
    {γ : ℝ → M} {Z : ∀ s : ℝ, V (γ s)} {f : ℝ → ℝ} {S J : Set ℝ} {t c : ℝ}
    (hZ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ s, Z s⟩ : TotalSpace F V)) S (f t))
    (hf : HasDerivWithinAt f c J t) (hmap : MapsTo f J S)
    (hJ : UniqueDiffWithinAt ℝ J t) :
    cov.derivAlongWithin (fun s => γ (f s)) (fun s => Z (f s)) J t =
      c • cov.derivAlongWithin γ Z S (f t) := by
  let e := trivializationAt F V (γ (f t))
  have he : γ (f t) ∈ e.baseSet := mem_baseSet_trivializationAt F V (γ (f t))
  have hfM : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f J t :=
    mdifferentiableWithinAt_iff_differentiableWithinAt.mpr hf.differentiableWithinAt
  have hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ S (f t) :=
    (e.mdifferentiableWithinAt_totalSpace_iff I _ (e.mem_source.mpr he)).mp hZ |>.1
  have hZf := hZ.comp t hfM hmap
  have hz := differentiableWithinAt_connection_curve_coordinates e he hZ
  rw [cov.derivAlongWithin_eq e (γ := fun s => γ (f s)) (Z := fun s => Z (f s)) he hZf,
    cov.derivAlongWithin_eq e (γ := γ) (Z := Z) he hZ]
  have hd := (hz.hasDerivWithinAt.scomp t hf hmap).derivWithin hJ
  have hv := mfderivWithin_comp t hγ hfM hmap hJ.uniqueMDiffWithinAt
  simp only [Function.comp_def] at hd hv
  rw [hd, hv]
  rw [← map_smul]
  congr 1
  rw [smul_add]
  congr 1
  simp only [ContinuousLinearMap.comp_apply, mfderivWithin_eq_fderivWithin,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, fderivWithin_derivWithin, hf.derivWithin hJ]
  have hc : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f t)).symm c =
      c • (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f t)).symm 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [hc]
  simp only [map_smul, smul_apply]

/-- A constant vector along a constant curve is parallel for the original
connection, on any parameter set. -/
theorem derivAlongWithin_constant_curve
    (cov : CovariantDerivative I F V) (x : M) (v : V x) (S : Set ℝ) (t : ℝ) :
    cov.derivAlongWithin (fun _ => x) (fun _ => v) S t = 0 := by
  simp only [CovariantDerivative.derivAlongWithin, derivWithin_fun_const, Pi.zero_apply,
    mfderivWithin_const, zero_apply, map_zero, zero_add]

end FirstOrder

/-- Uniqueness identifies a supplied parallel section with the reparameterized
original section. The comparison is proved from the actual two parallel
equations and their common initial value, not assumed at the endpoints. -/
theorem parallel_section_reparam_unique
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    [ContMDiffVectorBundle ∞ F V I]
    (cov : CovariantDerivative I F V)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    {γ : ℝ → M} {Z : ∀ s : ℝ, V (γ s)} {f : ℝ → ℝ}
    {W : ∀ t : ℝ, V (γ (f t))} {S : Set ℝ} {a b t₀ : ℝ}
    (hab : a < b) (ht₀ : t₀ ∈ Icc a b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ S)
    (hZ : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ s, Z s⟩ : TotalSpace F V)) S)
    (hZpar : ∀ s ∈ S, cov.derivAlongWithin γ Z S s = 0)
    (hf : ContDiffOn ℝ ∞ f (Icc a b)) (hmap : MapsTo f (Icc a b) S)
    (hW : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun t => (⟨γ (f t), W t⟩ : TotalSpace F V)) (Icc a b))
    (hWpar : ∀ t ∈ Icc a b, cov.derivAlongWithin (fun t => γ (f t)) W (Icc a b) t = 0)
    (hinit : W t₀ = Z (f t₀)) : ∀ t ∈ Icc a b, W t = Z (f t) := by
  have hfM : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f (Icc a b) :=
    contMDiffOn_iff_contDiffOn.mpr hf
  apply cov.parallel_section_eq_on_Icc hcov ht₀
    ((hγ.comp hfM hmap).of_le (by simp)) hW
    (hZ.comp (hfM.mdifferentiableOn (by simp)) hmap) hWpar _ hinit
  intro t ht
  change cov.derivAlongWithin (fun s => γ (f s)) (fun s => Z (f s)) (Icc a b) t = 0
  rw [derivAlongWithin_reparam cov (hZ (f t) (hmap ht))
    ((hf.differentiableOn (by simp) t ht).hasDerivWithinAt) hmap
    (uniqueDiffOn_Icc hab t ht), hZpar (f t) (hmap ht), smul_zero]

/-- Parallel transport on an actual constant curve is the identity, including
degenerate intervals. The heterogeneous equality only records the equal base
fibers; it does not change any transport value. -/
theorem parallelTransport_constant_curve_heq
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    [ContMDiffVectorBundle ∞ F V I]
    (cov : CovariantDerivative I F V)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    {γ : ℝ → M} {x : M} (hγ : ∀ t, γ t = x) {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b)
    (P : ∀ t, V (γ t₀) ≃L[ℝ] V (γ t))
    (hP₀ : ∀ v, P t₀ v = v)
    (hP : ∀ v, cov.IsPiecewiseParallelOn γ (fun t => P t v) a b)
    {t : ℝ} (ht : t ∈ Icc a b) (v : V (γ t₀)) : HEq (P t v) v := by
  have hc : γ = fun _ => x := funext hγ
  subst γ
  apply heq_of_eq
  apply cov.piecewise_parallel_section_eq_on_Icc hcov (hP v) _ ht₀ (hP₀ v) t ht
  exact .of_parallel contMDiffOn_const mdifferentiableOn_const
    (fun t _ => derivAlongWithin_constant_curve cov x v (Icc a b) t)

end IndexTheory.SpinCIndex
