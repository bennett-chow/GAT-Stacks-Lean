import Continuation.DiracNormalDensity.PartialMFDeriv
import Continuation.DeterminantCurvature.Chart.ConnectionFormSmoothness

/-! Local covariant differentiation of sections with an arbitrary manifold parameter. -/

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [FiniteDimensional ℝ F]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] in
private theorem contMDiffAt_inverse_chart_const
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] (v : F) {x : M} (hx : x ∈ e.baseSet) :
    ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞
      (fun y : M => (⟨y, e.symmL ℝ y v⟩ : TotalSpace F V)) x := by
  rw [e.contMDiffAt_section_iff hx]
  apply (contMDiffAt_const (c := v)).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hy]
  exact e.continuousLinearMapAt_symmL hy v

variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP 1 P]

theorem ContMDiffCovariantDerivative.contMDiffAt_partial
    {cov : CovariantDerivative I F V} (hcov : ContMDiffCovariantDerivative cov ∞)
    {σ : P → ∀ x : M, V x} {p : P × M} {m : ℕ∞} {n : ℕ∞ω}
    (hσ : ContMDiffAt (IP.prod I) (I.prod 𝓘(ℝ, F)) n
      (fun q => (⟨q.2, σ q.1 q.2⟩ : TotalSpace F V)) p)
    (hmn : (m : ℕ∞ω) + 1 ≤ n) :
    ContMDiffAt (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] F)) m
      (fun q => (⟨q.2, cov (σ q.1) q.2⟩ : TotalSpace (E →L[ℝ] F)
        (fun y => TangentSpace I y →L[ℝ] V y))) p := by
  have hone : (1 : ℕ∞ω) ≤ n :=
    (le_add_of_nonneg_left (show (0 : ℕ∞ω) ≤ m from zero_le)).trans hmn
  let e := trivializationAt F V p.2
  let eT := trivializationAt E (TangentSpace I) p.2
  have he : p.2 ∈ e.baseSet := mem_baseSet_trivializationAt F V p.2
  have heT : p.2 ∈ eT.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) p.2
  have hmi : (m : ℕ∞ω) + 1 ≤ ∞ := by
    exact_mod_cast (le_top : m + 1 ≤ (⊤ : ℕ∞))
  have : ContMDiffVectorBundle ((m : ℕ∞ω) + 1) F V I :=
    ContMDiffVectorBundle.of_le hmi
  let z : P → M → F := fun a y => e.continuousLinearMapAt ℝ y (σ a y)
  have hz : ContMDiffAt (IP.prod I) 𝓘(ℝ, F) ((m : ℕ∞ω) + 1)
      (Function.uncurry z) p := by
    have h := (Bundle.contMDiffAt_totalSpace.mp (hσ.of_le hmn)).2
    apply h.congr_of_eventuallyEq
    filter_upwards [(e.open_baseSet.preimage continuous_snd).mem_nhds he] with q hq
    exact e.continuousLinearMapAt_apply_of_mem ℝ hq (σ q.1 q.2)
  have hσnear : ∀ᶠ q in 𝓝 p,
      MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% (σ q.1)) q.2 := by
    have h := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp (hσ.of_le hone)
    filter_upwards [h] with q hq
    exact (hq.comp q.2 (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt
      (by simp)
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_snd, ?_⟩
  apply contMDiffAt_clm_of_pointwise
  intro v
  have hv : ContMDiffAt (IP.prod I) I.tangent m
      (fun q : P × M => (⟨q.2, eT.symmL ℝ q.2 v⟩ : TangentBundle I M)) p :=
    (contMDiffAt_inverse_chart_const (I := I) eT v heT).comp
      p contMDiffAt_snd |>.of_le (by exact_mod_cast (le_top : m ≤ (⊤ : ℕ∞)))
  have hDz : ContMDiffAt (IP.prod I) 𝓘(ℝ, F) m
      (fun q => mvfderiv I (z q.1) q.2 (eT.symmL ℝ q.2 v)) p :=
    (contMDiff_snd_tangentBundle_modelSpace F 𝓘(ℝ, F)).contMDiffAt.comp p
      (hz.partial_mfderiv_apply hv le_rfl)
  have hA : ContMDiffAt (IP.prod I) 𝓘(ℝ, F →L[ℝ] F) m
      (fun q => cov.connectionForm e q.2 (eT.symmL ℝ q.2 v)) p := by
    exact ((cov.contMDiffOn_connectionForm hcov e).contMDiffAt
      ((e.open_baseSet.preimage (FiberBundle.continuous_proj E (TangentSpace I))).mem_nhds he)
      |>.of_le (by exact_mod_cast (le_top : m ≤ (⊤ : ℕ∞)))).comp p hv
  apply (hDz.add (hA.clm_apply (hz.of_le le_self_add))).congr_of_eventuallyEq
  filter_upwards [(e.open_baseSet.preimage continuous_snd).mem_nhds he, hσnear] with q hq hσq
  exact cov.covariant_derivative_coord e hq hσq (eT.symmL ℝ q.2 v)


end CovariantDerivative
