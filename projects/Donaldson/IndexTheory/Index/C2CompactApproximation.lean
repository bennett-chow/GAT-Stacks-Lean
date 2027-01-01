import IndexTheory.Index.H2GraphMollifier
import IndexTheory.Index.SupportedMollification
import Mathlib.Analysis.Calculus.BumpFunction.Normed

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace IndexTheory.Index.C2CompactApproximation
open MeasureTheory Filter Set
open L2ApproximateIdentity WeakMollifier SupportedMollification
open scoped ContDiff Topology ENNReal
variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "dirs" => (fun i : Fin d => EuclideanSpace.single i (1 : ℝ))

omit [FiniteDimensional ℝ F] in
/-- Classical compact C1 derivatives give the existing scalarized weak predicate
on the literal ordinary-volume L2 classes. -/
theorem weak_partial_toLp (u : E → F) (hu : ContDiff ℝ 1 u)
    (huc : HasCompactSupport u) (i : Fin d) :
    let hU : MemLp u 2 volume := hu.continuous.memLp_of_hasCompactSupport huc
    let hD : MemLp (fun x => fderiv ℝ u x (dirs i)) 2 volume :=
      ((hu.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (huc.fderiv_apply ℝ (dirs i))
    ∀ L : F →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (hD.toLp (fun y => fderiv ℝ u y (dirs i)) x))
      (fun x => L (hU.toLp u x)) univ := by
  dsimp only
  intro L
  have hd (x : E) : fderiv ℝ (fun y => L (u y)) x (dirs i) =
      L (fderiv ℝ u x (dirs i)) := by
    exact congrArg (fun T : E →L[ℝ] ℝ => T (dirs i))
      (L.hasFDerivAt.comp x ((hu.differentiable (by simp)).differentiableAt.hasFDerivAt)).fderiv
  have h := DeGiorgi.HasWeakPartialDeriv.of_contDiff (i := i) isOpen_univ (L.contDiff.comp hu)
  simp only [Function.comp_def, hd] at h
  apply h.congr_ae
  · simp only [Measure.restrict_univ]
    filter_upwards [MemLp.coeFn_toLp (hu.continuous.memLp_of_hasCompactSupport huc)] with x hx
    exact congrArg L hx.symm
  · simp only [Measure.restrict_univ]
    filter_upwards [MemLp.coeFn_toLp
      (((hu.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (huc.fderiv_apply ℝ (dirs i)))] with x hx
    exact congrArg L hx.symm

/-- First differentiation of the canonical mollification of the actual C1
function commutes with its actual derivative, as a pointwise identity. -/
theorem partial_mollify (u : E → F) (hu : ContDiff ℝ 1 u)
    (huc : HasCompactSupport u) (i : Fin d)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    {ε : ℝ} (hε : 0 < ε) (x : E) :
    fderiv ℝ (mollify volume ρ ε u) x (dirs i) =
      mollify volume ρ ε (fun y => fderiv ℝ u y (dirs i)) x := by
  let hU : MemLp u 2 volume := hu.continuous.memLp_of_hasCompactSupport huc
  let hD : MemLp (fun x => fderiv ℝ u x (dirs i)) 2 volume :=
    ((hu.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (huc.fderiv_apply ℝ (dirs i))
  have hv := mollify_congr_ae volume (ρ := ρ) (ε := ε) (MemLp.coeFn_toLp hU)
  have hd := mollify_congr_ae volume (ρ := ρ) (ε := ε) (MemLp.coeFn_toLp hD)
  have h := fderiv_mollify_eq_mollify_weak_partial i (hU.toLp u)
    (hD.toLp (fun y => fderiv ℝ u y (dirs i))) (weak_partial_toLp u hu huc i) hρ hc hε x
  rw [hv, hd] at h
  exact h

/-- Both ordered derivatives commute with the same kernel. No third derivative
of the original function is used. -/
theorem second_partial_mollify (u : E → F) (hu : ContDiff ℝ 2 u)
    (huc : HasCompactSupport u) (i j : Fin d)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    {ε : ℝ} (hε : 0 < ε) (x : E) :
    fderiv ℝ (fun y => fderiv ℝ (mollify volume ρ ε u) y (dirs i)) x (dirs j) =
      mollify volume ρ ε (fun y => fderiv ℝ (fun z => fderiv ℝ u z (dirs i)) y (dirs j)) x := by
  have hi : ContDiff ℝ 1 (fun y => fderiv ℝ u y (dirs i)) :=
    (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have he : (fun y => fderiv ℝ (mollify volume ρ ε u) y (dirs i)) =
      mollify volume ρ ε (fun y => fderiv ℝ u y (dirs i)) :=
    funext fun y => partial_mollify u (hu.of_le (by norm_num)) huc i hρ hc hε y
  rw [he]
  exact partial_mollify _ hi (huc.fderiv_apply ℝ (dirs i)) j hρ hc hε x

/-- Value, all first jets and all ordered second jets of one actual smooth
mollification converge in the original volume L2 seminorm. -/
theorem tendsto_c2_jets (u : E → F) (hu : ContDiff ℝ 2 u)
    (huc : HasCompactSupport u)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ x, 0 ≤ ρ x) (hm : ∫ x, ρ x = 1) :
    Tendsto (fun ε : ℝ => eLpNorm (mollify volume ρ ε u - u) 2 volume)
      (𝓝[>] 0) (𝓝 0) ∧
    (∀ i, Tendsto (fun ε : ℝ => eLpNorm
      (fun x => fderiv ℝ (mollify volume ρ ε u) x (dirs i) - fderiv ℝ u x (dirs i))
      2 volume) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ i j, Tendsto (fun ε : ℝ => eLpNorm
      (fun x => fderiv ℝ (fun y => fderiv ℝ (mollify volume ρ ε u) y (dirs i)) x (dirs j) -
        fderiv ℝ (fun y => fderiv ℝ u y (dirs i)) x (dirs j))
      2 volume) (𝓝[>] 0) (𝓝 0)) := by
  have hi (i : Fin d) : ContDiff ℝ 1 (fun y => fderiv ℝ u y (dirs i)) :=
    (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  refine ⟨tendsto_mollify_sub_eLpNorm volume hρ hc hn hm u
    (hu.continuous.memLp_of_hasCompactSupport huc), ?_, ?_⟩
  · intro i
    apply (tendsto_mollify_sub_eLpNorm volume hρ hc hn hm _
      ((hi i).continuous.memLp_of_hasCompactSupport (huc.fderiv_apply ℝ (dirs i)))).congr'
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    simp_rw [partial_mollify u (hu.of_le (by norm_num)) huc i hρ hc hε]
    rfl
  · intro i j
    apply (tendsto_mollify_sub_eLpNorm volume hρ hc hn hm _
      ((((hi i).continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        ((huc.fderiv_apply ℝ (dirs i)).fderiv_apply ℝ (dirs j)))).congr'
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    simp_rw [second_partial_mollify u hu huc i j hρ hc hε]
    rfl

/-- Construct the normalized kernel and one compact buffer. The same smooth
family approximates all actual jets through order two; the original function
needs exactly C2 regularity and compact support inside the open domain. -/
theorem exists_supported_c2_approximation {K Ω : Set E}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (u : E → F) (hu : ContDiff ℝ 2 u) (huK : tsupport u ⊆ K) :
    ∃ v : ℝ → E → F, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ L : Set E,
      IsCompact L ∧ K ⊆ L ∧ L ⊆ Ω ∧
      (∀ ε : ℝ, 0 < ε → ε < ε₀ → ContDiff ℝ ∞ (v ε) ∧ tsupport (v ε) ⊆ L) ∧
      Tendsto (fun ε : ℝ => eLpNorm (v ε - u) 2 volume) (𝓝[>] 0) (𝓝 0) ∧
      (∀ i, Tendsto (fun ε : ℝ => eLpNorm
        (fun x => fderiv ℝ (v ε) x (dirs i) - fderiv ℝ u x (dirs i)) 2 volume)
        (𝓝[>] 0) (𝓝 0)) ∧
      (∀ i j, Tendsto (fun ε : ℝ => eLpNorm
        (fun x => fderiv ℝ (fun y => fderiv ℝ (v ε) y (dirs i)) x (dirs j) -
          fderiv ℝ (fun y => fderiv ℝ u y (dirs i)) x (dirs j)) 2 volume)
        (𝓝[>] 0) (𝓝 0)) := by
  let bump : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩
  let ρ : E → ℝ := bump.normed volume
  have hρ : ContDiff ℝ ∞ ρ := bump.contDiff_normed
  have hc : HasCompactSupport ρ := bump.hasCompactSupport_normed
  have hn : ∀ x, 0 ≤ ρ x := bump.nonneg_normed
  have hm : ∫ x, ρ x = 1 := bump.integral_normed
  have hs : Function.support ρ ⊆ Metric.ball 0 2 := by
    rw [show ρ = bump.normed volume from rfl, bump.support_normed_eq]
  obtain ⟨ε₀,hε₀,L,hL,hLΩ,hbuffer⟩ :=
    exists_uniform_mollify_support_buffer (F := F) volume hK hΩ hKΩ 2
  have huc : HasCompactSupport u := hK.of_isClosed_subset (isClosed_tsupport u) huK
  have hzero : ∀ᵐ x ∂volume, x ∉ K → u x = 0 :=
    Eventually.of_forall fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (huK h))
  refine ⟨fun ε => mollify volume ρ ε u, ε₀,hε₀,K ∪ L,hK.union hL,
    subset_union_left, union_subset hKΩ hLΩ, ?_, tendsto_c2_jets u hu huc hρ hc hn hm⟩
  intro ε hε hεlt
  exact ⟨contDiff_mollify volume hρ hc hε (hu.continuous.memLp_of_hasCompactSupport huc),
    (hbuffer ρ hs u hzero ε hε hεlt).trans subset_union_right⟩

end IndexTheory.Index.C2CompactApproximation
#lint- only unusedArguments simpNF synTaut
