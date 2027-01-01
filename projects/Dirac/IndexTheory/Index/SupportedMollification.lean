import IndexTheory.Index.LocalGlobalFirstOrderDistribution
import IndexTheory.Index.L2ApproximateIdentity

/-!
A common compact support buffer for genuine mollification. The buffer and
positive radius bound are constructed from the compact set, open neighborhood,
and kernel support radius, before choosing the kernel or input representative.
-/

noncomputable section

namespace IndexTheory.Index.SupportedMollification

open MeasureTheory MeasureTheory.Measure Filter Set Metric
open L2ApproximateIdentity
open scoped Topology Pointwise

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (μ : Measure E) [IsAddHaarMeasure μ] [IsNegInvariant μ]

theorem exists_uniform_mollify_support_buffer {K Ω : Set E}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (R : ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ L : Set E, IsCompact L ∧ L ⊆ Ω ∧
      ∀ (ρ : E → ℝ), Function.support ρ ⊆ ball 0 R →
      ∀ (u : E → F), (∀ᵐ x ∂μ, x ∉ K → u x = 0) →
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → tsupport (mollify μ ρ ε u) ⊆ L := by
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  let L : Set E := closedBall 0 δ + K
  have hL : IsCompact L := (isCompact_closedBall (0 : E) δ).add hK
  have hLΩ : L ⊆ Ω := by
    rintro z ⟨w, hw, x, hx, rfl⟩
    apply hδΩ
    apply mem_cthickening_of_dist_le (w + x) x δ K hx
    have hw' : ‖w‖ ≤ δ := by simpa only [mem_closedBall, dist_zero_right] using hw
    simpa only [dist_eq_norm, add_sub_cancel_right] using hw'
  have hden : 0 < max R 1 := zero_lt_one.trans_le (le_max_right R 1)
  refine ⟨δ / max R 1, div_pos hδ hden, L, hL, hLΩ, ?_⟩
  intro ρ hρ u hu ε hε hε₀
  have hεδ : ε * R ≤ δ :=
    (mul_le_mul_of_nonneg_left (le_max_left R 1) hε.le).trans
      ((lt_div_iff₀ hden).mp hε₀).le
  apply (tsupport_mollify_subset_of_ae_support μ hρ hK hu hε).trans
  rintro z ⟨w, hw, x, hx, rfl⟩
  exact ⟨w, (closedBall_subset_closedBall hεδ) hw, x, hx, rfl⟩

end IndexTheory.Index.SupportedMollification

namespace IndexTheory.Index.SupportedMollification
open MeasureTheory MeasureTheory.Measure Filter Set Metric
open FirstOrderGraphMollification L2ApproximateIdentity CoefficientExtension
open scoped Topology ContDiff ENNReal NNReal

variable {E V W ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype ι]

/-- The classical expression only uses coefficients on the topological support
of its input. The derivative vanishes on the complement without a regularity premise. -/
theorem firstOrder_eq_of_coefficients_eq_on_tsupport
    {a a' : ι → E → V →L[ℝ] W} {b b' : E → V →L[ℝ] W}
    (v : ι → E) (s : E → V)
    (ha : ∀ x ∈ tsupport s, ∀ j, a j x = a' j x)
    (hb : ∀ x ∈ tsupport s, b x = b' x) :
    firstOrder a b v s = firstOrder a' b' v s := by
  funext x
  by_cases hx : x ∈ tsupport s
  · simp only [firstOrder, ha x hx, hb x hx]
  · have hs : s x = 0 := image_eq_zero_of_notMem_tsupport hx
    have hd : fderiv ℝ s x = 0 := fderiv_of_notMem_tsupport ℝ hx
    simp only [firstOrder, hs, hd, zero_apply, map_zero,
      Finset.sum_const_zero, add_zero]

/-- The topological support of the actual first-order expression stays inside
the topological support of its input, with arbitrary total coefficient fields. -/
theorem tsupport_firstOrder_subset
    (a : ι → E → V →L[ℝ] W) (b : E → V →L[ℝ] W) (v : ι → E) (s : E → V) :
    tsupport (firstOrder a b v s) ⊆ tsupport s := by
  apply closure_minimal _ (isClosed_tsupport s)
  intro x hx
  by_contra hn
  have hs : s x = 0 := image_eq_zero_of_notMem_tsupport hn
  have hd : fderiv ℝ s x = 0 := fderiv_of_notMem_tsupport ℝ hn
  apply hx
  simp only [firstOrder, hs, hd, zero_apply, map_zero,
    Finset.sum_const_zero, add_zero]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [CompleteSpace V] [CompleteSpace W]
  (μ : Measure E) [IsAddHaarMeasure μ] [IsNegInvariant μ]

/-- Local scalar-test data with AE compact support give actual smooth graph
approximants for the original coefficients. Both the support buffer and the
radius bound are constructed internally; the same compact L works for all
sufficiently small positive radii. -/
theorem exists_supported_local_graph_mollification
    {a : ι → E → V →L[ℝ] W} {b : E → V →L[ℝ] W} (v : ι → E)
    {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (ha : ∀ j, ContDiffOn ℝ ∞ (a j) Ω) (hb : ContDiffOn ℝ ∞ b Ω)
    {u : E → V} (hu : MemLp u 2 μ) {f : E → W} (hf : MemLp f 2 μ)
    (huK : ∀ᵐ x ∂μ, x ∉ K → u x = 0) (hfK : ∀ᵐ x ∂μ, x ∉ K → f x = 0)
    (hloc : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x, φ x • f x ∂μ) =
        -(∑ j, ∫ x, fderiv ℝ φ x (v j) • a j x (u x) ∂μ) -
          (∑ j, ∫ x, φ x • (fderiv ℝ (a j) x (v j)) (u x) ∂μ) +
            ∫ x, φ x • b x (u x) ∂μ)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ x, 0 ≤ ρ x) (hm : ∫ x, ρ x ∂μ = 1) :
    (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ L : Set E, IsCompact L ∧ L ⊆ Ω ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ContDiff ℝ ∞ (mollify μ ρ ε u) ∧
        tsupport (mollify μ ρ ε u) ⊆ L ∧
        tsupport (firstOrder a b v (mollify μ ρ ε u)) ⊆ L ∧
        MemLp (mollify μ ρ ε u) 2 μ ∧
        MemLp (firstOrder a b v (mollify μ ρ ε u)) 2 μ) ∧
      Tendsto (fun ε : ℝ => eLpNorm (mollify μ ρ ε u - u) 2 μ) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun ε : ℝ => eLpNorm (firstOrder a b v (mollify μ ρ ε u) - f) 2 μ)
        (𝓝[>] 0) (𝓝 0) := by
  let ae : ι → E → V →L[ℝ] W := fun j => compactExtension hK hΩ hKΩ (a j)
  let be : E → V →L[ℝ] W := compactExtension hK hΩ hKΩ b
  have hae : ∀ j, ContDiff ℝ ∞ (ae j) := fun j => contDiff_compactExtension hK hΩ hKΩ (ha j)
  have haec : ∀ j, HasCompactSupport (ae j) := fun j => hasCompactSupport_compactExtension hK hΩ hKΩ (a j)
  have hbe : ContDiff ℝ ∞ be := contDiff_compactExtension hK hΩ hKΩ hb
  have hbec : HasCompactSupport be := hasCompactSupport_compactExtension hK hΩ hKΩ b
  have hwe : WeakEquation μ ae be v u f :=
    LocalGlobalWeakEquation.weakEquation_compactExtension_of_local_tests μ a b v u f
      hK hΩ hKΩ huK hfK hloc
  obtain ⟨U,hU,hKU,hηU⟩ := eventually_nhdsSet_iff_exists.mp
    (compactCutoff_spec hK hΩ hKΩ).2.2.2.1
  obtain ⟨R,_,hR⟩ := hc.isCompact.isBounded.exists_pos_norm_lt
  have hρR : Function.support ρ ⊆ ball 0 R := fun x hx => by
    simpa only [mem_ball, dist_zero_right] using hR x (subset_closure hx)
  obtain ⟨ε₀,hε₀,L,hL,hLU,hsupp⟩ := exists_uniform_mollify_support_buffer (F := V) μ hK
    (hU.inter hΩ) (fun x hx => ⟨hKU hx,hKΩ hx⟩) R
  have he (ε : ℝ) (hε : 0 < ε) (he : ε < ε₀) :
      firstOrder ae be v (mollify μ ρ ε u) = firstOrder a b v (mollify μ ρ ε u) := by
    apply firstOrder_eq_of_coefficients_eq_on_tsupport
    · intro x hx j
      have hxU := (hLU (hsupp ρ hρR u huK ε hε he hx)).1
      simp only [ae, compactExtension, hηU x hxU, one_smul]
    · intro x hx
      have hxU := (hLU (hsupp ρ hρR u huK ε hε he hx)).1
      simp only [be, compactExtension, hηU x hxU, one_smul]
  choose C hC using fun j => (hae j).lipschitzWith_of_hasCompactSupport (haec j) (by simp)
  obtain ⟨Cb,hCb⟩ := hbe.lipschitzWith_of_hasCompactSupport hbec (by simp)
  have hg := tendsto_graph_mollify_of_compact_coefficients μ hae haec hbe hbec v hu hf hwe hρ hc hn hm
  refine ⟨⟨ε₀,hε₀,L,hL,fun x hx => (hLU hx).2,?_⟩,hg.1,?_⟩
  · intro ε hε hεlt
    have hs := hsupp ρ hρR u huK ε hε hεlt
    refine ⟨contDiff_mollify μ hρ hc hε hu, hs,
      (tsupport_firstOrder_subset a b v _).trans hs, ?_, ?_⟩
    · exact (scalar_kernel_bound μ hρ.continuous hc hn hm hε u hu).2.1
    · rw [← he ε hε hεlt]
      exact memLp_firstOrder_mollify μ (fun j => (hae j).of_le (by simp)) hC hCb
        v hu hf hwe hρ hc hn hm hε
  · apply hg.2.congr'
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds hε₀).filter_mono nhdsWithin_le_nhds] with ε hε hεlt
    rw [he ε hε hεlt]

end IndexTheory.Index.SupportedMollification
