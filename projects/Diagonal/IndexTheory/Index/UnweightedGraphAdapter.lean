import IndexTheory.Index.L2ScalarWeight
import IndexTheory.Index.SupportedMollification

/-!
Smooth unweighting on the actual compact support buffer. The inverse weight is
extended by the genuine compact cutoff. The operator identity consumes an
explicit universal conjugation law for supported smooth tests, without any
measure, coefficient regularity, or formal-adjoint assumption.
-/

noncomputable section

namespace IndexTheory.Index.UnweightedGraphAdapter

open Filter Set FirstOrderGraphMollification SupportedMollification CoefficientExtension
open scoped ContDiff Topology

variable {E V W ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype ι]

theorem smooth_unweight_of_test_conjugation
    (a : ι → E → V →L[ℝ] W) (b : E → V →L[ℝ] W)
    (aT : ι → E → V →L[ℝ] W) (bT : E → V →L[ℝ] W) (v : ι → E)
    {L Ω : Set E} (hL : IsCompact L) (hΩ : IsOpen Ω) (hLΩ : L ⊆ Ω)
    {w : E → ℝ} (hw : ContDiffOn ℝ ∞ w Ω) (hwpos : ∀ x ∈ Ω, 0 < w x)
    {s : E → V} (hs : ContDiff ℝ ∞ s) (hsL : tsupport s ⊆ L)
    (hconj : ∀ ψ : E → V, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      firstOrder aT bT v (fun x => w x • ψ x) =
        fun x => w x • firstOrder a b v ψ x) :
    let r := compactExtension hL hΩ hLΩ (fun x => (w x)⁻¹)
    let ψ := fun x => r x • s x
    ContDiff ℝ ∞ ψ ∧ tsupport ψ ⊆ L ∧ HasCompactSupport ψ ∧
      (fun x => w x • ψ x) = s ∧
      firstOrder a b v ψ = (fun x => r x • firstOrder aT bT v s x) := by
  let r := compactExtension hL hΩ hLΩ (fun x => (w x)⁻¹)
  let ψ := fun x => r x • s x
  have hr : ContDiff ℝ ∞ r :=
    contDiff_compactExtension hL hΩ hLΩ (hw.inv (fun x hx => (hwpos x hx).ne'))
  have hψ : ContDiff ℝ ∞ ψ := hr.smul hs
  have hψL : tsupport ψ ⊆ L := (tsupport_smul_subset_right _ _).trans hsL
  have hψc : HasCompactSupport ψ := hL.of_isClosed_subset (isClosed_tsupport ψ) hψL
  have hr_eq (x : E) (hx : x ∈ L) : r x = (w x)⁻¹ :=
    (compactExtension_eventuallyEq hL hΩ hLΩ (fun x => (w x)⁻¹)).self_of_nhdsSet hx
  have hwψ : (fun x => w x • ψ x) = s := by
    funext x
    by_cases hx : x ∈ L
    · change w x • (r x • s x) = s x
      rw [hr_eq x hx, smul_smul, mul_inv_cancel₀ (hwpos x (hLΩ hx)).ne', one_smul]
    · have hsx : s x = 0 := image_eq_zero_of_notMem_tsupport (fun hxs => hx (hsL hxs))
      simp only [ψ, hsx, smul_zero]
  have hPt : firstOrder aT bT v s = fun x => w x • firstOrder a b v ψ x := by
    simpa only [hwψ] using hconj ψ hψ hψc (hψL.trans hLΩ)
  refine ⟨hψ, hψL, hψc, hwψ, ?_⟩
  change firstOrder a b v ψ = fun x => r x • firstOrder aT bT v s x
  funext x
  rw [hPt]
  change firstOrder a b v ψ x = r x • (w x • firstOrder a b v ψ x)
  by_cases hx : x ∈ L
  · rw [hr_eq x hx, smul_smul, inv_mul_cancel₀ (hwpos x (hLΩ hx)).ne', one_smul]
  · have hPx : firstOrder a b v ψ x = 0 :=
      image_eq_zero_of_notMem_tsupport
        (fun hxs => hx (hψL (tsupport_firstOrder_subset a b v ψ hxs)))
    simp only [hPx, smul_zero]

end IndexTheory.Index.UnweightedGraphAdapter

noncomputable section
namespace IndexTheory.Index.UnweightedGraphAdapter
open MeasureTheory Filter Set CoefficientExtension L2ScalarWeight
open scoped Topology ContDiff ENNReal
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] (μ : Measure E)

/-- Raw representatives with eventual L2 membership can be unweighted using
the actual bounded inverse multiplier. No uniform weight bound is assumed. -/
theorem tendsto_inverseExtension_eLpNorm
    {L Ω : Set E} (hL : IsCompact L) (hΩ : IsOpen Ω) (hLΩ : L ⊆ Ω)
    {w : E → ℝ} (hw : ContDiffOn ℝ ∞ w Ω) (hpos : ∀ x ∈ Ω, 0 < w x)
    {u : E → V} (hu : MemLp u 2 μ) (huL : ∀ᵐ x ∂μ, x ∉ L → u x = 0)
    {α : Type*} {l : Filter α} {s : α → E → V}
    (hs : ∀ᶠ n in l, MemLp (s n) 2 μ)
    (hlim : Tendsto (fun n => eLpNorm (s n - (fun x => w x • u x)) 2 μ) l (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      ((fun x => compactExtension hL hΩ hLΩ (fun x => (w x)⁻¹) x • s n x) - u) 2 μ)
      l (𝓝 0) := by
  classical
  let U : α → Lp V 2 μ := fun n => if h : MemLp (s n) 2 μ then h.toLp (s n) else 0
  have hU : ∀ᶠ n in l, (U n : E → V) =ᵐ[μ] s n := by
    filter_upwards [hs] with n hn
    simpa only [U, dite_eq_left hn] using hn.coeFn_toLp
  have hwu := memLp_weighted_of_ae_support μ hL hΩ hLΩ hw hu huL
  have hlimU : Tendsto U l (𝓝 (hwu.toLp (fun x => w x • u x))) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm U _ hwu).mpr
    apply hlim.congr'
    filter_upwards [hU] with n hn
    exact (eLpNorm_congr_ae (hn.sub EventuallyEq.rfl)).symm
  have hT := tendsto_inverseMultiplier μ hL hΩ hLΩ hw hpos hu huL hlimU
  have hraw := (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ u hu).mp hT
  apply hraw.congr'
  filter_upwards [hU] with n hn
  apply eLpNorm_congr_ae
  apply EventuallyEq.sub _ EventuallyEq.rfl
  exact (multiplier_ae μ _ (memLp_top_inverseExtension μ hL hΩ hLΩ hw hpos) (U n)).trans
    (hn.mono fun x hx => by dsimp only; rw [hx])

end IndexTheory.Index.UnweightedGraphAdapter

namespace IndexTheory.Index.UnweightedGraphAdapter
open MeasureTheory Filter Set CoefficientExtension L2ScalarWeight
open FirstOrderGraphMollification SupportedMollification
open scoped Topology ContDiff ENNReal
variable {E V W ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype ι]
  (μ : Measure E)

/-- The actual supported smooth approximants are unweighted using a constructed
compact reciprocal. The geometric conjugation law is an explicit universal
smooth-test input; both unweighted graph limits are conclusions. -/
theorem unweight_supported_graph_approximation
    (a : ι → E → V →L[ℝ] W) (b : E → V →L[ℝ] W)
    (aT : ι → E → V →L[ℝ] W) (bT : E → V →L[ℝ] W) (v : ι → E)
    {L Ω : Set E} (hL : IsCompact L) (hΩ : IsOpen Ω) (hLΩ : L ⊆ Ω)
    {w : E → ℝ} (hw : ContDiffOn ℝ ∞ w Ω) (hpos : ∀ x ∈ Ω, 0 < w x)
    (hconj : ∀ ψ : E → V, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      firstOrder aT bT v (fun x => w x • ψ x) = fun x => w x • firstOrder a b v ψ x)
    {u : E → V} (hu : MemLp u 2 μ) (huL : ∀ᵐ x ∂μ, x ∉ L → u x = 0)
    {f : E → W} (hf : MemLp f 2 μ) (hfL : ∀ᵐ x ∂μ, x ∉ L → f x = 0)
    {α : Type*} {l : Filter α} {s : α → E → V}
    (hs : ∀ᶠ n in l, ContDiff ℝ ∞ (s n) ∧ tsupport (s n) ⊆ L ∧
      MemLp (s n) 2 μ ∧ MemLp (firstOrder aT bT v (s n)) 2 μ)
    (hlimu : Tendsto (fun n => eLpNorm (s n - (fun x => w x • u x)) 2 μ) l (𝓝 0))
    (hlimf : Tendsto (fun n => eLpNorm
      (firstOrder aT bT v (s n) - (fun x => w x • f x)) 2 μ) l (𝓝 0)) :
    let r := compactExtension hL hΩ hLΩ (fun x => (w x)⁻¹)
    let ψ := fun n x => r x • s n x
    (∀ᶠ n in l, ContDiff ℝ ∞ (ψ n) ∧ tsupport (ψ n) ⊆ L ∧
      HasCompactSupport (ψ n) ∧ tsupport (firstOrder a b v (ψ n)) ⊆ L ∧
      MemLp (ψ n) 2 μ ∧ MemLp (firstOrder a b v (ψ n)) 2 μ ∧
      firstOrder a b v (ψ n) = (fun x => r x • firstOrder aT bT v (s n) x)) ∧
      Tendsto (fun n => eLpNorm (ψ n - u) 2 μ) l (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (firstOrder a b v (ψ n) - f) 2 μ) l (𝓝 0) := by
  let r := compactExtension hL hΩ hLΩ (fun x => (w x)⁻¹)
  let ψ := fun n x => r x • s n x
  have hr : MemLp r ∞ μ := memLp_top_inverseExtension μ hL hΩ hLΩ hw hpos
  have htests : ∀ᶠ n in l, ContDiff ℝ ∞ (ψ n) ∧ tsupport (ψ n) ⊆ L ∧
      HasCompactSupport (ψ n) ∧ tsupport (firstOrder a b v (ψ n)) ⊆ L ∧
      MemLp (ψ n) 2 μ ∧ MemLp (firstOrder a b v (ψ n)) 2 μ ∧
      firstOrder a b v (ψ n) = (fun x => r x • firstOrder aT bT v (s n) x) := by
    filter_upwards [hs] with n hn
    obtain ⟨hψ,hψL,hψc,_,hP⟩ := smooth_unweight_of_test_conjugation a b aT bT v
      hL hΩ hLΩ hw hpos hn.1 hn.2.1 hconj
    refine ⟨hψ,hψL,hψc,(tsupport_firstOrder_subset a b v _).trans hψL,
      hr.smul (r := 2) hn.2.2.1,?_,hP⟩
    rw [hP]
    exact hr.smul (r := 2) hn.2.2.2
  refine ⟨htests,?_,?_⟩
  · exact tendsto_inverseExtension_eLpNorm μ hL hΩ hLΩ hw hpos hu huL
      (hs.mono fun _ hn => hn.2.2.1) hlimu
  · have h := tendsto_inverseExtension_eLpNorm μ hL hΩ hLΩ hw hpos hf hfL
      (hs.mono fun _ hn => hn.2.2.2) hlimf
    apply h.congr'
    filter_upwards [htests] with n hn
    rw [hn.2.2.2.2.2.2]

end IndexTheory.Index.UnweightedGraphAdapter

namespace IndexTheory.Index.UnweightedGraphAdapter

open MeasureTheory MeasureTheory.Measure Filter Set CoefficientExtension L2ScalarWeight
open FirstOrderGraphMollification SupportedMollification L2ApproximateIdentity
open scoped Topology ContDiff ENNReal

variable {E V W ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [Fintype ι]
  (μ : Measure E) [IsAddHaarMeasure μ] [IsNegInvariant μ]

/-- Genuine mollification followed by the same compact reciprocal yields the
unweighted graph limits. The support buffer is constructed from the original
compact support and the mollifier; no approximating family is assumed. -/
theorem exists_unweighted_local_graph_mollification
    (a : ι → E → V →L[ℝ] W) (b : E → V →L[ℝ] W)
    (aT : ι → E → V →L[ℝ] W) (bT : E → V →L[ℝ] W) (v : ι → E)
    {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (haT : ∀ j, ContDiffOn ℝ ∞ (aT j) Ω) (hbT : ContDiffOn ℝ ∞ bT Ω)
    {w : E → ℝ} (hw : ContDiffOn ℝ ∞ w Ω) (hpos : ∀ x ∈ Ω, 0 < w x)
    (hconj : ∀ ψ : E → V, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      firstOrder aT bT v (fun x => w x • ψ x) =
        fun x => w x • firstOrder a b v ψ x)
    {u : E → V} (hu : MemLp u 2 μ) {f : E → W} (hf : MemLp f 2 μ)
    (huK : ∀ᵐ x ∂μ, x ∉ K → u x = 0) (hfK : ∀ᵐ x ∂μ, x ∉ K → f x = 0)
    (hloc : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x, φ x • (w x • f x) ∂μ) =
        -(∑ j, ∫ x, fderiv ℝ φ x (v j) • aT j x (w x • u x) ∂μ) -
          (∑ j, ∫ x, φ x • (fderiv ℝ (aT j) x (v j)) (w x • u x) ∂μ) +
            ∫ x, φ x • bT x (w x • u x) ∂μ)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ x, 0 ≤ ρ x) (hm : ∫ x, ρ x ∂μ = 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ L : Set E, ∃ hL : IsCompact L, ∃ hLΩ : L ⊆ Ω,
      K ⊆ L ∧
      let r := compactExtension hL hΩ hLΩ (fun x => (w x)⁻¹)
      let ψ := fun ε x => r x • mollify μ ρ ε (fun y => w y • u y) x
      (∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ContDiff ℝ ∞ (ψ ε) ∧ tsupport (ψ ε) ⊆ L ∧ HasCompactSupport (ψ ε) ∧
          tsupport (firstOrder a b v (ψ ε)) ⊆ L ∧
          MemLp (ψ ε) 2 μ ∧ MemLp (firstOrder a b v (ψ ε)) 2 μ ∧
          (fun x => w x • ψ ε x) = mollify μ ρ ε (fun y => w y • u y) ∧
          firstOrder a b v (ψ ε) =
            (fun x => r x • firstOrder aT bT v (mollify μ ρ ε (fun y => w y • u y)) x)) ∧
        Tendsto (fun ε : ℝ => eLpNorm (ψ ε - u) 2 μ) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun ε : ℝ => eLpNorm (firstOrder a b v (ψ ε) - f) 2 μ)
          (𝓝[>] 0) (𝓝 0) := by
  have hwu := memLp_weighted_of_ae_support μ hK hΩ hKΩ hw hu huK
  have hwf := memLp_weighted_of_ae_support μ hK hΩ hKΩ hw hf hfK
  have hwuK : ∀ᵐ x ∂μ, x ∉ K → w x • u x = 0 :=
    huK.mono fun x hx hnot => by rw [hx hnot, smul_zero]
  have hwfK : ∀ᵐ x ∂μ, x ∉ K → w x • f x = 0 :=
    hfK.mono fun x hx hnot => by rw [hx hnot, smul_zero]
  obtain ⟨⟨ε₀, hε₀, L₀, hL₀, hL₀Ω, hsmall⟩, hlimu, hlimf⟩ :=
    exists_supported_local_graph_mollification μ v hK hΩ hKΩ haT hbT
      hwu hwf hwuK hwfK hloc hρ hc hn hm
  let L := K ∪ L₀
  have hL : IsCompact L := hK.union hL₀
  have hLΩ : L ⊆ Ω := union_subset hKΩ hL₀Ω
  have hKL : K ⊆ L := subset_union_left
  have hL₀L : L₀ ⊆ L := subset_union_right
  have huL : ∀ᵐ x ∂μ, x ∉ L → u x = 0 :=
    huK.mono fun _ hx hnot => hx (fun hk => hnot (hKL hk))
  have hfL : ∀ᵐ x ∂μ, x ∉ L → f x = 0 :=
    hfK.mono fun _ hx hnot => hx (fun hk => hnot (hKL hk))
  let s := fun ε => mollify μ ρ ε (fun x => w x • u x)
  have hs : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContDiff ℝ ∞ (s ε) ∧ tsupport (s ε) ⊆ L ∧
      MemLp (s ε) 2 μ ∧ MemLp (firstOrder aT bT v (s ε)) 2 μ := by
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds hε₀).filter_mono nhdsWithin_le_nhds] with ε hε hεlt
    have h := hsmall ε hε hεlt
    exact ⟨h.1, h.2.1.trans hL₀L, h.2.2.2.1, h.2.2.2.2⟩
  have hresult := unweight_supported_graph_approximation μ a b aT bT v
    hL hΩ hLΩ hw hpos hconj hu huL hf hfL hs hlimu hlimf
  refine ⟨ε₀, hε₀, L, hL, hLΩ, hKL, ?_, hresult.2⟩
  intro ε hε hεlt
  have h := hsmall ε hε hεlt
  obtain ⟨hψ, hψL, hψc, hwψ, hP⟩ := smooth_unweight_of_test_conjugation a b aT bT v
    hL hΩ hLΩ hw hpos h.1 (h.2.1.trans hL₀L) hconj
  have hr := memLp_top_inverseExtension μ hL hΩ hLΩ hw hpos
  refine ⟨hψ, hψL, hψc, (tsupport_firstOrder_subset a b v _).trans hψL,
    hr.smul (r := 2) h.2.2.2.1, ?_, hwψ, hP⟩
  rw [hP]
  exact hr.smul (r := 2) h.2.2.2.2

end IndexTheory.Index.UnweightedGraphAdapter

