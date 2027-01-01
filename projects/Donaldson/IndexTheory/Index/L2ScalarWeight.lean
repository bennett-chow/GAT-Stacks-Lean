import IndexTheory.Index.SpinorChartCoefficientExtension4
import Mathlib.MeasureTheory.Function.Holder

/-! Actual bounded scalar multiplication on ordinary Euclidean L2 and
recovery from positive local weights. The compact extension is constructed,
and no uniform weight bound or measurable-section inverse is assumed. -/
noncomputable section
namespace IndexTheory.Index.L2ScalarWeight
open MeasureTheory Filter Set CoefficientExtension
open scoped ENNReal Topology ContDiff
variable {E V : Type*} [MeasurableSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] (μ : Measure E)

/-- The actual real L2 multiplier induced by a specified essential-bounded scalar. -/
def multiplier (w : E → ℝ) (hw : MemLp w ∞ μ) : Lp V 2 μ →L[ℝ] Lp V 2 μ :=
  let T : Lp V 2 μ →ₗ[ℝ] Lp V 2 μ :=
    { toFun := fun u => (hw.toLp w) • u
      map_add' := fun u v => Lp.add_smul _ u v
      map_smul' := fun z u => (Lp.smul_comm z (hw.toLp w) u).symm }
  T.mkContinuous ‖hw.toLp w‖ (fun u => Lp.norm_smul_le _ u)

theorem multiplier_ae (w : E → ℝ) (hw : MemLp w ∞ μ) (u : Lp V 2 μ) :
    multiplier μ w hw u =ᵐ[μ] fun x => w x • u x := by
  change ((hw.toLp w) • u : Lp V 2 μ) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (hw.toLp w) u,hw.coeFn_toLp] with x hx hy
  change ((hw.toLp w) • u : Lp V 2 μ) x = (hw.toLp w) x • u x at hx
  rwa [hy] at hx

set_option backward.isDefEq.respectTransparency false in
theorem multiplier_toLp (w : E → ℝ) (hw : MemLp w ∞ μ)
    {u : E → V} (hu : MemLp u 2 μ) :
    multiplier μ w hw (hu.toLp u) = (hw.smul (r := 2) hu).toLp (w • u) := by
  apply Lp.ext
  filter_upwards [multiplier_ae μ w hw (hu.toLp u),hu.coeFn_toLp,
    (hw.smul (r := 2) hu).coeFn_toLp] with x hx hy hz
  rw [hy] at hx
  exact hx.trans (by simpa only [Pi.smul_apply'] using hz.symm)

theorem tendsto_multiplier (w : E → ℝ) (hw : MemLp w ∞ μ)
    {α : Type*} {l : Filter α} {u : α → Lp V 2 μ} {v : Lp V 2 μ}
    (h : Tendsto u l (𝓝 v)) :
    Tendsto (fun n => multiplier μ w hw (u n)) l (𝓝 (multiplier μ w hw v)) :=
  (multiplier μ w hw).continuous.continuousAt.tendsto.comp h

section CompactWeights
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]

theorem memLp_top_compactExtension {K Ω : Set E} (hK : IsCompact K)
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) {w : E → ℝ} (hw : ContDiffOn ℝ ∞ w Ω) :
    MemLp (compactExtension hK hΩ hKΩ w) ∞ μ :=
  (contDiff_compactExtension hK hΩ hKΩ hw).continuous.memLp_top_of_hasCompactSupport
    (hasCompactSupport_compactExtension hK hΩ hKΩ w) μ

/-- The local positive density times an actual supported L2 function is L2;
its bound is obtained from a genuine compact extension of the local density. -/
theorem memLp_weighted_of_ae_support {K Ω : Set E} (hK : IsCompact K)
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) {w : E → ℝ} (hw : ContDiffOn ℝ ∞ w Ω)
    {u : E → V} (hu : MemLp u 2 μ) (hs : ∀ᵐ x ∂μ, x ∉ K → u x = 0) :
    MemLp (fun x => w x • u x) 2 μ := by
  have h : MemLp (fun x => compactExtension hK hΩ hKΩ w x • u x) 2 μ :=
    (memLp_top_compactExtension μ hK hΩ hKΩ hw).smul (r := 2) hu
  refine (memLp_congr_ae ?_).mp h
  filter_upwards [hs] with x hx
  by_cases hk : x ∈ K
  · rw [(compactExtension_eventuallyEq hK hΩ hKΩ w).self_of_nhdsSet hk]
  · simp only [hx hk,smul_zero]

/-- The reciprocal extension is globally bounded by a derived compactness
argument, even when the original positive density is only local. -/
theorem memLp_top_inverseExtension {K Ω : Set E} (hK : IsCompact K)
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) {w : E → ℝ} (hw : ContDiffOn ℝ ∞ w Ω)
    (hpos : ∀ x ∈ Ω, 0 < w x) :
    MemLp (compactExtension hK hΩ hKΩ (fun x => (w x)⁻¹)) ∞ μ :=
  memLp_top_compactExtension μ hK hΩ hKΩ (hw.inv fun x hx => ne_of_gt (hpos x hx))

/-- Multiplying the actual weighted Lp class by the constructed inverse
recovers the original class, using its AE compact support. -/
theorem inverseMultiplier_weighted {K Ω : Set E} (hK : IsCompact K)
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) {w : E → ℝ} (hw : ContDiffOn ℝ ∞ w Ω)
    (hpos : ∀ x ∈ Ω, 0 < w x)
    {u : E → V} (hu : MemLp u 2 μ) (hs : ∀ᵐ x ∂μ, x ∉ K → u x = 0) :
    multiplier μ (compactExtension hK hΩ hKΩ (fun x => (w x)⁻¹))
      (memLp_top_inverseExtension μ hK hΩ hKΩ hw hpos)
      ((memLp_weighted_of_ae_support μ hK hΩ hKΩ hw hu hs).toLp (fun x => w x • u x)) =
        hu.toLp u := by
  apply Lp.ext
  filter_upwards [multiplier_ae μ _ (memLp_top_inverseExtension μ hK hΩ hKΩ hw hpos)
      ((memLp_weighted_of_ae_support μ hK hΩ hKΩ hw hu hs).toLp (fun x => w x • u x)),
    (memLp_weighted_of_ae_support μ hK hΩ hKΩ hw hu hs).coeFn_toLp,hu.coeFn_toLp,hs] with x hm hwx hux hsx
  rw [hm,hwx,hux]
  by_cases hk : x ∈ K
  · rw [(compactExtension_eventuallyEq hK hΩ hKΩ (fun x => (w x)⁻¹)).self_of_nhdsSet hk]
    rw [smul_smul,inv_mul_cancel₀ (ne_of_gt (hpos x (hKΩ hk))),one_smul]
  · simp only [hsx hk,smul_zero]

/-- Actual L2 convergence of weighted approximants survives the constructed
bounded inverse multiplier and converges to the original unweighted class. -/
theorem tendsto_inverseMultiplier {K Ω : Set E} (hK : IsCompact K)
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) {w : E → ℝ} (hw : ContDiffOn ℝ ∞ w Ω)
    (hpos : ∀ x ∈ Ω, 0 < w x)
    {u : E → V} (hu : MemLp u 2 μ) (hs : ∀ᵐ x ∂μ, x ∉ K → u x = 0)
    {α : Type*} {l : Filter α} {un : α → Lp V 2 μ}
    (hlim : Tendsto un l
      (𝓝 ((memLp_weighted_of_ae_support μ hK hΩ hKΩ hw hu hs).toLp (fun x => w x • u x)))) :
    Tendsto (fun n => multiplier μ (compactExtension hK hΩ hKΩ (fun x => (w x)⁻¹))
      (memLp_top_inverseExtension μ hK hΩ hKΩ hw hpos) (un n)) l (𝓝 (hu.toLp u)) := by
  have h := tendsto_multiplier μ _ (memLp_top_inverseExtension μ hK hΩ hKΩ hw hpos) hlim
  rwa [inverseMultiplier_weighted μ hK hΩ hKΩ hw hpos hu hs] at h

end CompactWeights
end IndexTheory.Index.L2ScalarWeight
