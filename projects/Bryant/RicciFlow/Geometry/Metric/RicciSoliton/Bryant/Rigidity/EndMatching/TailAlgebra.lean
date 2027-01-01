/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.TailEstimates
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.Exponential

/-! # Uniform arithmetic of scalar and tensor component errors on a Cartesian end -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace BryantBlueprint

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- Filter form of an exterior estimate, retaining one common rate on all directions. -/
theorem tailExp_iff_eventually {H : E → ℝ} {u : E → F} :
    TailExp H u ↔ ∃ C > 0, ∃ b > 0, ∀ᶠ x in comap H atTop,
      ‖u x‖ ≤ C * Real.exp (-b * H x) := by
  constructor
  · rintro ⟨C, hC, b, hb, S, hS⟩
    exact ⟨C, hC, b, hb, (tendsto_comap.eventually (eventually_gt_atTop S)).mono hS⟩
  · rintro ⟨C, hC, b, hb, he⟩
    obtain ⟨S, hS⟩ := eventually_atTop.mp (eventually_comap.mp he)
    exact ⟨C, hC, b, hb, S, fun x hx => hS (H x) hx.le x rfl⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A radial one-dimensional error has the same estimate as a Cartesian function. -/
theorem ExpSmall.comp_height {u : ℝ → ℝ} (hu : ExpSmall u) (H : E → ℝ) :
    TailExp H (fun x => u (H x)) := by
  obtain ⟨C, hC, b, hb, he⟩ := hu
  exact tailExp_iff_eventually.mpr ⟨C, hC, b, hb, tendsto_comap.eventually he⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- A decaying error tends uniformly to zero at large height. -/
theorem TailExp.tendsto_zero {H : E → ℝ} {f : E → F} (hf : TailExp H f) :
    Tendsto f (comap H atTop) (𝓝 0) := by
  obtain ⟨C, hC, b, hb, he⟩ := tailExp_iff_eventually.mp hf
  have h₀ : ExpSmall (fun s : ℝ => C * Real.exp (-b * s)) :=
    ⟨C, hC, b, hb, .of_forall (fun s => (abs_of_pos (mul_pos hC (Real.exp_pos _))).le)⟩
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (.of_forall (fun _ => norm_nonneg _)) he (h₀.tendsto_zero.comp tendsto_comap))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- An eventual bounded multiplier preserves an exterior estimate. -/
theorem TailExp.of_norm_le_mul {H : E → ℝ} {u v : E → F} (hu : TailExp H u)
    {K : ℝ} (hK : 0 < K) (he : ∀ᶠ x in comap H atTop, ‖v x‖ ≤ K * ‖u x‖) : TailExp H v := by
  obtain ⟨C, hC, b, hb, hC'⟩ := tailExp_iff_eventually.mp hu
  refine tailExp_iff_eventually.mpr ⟨K * C, mul_pos hK hC, b, hb, ?_⟩
  filter_upwards [hC', he] with x hx h
  exact h.trans ((mul_le_mul_of_nonneg_left hx hK.le).trans_eq (mul_assoc ..).symm)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem TailExp.congr {H : E → ℝ} {u v : E → F} (hu : TailExp H u)
    (he : u =ᶠ[comap H atTop] v) : TailExp H v :=
  hu.of_norm_le_mul (K := 1) (by norm_num) (he.mono (fun _ h => by rw [h, one_mul]))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem TailExp.neg {H : E → ℝ} {u : E → F} (hu : TailExp H u) : TailExp H (fun x => -u x) :=
  hu.of_norm_le_mul (K := 1) (by norm_num) (.of_forall (fun _ => by rw [norm_neg, one_mul]))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem TailExp.abs {H : E → ℝ} {u : E → ℝ} (hu : TailExp H u) : TailExp H (fun x => |u x|) :=
  hu.of_norm_le_mul (K := 1) (by norm_num) (.of_forall (fun _ => by simp))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem TailExp.sub {H : E → ℝ} {f g : E → F} (hf : TailExp H f) (hg : TailExp H g) :
    TailExp H (fun x => f x - g x) := by simpa [sub_eq_add_neg] using hf.add hg.neg

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A polynomial in the height is absorbed by reducing the exponential rate. -/
theorem TailExp.pow_mul {H : E → ℝ} {u : E → ℝ} (hu : TailExp H u) (n : ℕ) :
    TailExp H (fun x => H x ^ n * u x) := by
  obtain ⟨C, hC, b, hb, hbnd⟩ := tailExp_iff_eventually.mp hu
  have hh : ExpSmall (fun t : ℝ => C * Real.exp (-b * t)) :=
    ⟨C, hC, b, hb, .of_forall (fun t => (abs_of_pos (mul_pos hC (Real.exp_pos _))).le)⟩
  apply ((hh.pow_mul n).comp_height H).of_norm_le_mul (K := 1) (by norm_num)
  filter_upwards [hbnd] with x hx
  simpa only [norm_mul, one_mul, Real.norm_eq_abs, abs_of_pos hC, abs_of_pos (Real.exp_pos _)]
    using mul_le_mul_of_nonneg_left hx (norm_nonneg (H x ^ n))

/-- The zeroth shell jet is the uniform scalar estimate. -/
theorem ShellJetDecay.value {u : Euc 4 → ℝ} (hu : ShellJetDecay u) : TailExp norm u := by
  obtain ⟨C, hC, b, hb, S, hS⟩ := hu 0
  exact ⟨C, hC, b, hb, S, fun x hx => by simpa using hS x hx 0 le_rfl⟩

/-- A difference of polynomially controlled Cartesian functions has polynomial jets. -/
theorem PolynomialJetGrowth.sub_on {U : Set E} (hU : IsOpen U)
    (hUt : U ∈ comap (norm : E → ℝ) atTop) {f g : E → F}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (hF : PolynomialJetGrowth f) (hG : PolynomialJetGrowth g) :
    PolynomialJetGrowth (fun x => f x - g x) := by
  intro n
  obtain ⟨k, hk⟩ := hF n
  obtain ⟨l, hl⟩ := hG n
  refine ⟨max k l + 1, ?_⟩
  filter_upwards [hk, hl, hUt, tendsto_comap.eventually (eventually_ge_atTop (2 : ℝ))]
    with x h₁ h₂ hx hx₂
  intro i hi
  have hx₁ : 1 ≤ ‖x‖ := by linarith
  change ‖iteratedFDeriv ℝ i (f - g) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply ((hf.contDiffAt (hU.mem_nhds hx)).of_le (by simp))
    ((hg.contDiffAt (hU.mem_nhds hx)).of_le (by simp))]
  apply (norm_sub_le _ _).trans
  have hmax (k' : ℕ) (hk' : k' ≤ max k l) : ‖x‖ ^ k' ≤ ‖x‖ ^ max k l :=
    pow_le_pow_right₀ hx₁ hk'
  apply (add_le_add ((h₁ i hi).trans (hmax k (le_max_left ..)))
    ((h₂ i hi).trans (hmax l (le_max_right ..)))).trans
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_left hx₂ (pow_nonneg (norm_nonneg x) (max k l))]

end BryantBlueprint
