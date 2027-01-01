import IndexTheory.Index.FirstJetScalarMultiplier
import Mathlib.Tactic.Module

/-! The literal ordered second-jet product rule and convergence under one
fixed compact scalar multiplier. -/
noncomputable section
namespace IndexTheory.Index.SecondJetScalarMultiplier
open MeasureTheory Filter Set FirstJetScalarMultiplier
open scoped ENNReal Topology ContDiff
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Both ordered cross terms occur in the genuine second scalar product rule. -/
theorem second_smul_rule {r : E → ℝ} {u : E → V}
    (hr : ContDiff ℝ ∞ r) (hu : ContDiff ℝ ∞ u) (v w x : E) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => r z • u z) y v) x w =
      fderiv ℝ (fun y => fderiv ℝ r y v) x w • u x +
      fderiv ℝ r x v • fderiv ℝ u x w +
      fderiv ℝ r x w • fderiv ℝ u x v +
      r x • fderiv ℝ (fun y => fderiv ℝ u y v) x w := by
  have hdr : ContDiff ℝ ∞ (fun y => fderiv ℝ r y v) :=
    (hr.fderiv_right (by simp)).clm_apply contDiff_const
  have hdu : ContDiff ℝ ∞ (fun y => fderiv ℝ u y v) :=
    (hu.fderiv_right (by simp)).clm_apply contDiff_const
  have he : (fun y => fderiv ℝ (fun z => r z • u z) y v) =
      (fun y => fderiv ℝ r y v • u y + r y • fderiv ℝ u y v) := by
    funext y
    rw [fderiv_fun_smul (hr.differentiable (by simp) y) (hu.differentiable (by simp) y)]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    exact add_comm _ _
  have hA : DifferentiableAt ℝ (fun y => fderiv ℝ r y v • u y) x :=
    (hdr.differentiable (by simp) x).smul (hu.differentiable (by simp) x)
  have hB : DifferentiableAt ℝ (fun y => r y • fderiv ℝ u y v) x :=
    (hr.differentiable (by simp) x).smul (hdu.differentiable (by simp) x)
  rw [he, fderiv_fun_add hA hB,
    fderiv_fun_smul (hdr.differentiable (by simp) x) (hu.differentiable (by simp) x),
    fderiv_fun_smul (hr.differentiable (by simp) x) (hdu.differentiable (by simp) x)]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  abel

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E)

/-- The ordered second derivative of a compact smooth scalar coefficient
is genuinely essentially bounded. -/
theorem memLp_top_second_multiplier {r : E → ℝ}
    (hr : ContDiff ℝ ∞ r) (hc : HasCompactSupport r) (v w : E) :
    MemLp (fun x => fderiv ℝ (fun y => fderiv ℝ r y v) x w) ∞ μ :=
  memLp_top_directional_multiplier μ
    ((hr.fderiv_right (by simp)).clm_apply contDiff_const) (hc.fderiv_apply ℝ v) w

/-- The ordered second derivative of each multiplied smooth approximant
converges to the four-term expression formed from the same four L2 limits. -/
theorem tendsto_secondJet_smul_eLpNorm {r : E → ℝ}
    (hr : ContDiff ℝ ∞ r) (hc : HasCompactSupport r) (v w : E)
    {u uv uw uvw : E → V} (hu : MemLp u 2 μ) (huv : MemLp uv 2 μ)
    (huw : MemLp uw 2 μ) (huvw : MemLp uvw 2 μ)
    {α : Type*} {l : Filter α} {s : α → E → V}
    (hs : ∀ᶠ n in l, ContDiff ℝ ∞ (s n) ∧ MemLp (s n) 2 μ ∧
      MemLp (fun x => fderiv ℝ (s n) x v) 2 μ ∧
      MemLp (fun x => fderiv ℝ (s n) x w) 2 μ ∧
      MemLp (fun x => fderiv ℝ (fun y => fderiv ℝ (s n) y v) x w) 2 μ)
    (hlimU : Tendsto (fun n => eLpNorm (s n - u) 2 μ) l (𝓝 0))
    (hlimV : Tendsto (fun n => eLpNorm ((fun x => fderiv ℝ (s n) x v) - uv) 2 μ) l (𝓝 0))
    (hlimW : Tendsto (fun n => eLpNorm ((fun x => fderiv ℝ (s n) x w) - uw) 2 μ) l (𝓝 0))
    (hlimVW : Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ (s n) y v) x w) - uvw) 2 μ) l (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ (fun z => r z • s n z) y v) x w) -
        (fun x => fderiv ℝ (fun y => fderiv ℝ r y v) x w • u x +
          fderiv ℝ r x v • uw x + fderiv ℝ r x w • uv x + r x • uvw x)) 2 μ)
      l (𝓝 0) := by
  have h0 := hr.continuous.memLp_top_of_hasCompactSupport hc μ
  have hv := memLp_top_directional_multiplier μ hr hc v
  have hw := memLp_top_directional_multiplier μ hr hc w
  have hvw := memLp_top_second_multiplier μ hr hc v w
  have hA := tendsto_smul_eLpNorm μ hvw hu (hs.mono fun _ h => h.2.1) hlimU
  have hB := tendsto_smul_eLpNorm μ hv huw (hs.mono fun _ h => h.2.2.2.1) hlimW
  have hC := tendsto_smul_eLpNorm μ hw huv (hs.mono fun _ h => h.2.2.1) hlimV
  have hD := tendsto_smul_eLpNorm μ h0 huvw (hs.mono fun _ h => h.2.2.2.2) hlimVW
  have hmA := hs.mono fun _ h => hvw.smul (r := 2) h.2.1
  have hmB := hs.mono fun _ h => hv.smul (r := 2) h.2.2.2.1
  have hmC := hs.mono fun _ h => hw.smul (r := 2) h.2.2.1
  have hmD := hs.mono fun _ h => h0.smul (r := 2) h.2.2.2.2
  have hAB := tendsto_add_eLpNorm μ (hvw.smul (r := 2) hu) (hv.smul (r := 2) huw)
    hmA hmB hA hB
  have hABC := tendsto_add_eLpNorm μ
    ((hvw.smul (r := 2) hu).add (hv.smul (r := 2) huw)) (hw.smul (r := 2) huv)
    (hmA.and hmB |>.mono fun _ h => h.1.add h.2) hmC hAB hC
  have hABCD := tendsto_add_eLpNorm μ
    (((hvw.smul (r := 2) hu).add (hv.smul (r := 2) huw)).add (hw.smul (r := 2) huv))
    (h0.smul (r := 2) huvw)
    ((hmA.and hmB).and hmC |>.mono fun _ h => (h.1.1.add h.1.2).add h.2) hmD hABC hD
  apply hABCD.congr'
  filter_upwards [hs] with n hn
  congr 1
  funext x
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply', second_smul_rule hr hn.1]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem inverse_secondJet_algebra
    (r rv rw rvw a av aw avw : ℝ) (u uv uw uvw : V)
    (h0 : r*a = 1) (hv : rv*a+r*av = 0) (hw : rw*a+r*aw = 0)
    (hvw : rvw*a+rv*aw+rw*av+r*avw = 0) :
    rvw • (a • u) + rv • (aw • u + a • uw) + rw • (av • u + a • uv) +
      r • (avw • u + av • uw + aw • uv + a • uvw) = uvw := by
  calc
    _ = (rvw*a+rv*aw+rw*av+r*avw) • u +
        (rv*a+r*av) • uw + (rw*a+r*aw) • uv + (r*a) • uvw := by module
    _ = uvw := by rw [hvw,hv,hw,h0]; simp

variable [FiniteDimensional ℝ E]
open CoefficientExtension

omit [MeasurableSpace E] [BorelSpace E] in
/-- The compact reciprocal cancels the complete ordered weighted second jet.
The identity comes from the actual reciprocal germ, differentiated twice. -/
theorem inverseExtension_secondJet_identity
    {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    {weight : E → ℝ} (hweight : ContDiffOn ℝ ∞ weight Ω) (hpos : ∀ x ∈ Ω, 0 < weight x)
    (v w : E) {x : E} (hx : x ∈ K) (u uv uw uvw : V) :
    let r := compactExtension hK hΩ hKΩ (fun y => (weight y)⁻¹)
    fderiv ℝ (fun y => fderiv ℝ r y v) x w • (weight x • u) +
      fderiv ℝ r x v • (fderiv ℝ weight x w • u + weight x • uw) +
      fderiv ℝ r x w • (fderiv ℝ weight x v • u + weight x • uv) +
      r x • (fderiv ℝ (fun y => fderiv ℝ weight y v) x w • u +
        fderiv ℝ weight x v • uw + fderiv ℝ weight x w • uv + weight x • uvw) = uvw := by
  let r := compactExtension hK hΩ hKΩ (fun y => (weight y)⁻¹)
  let a := compactExtension hK hΩ hKΩ weight
  have hr : ContDiff ℝ ∞ r := contDiff_compactExtension hK hΩ hKΩ
    (hweight.inv fun y hy => (hpos y hy).ne')
  have ha : ContDiff ℝ ∞ a := contDiff_compactExtension hK hΩ hKΩ hweight
  have hre : r =ᶠ[𝓝 x] fun y => (weight y)⁻¹ :=
    (compactExtension_eventuallyEq hK hΩ hKΩ _).filter_mono (nhds_le_nhdsSet hx)
  have hae : a =ᶠ[𝓝 x] weight :=
    (compactExtension_eventuallyEq hK hΩ hKΩ _).filter_mono (nhds_le_nhdsSet hx)
  have he : (fun y => r y * a y) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [hre,hae,hΩ.mem_nhds (hKΩ hx)] with y hyr hya hyΩ
    rw [hyr,hya,inv_mul_cancel₀ (hpos y hyΩ).ne']
  have hfirst (z : E) : fderiv ℝ r x z * a x + r x * fderiv ℝ a x z = 0 := by
    have h := congrArg (fun T : E →L[ℝ] ℝ => T z) he.fderiv_eq
    rw [fderiv_fun_mul (hr.differentiable (by simp) x) (ha.differentiable (by simp) x)] at h
    simpa only [add_apply, smul_apply, smul_eq_mul, fderiv_const_apply, zero_apply,
      mul_comm, add_comm] using h
  have he1 : (fun y => fderiv ℝ (fun z => r z * a z) y v) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [he.fderiv (𝕜 := ℝ)] with y hy
    simp only [hy,fderiv_const_apply,zero_apply]
  have hzero : fderiv ℝ (fun y => fderiv ℝ (fun z => r z * a z) y v) x w = 0 := by
    simpa only [fderiv_const_apply,zero_apply] using
      congrArg (fun T : E →L[ℝ] ℝ => T w) he1.fderiv_eq
  have hsecond := second_smul_rule hr ha v w x
  simp only [smul_eq_mul] at hsecond
  have hpoly := hsecond.symm.trans hzero
  have halg := inverse_secondJet_algebra
    (r x) (fderiv ℝ r x v) (fderiv ℝ r x w)
    (fderiv ℝ (fun y => fderiv ℝ r y v) x w)
    (a x) (fderiv ℝ a x v) (fderiv ℝ a x w)
    (fderiv ℝ (fun y => fderiv ℝ a y v) x w)
    u uv uw uvw he.self_of_nhds (hfirst v) (hfirst w) hpoly
  have hade : (fun y => fderiv ℝ a y v) =ᶠ[𝓝 x] fun y => fderiv ℝ weight y v :=
    (hae.fderiv (𝕜 := ℝ)).mono (fun y hy => congrArg (fun T : E →L[ℝ] ℝ => T v) hy)
  simpa only [hae.self_of_nhds,hae.fderiv_eq,hade.fderiv_eq] using halg

/-- Unweight the complete ordered second jet with the SAME compact reciprocal
used for the value and first jets. The compact set can contain the union of
the original support and the common mollifier buffer. -/
theorem tendsto_inverseExtension_secondJet
    {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    {weight : E → ℝ} (hweight : ContDiffOn ℝ ∞ weight Ω)
    (hpos : ∀ x ∈ Ω, 0 < weight x) (v w : E)
    (U Uv Uw Uvw WU WUv WUw WUvw : Lp V 2 μ)
    (hU : ∀ᵐ x ∂μ, x ∉ K → U x = 0) (hUv : ∀ᵐ x ∂μ, x ∉ K → Uv x = 0)
    (hUw : ∀ᵐ x ∂μ, x ∉ K → Uw x = 0) (hUvw : ∀ᵐ x ∂μ, x ∉ K → Uvw x = 0)
    (hWU : ⇑WU =ᵐ[μ] fun x => weight x • U x)
    (hWUv : ⇑WUv =ᵐ[μ] fun x => fderiv ℝ weight x v • U x + weight x • Uv x)
    (hWUw : ⇑WUw =ᵐ[μ] fun x => fderiv ℝ weight x w • U x + weight x • Uw x)
    (hWUvw : ⇑WUvw =ᵐ[μ] fun x =>
      fderiv ℝ (fun y => fderiv ℝ weight y v) x w • U x +
        fderiv ℝ weight x v • Uw x + fderiv ℝ weight x w • Uv x + weight x • Uvw x)
    {α : Type*} {l : Filter α} {s : α → E → V}
    (hs : ∀ᶠ n in l, ContDiff ℝ ∞ (s n) ∧ MemLp (s n) 2 μ ∧
      MemLp (fun x => fderiv ℝ (s n) x v) 2 μ ∧
      MemLp (fun x => fderiv ℝ (s n) x w) 2 μ ∧
      MemLp (fun x => fderiv ℝ (fun y => fderiv ℝ (s n) y v) x w) 2 μ)
    (hlimU : Tendsto (fun n => eLpNorm (s n - ⇑WU) 2 μ) l (𝓝 0))
    (hlimV : Tendsto (fun n => eLpNorm ((fun x => fderiv ℝ (s n) x v) - ⇑WUv) 2 μ) l (𝓝 0))
    (hlimW : Tendsto (fun n => eLpNorm ((fun x => fderiv ℝ (s n) x w) - ⇑WUw) 2 μ) l (𝓝 0))
    (hlimVW : Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ (s n) y v) x w) - ⇑WUvw) 2 μ) l (𝓝 0)) :
    let r := compactExtension hK hΩ hKΩ (fun y => (weight y)⁻¹)
    Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ (fun z => r z • s n z) y v) x w) - ⇑Uvw)
      2 μ) l (𝓝 0) := by
  let r := compactExtension hK hΩ hKΩ (fun y => (weight y)⁻¹)
  have hr : ContDiff ℝ ∞ r := contDiff_compactExtension hK hΩ hKΩ
    (hweight.inv fun y hy => (hpos y hy).ne')
  have hc : HasCompactSupport r := hasCompactSupport_compactExtension hK hΩ hKΩ _
  have hlim := tendsto_secondJet_smul_eLpNorm μ hr hc v w
    (Lp.memLp WU) (Lp.memLp WUv) (Lp.memLp WUw) (Lp.memLp WUvw) hs hlimU hlimV hlimW hlimVW
  have he : (fun x => fderiv ℝ (fun y => fderiv ℝ r y v) x w • WU x +
      fderiv ℝ r x v • WUw x + fderiv ℝ r x w • WUv x + r x • WUvw x) =ᵐ[μ] ⇑Uvw := by
    filter_upwards [hWU,hWUv,hWUw,hWUvw,hU,hUv,hUw,hUvw] with x h0 hv hw hvw hu huv huw huvw
    rw [h0,hv,hw,hvw]
    by_cases hx : x ∈ K
    · exact inverseExtension_secondJet_identity hK hΩ hKΩ hweight hpos v w hx
        (U x) (Uv x) (Uw x) (Uvw x)
    · simp only [hu hx,huv hx,huw hx,huvw hx,smul_zero,add_zero]
  exact hlim.congr (fun n => eLpNorm_congr_ae (EventuallyEq.rfl.sub he))

end IndexTheory.Index.SecondJetScalarMultiplier
