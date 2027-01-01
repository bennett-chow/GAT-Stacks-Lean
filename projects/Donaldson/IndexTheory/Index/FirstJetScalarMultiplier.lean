import IndexTheory.Index.L2ScalarWeight
import IndexTheory.Index.UnweightedGraphAdapter

/-! Bounded scalar multiplication preserves convergence of actual first jets.
The same smooth sequence supplies its value and derivative limits. -/
noncomputable section
namespace IndexTheory.Index.FirstJetScalarMultiplier
open MeasureTheory Filter Set L2ScalarWeight
open scoped ENNReal Topology ContDiff
variable {E V : Type*} [MeasurableSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] (μ : Measure E)

/-- A bounded scalar multiplier preserves raw L2 convergence, including families
whose L2 membership holds only eventually. -/
theorem tendsto_smul_eLpNorm {r : E → ℝ} (hr : MemLp r ∞ μ)
    {u : E → V} (hu : MemLp u 2 μ) {α : Type*} {l : Filter α}
    {s : α → E → V} (hs : ∀ᶠ n in l, MemLp (s n) 2 μ)
    (hlim : Tendsto (fun n => eLpNorm (s n - u) 2 μ) l (𝓝 0)) :
    Tendsto (fun n => eLpNorm ((fun x => r x • s n x) - (fun x => r x • u x)) 2 μ)
      l (𝓝 0) := by
  classical
  let S : α → Lp V 2 μ := fun n => if h : MemLp (s n) 2 μ then h.toLp (s n) else 0
  have hS : ∀ᶠ n in l, (S n : E → V) =ᵐ[μ] s n := by
    filter_upwards [hs] with n hn
    simpa only [S, dite_eq_left hn] using hn.coeFn_toLp
  have htop : Tendsto S l (𝓝 (hu.toLp u)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm S u hu).mpr
    apply hlim.congr'
    filter_upwards [hS] with n hn
    exact (eLpNorm_congr_ae (hn.sub EventuallyEq.rfl)).symm
  have hm := tendsto_multiplier μ r hr htop
  rw [multiplier_toLp μ r hr hu] at hm
  have hraw := (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ _ (hr.smul (r := 2) hu)).mp hm
  apply hraw.congr'
  filter_upwards [hS] with n hn
  apply eLpNorm_congr_ae
  apply EventuallyEq.sub _ EventuallyEq.rfl
  exact (multiplier_ae μ r hr (S n)).trans (hn.mono fun x hx => by dsimp only; rw [hx])

omit [NormedSpace ℝ V] in
/-- Addition of two genuinely convergent L2 representatives. -/
theorem tendsto_add_eLpNorm
    {u v : E → V} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    {α : Type*} {l : Filter α} {s t : α → E → V}
    (hs : ∀ᶠ n in l, MemLp (s n) 2 μ) (ht : ∀ᶠ n in l, MemLp (t n) 2 μ)
    (hlimS : Tendsto (fun n => eLpNorm (s n - u) 2 μ) l (𝓝 0))
    (hlimT : Tendsto (fun n => eLpNorm (t n - v) 2 μ) l (𝓝 0)) :
    Tendsto (fun n => eLpNorm ((s n + t n) - (u + v)) 2 μ) l (𝓝 0) := by
  classical
  let S : α → Lp V 2 μ := fun n => if h : MemLp (s n) 2 μ then h.toLp (s n) else 0
  let T : α → Lp V 2 μ := fun n => if h : MemLp (t n) 2 μ then h.toLp (t n) else 0
  have hS : ∀ᶠ n in l, (S n : E → V) =ᵐ[μ] s n := by
    filter_upwards [hs] with n hn
    simpa only [S, dite_eq_left hn] using hn.coeFn_toLp
  have hT : ∀ᶠ n in l, (T n : E → V) =ᵐ[μ] t n := by
    filter_upwards [ht] with n hn
    simpa only [T, dite_eq_left hn] using hn.coeFn_toLp
  have htopS : Tendsto S l (𝓝 (hu.toLp u)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm S u hu).mpr
    apply hlimS.congr'
    filter_upwards [hS] with n hn
    exact (eLpNorm_congr_ae (hn.sub EventuallyEq.rfl)).symm
  have htopT : Tendsto T l (𝓝 (hv.toLp v)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm T v hv).mpr
    apply hlimT.congr'
    filter_upwards [hT] with n hn
    exact (eLpNorm_congr_ae (hn.sub EventuallyEq.rfl)).symm
  have hm := htopS.add htopT
  rw [← MemLp.toLp_add hu hv] at hm
  have hraw := (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ _ (hu.add hv)).mp hm
  apply hraw.congr'
  filter_upwards [hS, hT] with n hn hn'
  apply eLpNorm_congr_ae
  apply EventuallyEq.sub _ EventuallyEq.rfl
  exact (Lp.coeFn_add (S n) (T n)).trans (hn.add hn')

section FirstJet
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E]

/-- For a fixed smooth compact multiplier, its true directional derivative is
essentially bounded as well. -/
theorem memLp_top_directional_multiplier {r : E → ℝ}
    (hr : ContDiff ℝ ∞ r) (hc : HasCompactSupport r) (v : E) :
    MemLp (fun x => fderiv ℝ r x v) ∞ μ :=
  ((hr.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_top_of_hasCompactSupport
    (hc.fderiv_apply ℝ v) μ

/-- The actual derivative of each multiplied smooth approximant converges to
the product-rule expression built from the original two L2 limits. -/
theorem tendsto_firstJet_smul_eLpNorm {r : E → ℝ}
    (hr : ContDiff ℝ ∞ r) (hc : HasCompactSupport r) (v : E)
    {u g : E → V} (hu : MemLp u 2 μ) (hg : MemLp g 2 μ)
    {α : Type*} {l : Filter α} {s : α → E → V}
    (hs : ∀ᶠ n in l, ContDiff ℝ 1 (s n) ∧ MemLp (s n) 2 μ ∧
      MemLp (fun x => fderiv ℝ (s n) x v) 2 μ)
    (hlimU : Tendsto (fun n => eLpNorm (s n - u) 2 μ) l (𝓝 0))
    (hlimG : Tendsto (fun n => eLpNorm ((fun x => fderiv ℝ (s n) x v) - g) 2 μ)
      l (𝓝 0)) :
    Tendsto (fun n => eLpNorm ((fun x => r x • s n x) - (fun x => r x • u x)) 2 μ)
      l (𝓝 0) ∧
    Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (fun y => r y • s n y) x v) -
        (fun x => fderiv ℝ r x v • u x + r x • g x)) 2 μ) l (𝓝 0) := by
  have hrBound := hr.continuous.memLp_top_of_hasCompactSupport hc μ
  have hdBound := memLp_top_directional_multiplier μ hr hc v
  refine ⟨tendsto_smul_eLpNorm μ hrBound hu (hs.mono fun _ hn => hn.2.1) hlimU, ?_⟩
  have h1 := tendsto_smul_eLpNorm μ hdBound hu (hs.mono fun _ hn => hn.2.1) hlimU
  have h2 := tendsto_smul_eLpNorm μ hrBound hg (hs.mono fun _ hn => hn.2.2) hlimG
  have hsum := tendsto_add_eLpNorm μ (hdBound.smul (r := 2) hu) (hrBound.smul (r := 2) hg)
    (hs.mono fun _ hn => hdBound.smul (r := 2) hn.2.1)
    (hs.mono fun _ hn => hrBound.smul (r := 2) hn.2.2) h1 h2
  apply hsum.congr'
  filter_upwards [hs] with n hn
  congr 1
  funext x
  simp only [Pi.add_apply, Pi.sub_apply]
  congr 1
  rw [fderiv_fun_smul (hr.differentiable (by simp)).differentiableAt
    (hn.1.differentiable (by simp)).differentiableAt]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply]
  exact add_comm _ _

end FirstJet

section InverseJet
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
open CoefficientExtension

omit [MeasurableSpace E] [BorelSpace E] in
/-- The first-jet inverse identity follows from an actual germ of the compact
reciprocal, rather than an assumed derivative formula for that extension. -/
theorem inverseExtension_firstJet_identity
    {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    {w : E → ℝ} (hw : ContDiffOn ℝ ∞ w Ω) (hpos : ∀ x ∈ Ω, 0 < w x)
    (v : E) {x : E} (hx : x ∈ K) (u g : V) :
    let r := compactExtension hK hΩ hKΩ (fun y => (w y)⁻¹)
    fderiv ℝ r x v • (w x • u) + r x • (fderiv ℝ w x v • u + w x • g) = g := by
  let r := compactExtension hK hΩ hKΩ (fun y => (w y)⁻¹)
  have hr : ContDiff ℝ ∞ r := contDiff_compactExtension hK hΩ hKΩ
    (hw.inv fun y hy => (hpos y hy).ne')
  have hre : r =ᶠ[𝓝 x] fun y => (w y)⁻¹ :=
    (compactExtension_eventuallyEq hK hΩ hKΩ (fun y => (w y)⁻¹)).filter_mono
      (nhds_le_nhdsSet hx)
  have he : (fun y => r y * w y) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [hre, hΩ.mem_nhds (hKΩ hx)] with y hy hyΩ
    rw [hy, inv_mul_cancel₀ (hpos y hyΩ).ne']
  have hd := congrArg (fun T : E →L[ℝ] ℝ => T v) he.fderiv_eq
  rw [fderiv_fun_mul (hr.differentiable (by simp) x)
    ((hw.contDiffAt (hΩ.mem_nhds (hKΩ hx))).differentiableAt (by simp))] at hd
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    fderiv_const_apply, _root_.zero_apply] at hd
  change fderiv ℝ r x v • (w x • u) + r x • (fderiv ℝ w x v • u + w x • g) = g
  have he0 : r x * w x = 1 := he.self_of_nhds
  rw [smul_add, smul_smul, smul_smul, smul_smul, he0, one_smul,
    ← add_assoc, ← add_smul]
  have hz : fderiv ℝ r x v * w x + r x * fderiv ℝ w x v = 0 := by nlinarith [hd]
  rw [hz, zero_smul, zero_add]

/-- Unweight BOTH the value and its first jet with the same fixed compact
reciprocal. The supplied weighted first jet is identified AE by the genuine
product rule; no reverse Sobolev realization is used. -/
theorem tendsto_inverseExtension_firstJet
    {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    {w : E → ℝ} (hw : ContDiffOn ℝ ∞ w Ω) (hpos : ∀ x ∈ Ω, 0 < w x)
    (v : E) (U G WU WG : Lp V 2 μ)
    (hU : ∀ᵐ x ∂μ, x ∉ K → U x = 0) (hG : ∀ᵐ x ∂μ, x ∉ K → G x = 0)
    (hV : (⇑WU : E → _) =ᵐ[μ] fun x => w x • U x)
    (hVG : (⇑WG : E → _) =ᵐ[μ] fun x => fderiv ℝ w x v • U x + w x • G x)
    {α : Type*} {l : Filter α} {s : α → E → _}
    (hs : ∀ᶠ n in l, ContDiff ℝ 1 (s n) ∧ MemLp (s n) 2 μ ∧
      MemLp (fun x => fderiv ℝ (s n) x v) 2 μ)
    (hlimV : Tendsto (fun n => eLpNorm (s n - (WU : E → V)) 2 μ) l (𝓝 0))
    (hlimVG : Tendsto (fun n => eLpNorm ((fun x => fderiv ℝ (s n) x v) - (WG : E → V)) 2 μ)
      l (𝓝 0)) :
    let r := compactExtension hK hΩ hKΩ (fun x => (w x)⁻¹)
    Tendsto (fun n => eLpNorm ((fun x => r x • s n x) - (U : E → V)) 2 μ) l (𝓝 0) ∧
    Tendsto (fun n => eLpNorm ((fun x => fderiv ℝ (fun y => r y • s n y) x v) - (G : E → V))
      2 μ) l (𝓝 0) := by
  let r := compactExtension hK hΩ hKΩ (fun x => (w x)⁻¹)
  have hr : ContDiff ℝ ∞ r := contDiff_compactExtension hK hΩ hKΩ
    (hw.inv fun x hx => (hpos x hx).ne')
  have hc : HasCompactSupport r := hasCompactSupport_compactExtension hK hΩ hKΩ _
  obtain ⟨hl, hd⟩ := tendsto_firstJet_smul_eLpNorm μ hr hc v
    (Lp.memLp WU) (Lp.memLp WG) hs hlimV hlimVG
  have hvEq : (fun x => r x • WU x) =ᵐ[μ] (U : E → _) := by
    filter_upwards [hV, hU] with x hv hu
    rw [hv]
    by_cases hx : x ∈ K
    · change compactExtension hK hΩ hKΩ (fun x => (w x)⁻¹) x • (w x • U x) = U x
      rw [(compactExtension_eventuallyEq hK hΩ hKΩ (fun x => (w x)⁻¹)).self_of_nhdsSet hx,
        smul_smul, inv_mul_cancel₀ (hpos x (hKΩ hx)).ne', one_smul]
    · rw [hu hx, smul_zero, smul_zero]
  have hdEq : (fun x => fderiv ℝ r x v • WU x + r x • WG x) =ᵐ[μ] (G : E → _) := by
    filter_upwards [hV, hVG, hU, hG] with x hv hvg hu hg
    rw [hv, hvg]
    by_cases hx : x ∈ K
    · exact inverseExtension_firstJet_identity hK hΩ hKΩ hw hpos v hx (U x) (G x)
    · simp only [hu hx, hg hx, smul_zero, add_zero]
  exact ⟨hl.congr (fun n => eLpNorm_congr_ae (EventuallyEq.rfl.sub hvEq)),
    hd.congr (fun n => eLpNorm_congr_ae (EventuallyEq.rfl.sub hdEq))⟩

end InverseJet
end IndexTheory.Index.FirstJetScalarMultiplier
