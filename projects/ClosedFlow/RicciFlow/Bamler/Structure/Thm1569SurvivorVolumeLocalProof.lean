/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569SurvivorVolumeTransportProof
import RicciFlow.Bamler.MetricFlow.SliceMeasurableEmbedding
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernel

/-! # Theorem 15.69, child (iii-L): the local survivor volume transport, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.69 (TeX l.5722–5724,
"again as in the proof of Theorem 15.60"), the Fubini step of Claim 15.65 (TeX l.5530–5541)
with (15.70) (TeX l.5585) and (15.71) (TeX l.5589).

Target: `Thm1569SurvivorVolumeLocalStatement'` (`Thm1569SurvivorVolumeTransportProof.lean`).
It is closed here (`thm1569SurvivorVolumeLocal'_of_children`) over two named children:

* (L-1) `Thm1569SurvivorChartBoxStatement'` (open): near every survivor `y ∈ S₁` the flow map `e`
  is read in two regular charts `c` (time `s₁`), `c'` (time `s₂`) of dimension `n` by a map `Φ`
  on an open `V`, differentiable with `Φ^* g'_{s₂} = λ g_{s₁}`, `λ = (a·(-σ₂))/(a·(-σ₁))`, and
  an open `O ∋ y` of the slice lies in `c_{s₁}(V)`.
* (L-2) `RiemannianVolumeHomothetyImageStatement` (open, generic): a differentiable injective
  map `Φ` on an open `V` between two Riemannian `m`-manifolds with `Φ^* g₂ = λ g₁` satisfies
  `∫_{Φ D} f dvol₂ = λ^{m/2} ∫_D f ∘ Φ dvol₁` for Borel `D ⊆ V` and Borel `f ≥ 0`.

(L-3), the density computation, is the glue: `ν = K dg` chartwise
(`comap_kernel_eq_withDensity_regularPartHeatKernel`,
`RegularChart.measure_image_slice_of_sigmaCompact`), (L-2) for `f = K(γ σ₂; c'(·))`, and the
kernel factor `(a(-σ₂))^{n/2} K(γ σ₂; e ·) = (a(-σ₁))^{n/2} K(γ σ₁; ·)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **(L-2) Homothety change of variables between two Riemannian manifolds (generic).** Let
`M₁`, `M₂` be Riemannian manifolds of the same dimension `m`, `λ > 0`, `V ⊆ M₁` open and
`Φ : M₁ → M₂` injective on `V`, differentiable at every point of `V` with `Φ^* g₂ = λ g₁` there.
Then for every Borel `D ⊆ V`, `Φ(D)` is Borel and
`∫_{Φ D} f dvol_{g₂} = λ^{m/2} ∫_D f ∘ Φ dvol_{g₁}` for every Borel `f : M₂ → [0, ∞]`.

*Why true.* In charts `x` at `p ∈ V` and `y` at `Φ p`, `Φ̃ = y ∘ Φ ∘ x⁻¹` has Jacobian `A` with
`Aᵀ G₂(Φ p) A = λ G₁(p)` (J530, `ConformalChartGramProof.lean`, for `λ = μ²`), so
`|det A| √det G₂ = λ^{m/2} √det G₁` (`abs_det_mul_sqrt_det_of_transpose_mul_mul`); with
`chartVolumeImage` on both sides and Mathlib's `lintegral_image_eq_lintegral_abs_det_fderiv_mul`
on `x(B)` this is the identity for Borel `B` in a chart neighbourhood (the two-manifold version of
`riemannianVolumeConformalImageLocal_of_children`, with a density `f`); a countable cover of `V`
by such neighbourhoods (second countable) and a disjointification give it on `D`. `Φ(D)` is
Borel by `measurable_image_of_fderivWithin` in charts. *Size.* 120–200 lines; split as the
two-manifold Jacobian identity (from J530) and the countable-cover glue. -/
def RiemannianVolumeHomothetyImageStatement : Prop :=
  ∀ {m₁ m₂ : ℕ} (M₁ M₂ : Type u) [TopologicalSpace M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin m₁)) M₁] [IsManifold (𝓡 m₁) ∞ M₁] [T2Space M₁]
    [SigmaCompactSpace M₁] [TopologicalSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin m₂)) M₂]
    [IsManifold (𝓡 m₂) ∞ M₂] [T2Space M₂] [SigmaCompactSpace M₂], m₁ = m₂ →
    ∀ (g₁ : SmoothRiemannianMetric (𝓡 m₁) M₁) (g₂ : SmoothRiemannianMetric (𝓡 m₂) M₂) (lam : ℝ),
    0 < lam → ∀ (V : Set M₁) (Φ : M₁ → M₂), IsOpen V → InjOn Φ V →
    (∀ p ∈ V, MDifferentiableAt (𝓡 m₁) (𝓡 m₂) Φ p ∧
      ∀ v w : TangentSpace (𝓡 m₁) p,
        g₂.inner (Φ p) (mfderiv (𝓡 m₁) (𝓡 m₂) Φ p v) (mfderiv (𝓡 m₁) (𝓡 m₂) Φ p w) =
          lam * g₁.inner p v w) →
    ∀ D : Set M₁, D ⊆ V → MeasurableSet[borel M₁] D →
      MeasurableSet[borel M₂] (Φ '' D) ∧
      ∀ f : M₂ → ℝ≥0∞, Measurable[borel M₂] f →
        ∫⁻ q in Φ '' D, f q ∂riemannianVolumeMeasure (𝓡 m₂) M₂ g₂ =
          ENNReal.ofReal (lam ^ ((m₁ : ℝ) / 2)) *
            ∫⁻ p in D, f (Φ p) ∂riemannianVolumeMeasure (𝓡 m₁) M₁ g₁

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **(L-1) The survivor flow map in a chart flow box.** In the setting of
`Thm1569SurvivorVolumeLocalStatement'` (same binders), every survivor `y ∈ S₁` (slice time
`s₁ = 𝔱(γ σ₁) - a(-σ₁)`) has regular charts `c ∋ s₁`, `c' ∋ s₂` (open chart times), both of
dimension `n`, an open `V ⊆ M'_c`, a map `Φ : M'_c → M'_{c'}` and an open `O ∋ y` of the slice
with `O ⊆ c_{s₁}(V)`, such that for `p ∈ V`: `c_{s₁}(p)` is a survivor with
`e(c_{s₁} p) = c'_{s₂}(Φ p)`, `Φ` is differentiable at `p` and
`g'_{s₂}(dΦ v, dΦ w) = λ g_{s₁}(v, w)` with `λ = (a(-σ₂))/(a(-σ₁))`.

*Why true.* WLOG (by `thm1569_survivorFlow_symm_pinned`) flow from the later of `s₁`, `s₂` to
the earlier; `thm1569FlowBoxChart'` gives `c`, `c'`, an open `V ∋ p₀`, `c_{s₁}(p₀) = y`, and `Φ`
continuous on `V` with `c(p, s₁)` flowing to `c'(Φ p, s₂)` (for the reversed order, `Φ` is the
local inverse of the flow-box map, `Thm1569FlowBoxOpenExpansionProof`); the flow line through
`c(p, s₁)` makes it a survivor and pinning gives `e(c_{s₁} p) = c'_{s₂}(Φ p)`. Near each point
`Φ` agrees with the `C¹` metric-scaling chart flow maps of J547 (`Thm1569FlowMetricBetween`,
factor `s₂/s₁`; uniqueness of flow lines), so it is differentiable with
`Φ^* g'_{s₂} = (s₂/s₁) g_{s₁}` (polarize the quadratic identity); `s_i = (1 + a)σ_i` as
`𝔱(γ σ) = σ` on `J`, so `s₂/s₁ = (a(-σ₂))/(a(-σ₁))`. `O = c_{s₁}(V)` is open
(`isOpenEmbedding_slice`, `s₁ < 0` is a left-accumulation time). Dimensions:
`thm1569_regularChart_dim_eq`. *Size.* 150–250 lines; split as (L-1a) flow box, survivorship,
pinning and `O` (both orders) and (L-1b) differentiability and metric scaling of `Φ` on `V`. -/
def Thm1569SurvivorChartBoxStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ →
        ∀ (J : Set ℝ) (γ : ℝ → R.flow.SpaceTime), IsOpen J → J.OrdConnected → J ⊆ Iio 0 →
          Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ J →
          ∀ a : ℝ, 0 < a → ∀ σ₁ ∈ J, ∀ σ₂ ∈ J, ∀ (_hτ₁ : 0 < a * -σ₁)
            (hs₁ : ((γ σ₁).time : ℝ) - a * -σ₁ ∈ R.times) (_hτ₂ : 0 < a * -σ₂)
            (hs₂ : ((γ σ₂).time : ℝ) - a * -σ₂ ∈ R.times),
            MeasurableSet (thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁
                (((γ σ₂).time : ℝ) - a * -σ₂)) →
            MeasurableSet (thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₂
                (((γ σ₁).time : ℝ) - a * -σ₁)) →
            ∀ e : thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁
                  (((γ σ₂).time : ℝ) - a * -σ₂) ≃
                thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₂
                  (((γ σ₁).time : ℝ) - a * -σ₁),
              (∀ (y : thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁
                  (((γ σ₂).time : ℝ) - a * -σ₂)) (J' : Set ℝ) (β : ℝ → R.flow.SpaceTime),
                IsOpen J' →
                uIcc (((γ σ₁).time : ℝ) - a * -σ₁) (((γ σ₂).time : ℝ) - a * -σ₂) ⊆ J' →
                J' ⊆ Iio 0 → β (((γ σ₁).time : ℝ) - a * -σ₁) = ⟨⟨_, hs₁⟩, y⟩ →
                Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) β J' →
                β (((γ σ₂).time : ℝ) - a * -σ₂) = ⟨⟨_, hs₂⟩, e y⟩) →
              (∀ y : thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁
                  (((γ σ₂).time : ℝ) - a * -σ₂),
                (a * -σ₂) ^ ((n : ℝ) / 2) *
                    R.flow.regularPartHeatKernel (γ σ₂) ⟨⟨_, hs₂⟩, (e y).1⟩ =
                  (a * -σ₁) ^ ((n : ℝ) / 2) *
                    R.flow.regularPartHeatKernel (γ σ₁) ⟨⟨_, hs₁⟩, y.1⟩) →
              ∀ y : thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁
                  (((γ σ₂).time : ℝ) - a * -σ₂),
                ∃ (c : R.flow.RegularChart) (h₁ : ((γ σ₁).time : ℝ) - a * -σ₁ ∈ c.openTimes)
                  (c' : R.flow.RegularChart) (h₂ : ((γ σ₂).time : ℝ) - a * -σ₂ ∈ c'.openTimes)
                  (O : Set (R.flow.Slice ⟨_, hs₁⟩)) (V : Set c.Carrier)
                  (Φ : c.Carrier → c'.Carrier),
                  IsOpen O ∧ (y : R.flow.Slice ⟨_, hs₁⟩) ∈ O ∧ O ⊆ c.slice ⟨_, h₁.1⟩ '' V ∧
                  IsOpen V ∧ c.dim = n ∧ c'.dim = n ∧
                  (∀ p ∈ V, ∃ hp : c.slice ⟨_, h₁.1⟩ p ∈
                      thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁
                        (((γ σ₂).time : ℝ) - a * -σ₂),
                    ((e ⟨_, hp⟩ : thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₂
                        (((γ σ₁).time : ℝ) - a * -σ₁)) : R.flow.Slice ⟨_, hs₂⟩) =
                      c'.slice ⟨_, h₂.1⟩ (Φ p)) ∧
                  ∀ p ∈ V, MDifferentiableAt (𝓡 c.dim) (𝓡 c'.dim) Φ p ∧
                    ∀ v w : TangentSpace (𝓡 c.dim) p,
                      (c'.metric (((γ σ₂).time : ℝ) - a * -σ₂)).inner (Φ p)
                          (mfderiv (𝓡 c.dim) (𝓡 c'.dim) Φ p v)
                          (mfderiv (𝓡 c.dim) (𝓡 c'.dim) Φ p w) =
                        (a * -σ₂) / (a * -σ₁) *
                          (c.metric (((γ σ₁).time : ℝ) - a * -σ₁)).inner p v w

/-- The chart representation `p ↦ K(x; φ(p, s))` of the heat kernel at an open chart time
`s < 𝔱(x)` is Borel (it is smooth, `contMDiffOn_regularPartHeatKernel`). -/
theorem measurable_ofReal_regularPartHeatKernel_chart {I : Set ℝ} {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (c : F.RegularChart)
    (x : F.SpaceTime) {s : ℝ} (hs : s ∈ c.openTimes) (hsx : s < x.time) :
    Measurable[borel c.Carrier] fun p =>
      ENNReal.ofReal (F.regularPartHeatKernel x (c.toSpaceTime (p, ⟨s, hs.1⟩))) := by
  let _ : MeasurableSpace c.Carrier := borel c.Carrier
  have : BorelSpace c.Carrier := ⟨rfl⟩
  have hsm : ContMDiff (𝓡 c.dim) (𝓘(ℝ, ℝ).prod (𝓡 c.dim)) ∞ fun p : c.Carrier => (s, p) :=
    contMDiff_const.prodMk contMDiff_id
  have hcont : Continuous fun p : c.Carrier => c.chartValue (F.regularPartHeatKernel x) s p :=
    ((contMDiffOn_regularPartHeatKernel hI hIl c x).comp_contMDiff hsm
      fun _ => ⟨⟨hs, hsx⟩, trivial⟩).continuous
  refine ENNReal.measurable_ofReal.comp ?_
  convert hcont.measurable using 1
  funext p
  exact (c.chartValue_of_mem _ hs.1 p).symm

variable (E) in
/-- **(iii-L) `Thm1569SurvivorVolumeLocalStatement'` over (L-1) and (L-2).** With `O`, `V`, `Φ`
from (L-1) and `D = V ∩ c_{s₁}⁻¹(A)`: `A = c_{s₁}(D)` and `e(A) = c'_{s₂}(Φ D)`;
`ν_i = K(γ σ_i; ·) dg` chartwise, (L-2) moves the integral over `Φ D` to `D` with the factor
`λ^{n/2}`, and the kernel factor cancels it pointwise. -/
theorem thm1569SurvivorVolumeLocal'_of_children {n Δ : ℕ}
    (hbox : Thm1569SurvivorChartBoxStatement'.{u} E n Δ)
    (hvol : RiemannianVolumeHomothetyImageStatement.{u}) :
    Thm1569SurvivorVolumeLocalStatement'.{u} E n Δ := by
  intro _ hn hΔ h3 Y Z hZ φ R C hR hW x₀ hx₀ W hB hSol hSc hK J γ hJo hJc hJneg hγ a ha
    σ₁ hσ₁ σ₂ hσ₂ hτ₁ hs₁ hτ₂ hs₂ hX hY e he hk y
  obtain ⟨c, h₁, c', h₂, O, V, Φ, hO, hyO, hOV, hV, hc, hc', hpin, hmet⟩ :=
    hbox hn hΔ h3 Y Z hZ φ R C hR hW x₀ hx₀ W hB hSol hSc hK J γ hJo hJc hJneg hγ a ha
      σ₁ hσ₁ σ₂ hσ₂ hτ₁ hs₁ hτ₂ hs₂ hX hY e he hk y
  refine ⟨O, hO, hyO, fun A hA hAO => ?_⟩
  have hT : R.times = Iic 0 := hR.2.1
  have hI : R.times.OrdConnected := by rw [hT]; exact ordConnected_Iic
  have hIl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := fun t ht =>
    ⟨t - 1, by rw [hT] at ht ⊢; exact (sub_le_self t zero_le_one).trans ht, by linarith⟩
  have hsx₁ : ((γ σ₁).time : ℝ) - a * -σ₁ < (γ σ₁).time := by linarith
  have hsx₂ : ((γ σ₂).time : ℝ) - a * -σ₂ < (γ σ₂).time := by linarith
  have hν₁ := comap_kernel_eq_withDensity_regularPartHeatKernel hI hIl c (γ σ₁) h₁ hsx₁
  have hν₂ := comap_kernel_eq_withDensity_regularPartHeatKernel hI hIl c' (γ σ₂) h₂ hsx₂
  set D : Set c.Carrier := V ∩ c.slice ⟨_, h₁.1⟩ ⁻¹' (Subtype.val '' A) with hD
  have hDm : MeasurableSet[borel c.Carrier] D := by
    let _ : MeasurableSpace c.Carrier := borel c.Carrier
    have : BorelSpace c.Carrier := ⟨rfl⟩
    exact hV.measurableSet.inter
      ((c.continuous_slice _).measurable (MeasurableSet.subtype_image hX hA))
  have hAD : Subtype.val '' A = c.slice ⟨_, h₁.1⟩ '' D := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨p, hp, hpx⟩ := hOV (hAO hx)
      exact ⟨p, ⟨hp, by rw [mem_preimage, hpx]; exact ⟨x, hx, rfl⟩⟩, hpx⟩
    · rintro ⟨p, ⟨-, hp⟩, rfl⟩
      exact hp
  have heAD : Subtype.val '' (e '' A) = c'.slice ⟨_, h₂.1⟩ '' (Φ '' D) := by
    rw [image_image, image_image]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨p, hp, hpx⟩ := hOV (hAO hx)
      obtain ⟨hpS, hpe⟩ := hpin p hp
      have hxe : x = ⟨_, hpS⟩ := Subtype.ext hpx.symm
      refine ⟨p, ⟨hp, ⟨x, hx, hpx.symm⟩⟩, ?_⟩
      subst hxe
      exact hpe.symm
    · rintro ⟨p, ⟨hp, ⟨x, hx, hxp⟩⟩, rfl⟩
      obtain ⟨hpS, hpe⟩ := hpin p hp
      have hxe : x = ⟨_, hpS⟩ := Subtype.ext hxp
      refine ⟨x, hx, ?_⟩
      subst hxe
      exact hpe
  have hinj : InjOn Φ V := by
    intro p hp q hq hpq
    obtain ⟨hpS, hpe⟩ := hpin p hp
    obtain ⟨hqS, hqe⟩ := hpin q hq
    have h1 : e ⟨_, hpS⟩ = e ⟨_, hqS⟩ := Subtype.ext (by rw [hpe, hqe, hpq])
    exact c.injective_slice _ (congrArg Subtype.val (e.injective h1))
  have hlam : 0 < (a * -σ₂) / (a * -σ₁) := div_pos hτ₂ hτ₁
  obtain ⟨hΦDm, hint⟩ := hvol c.Carrier c'.Carrier (hc.trans hc'.symm) (c.metric _)
    (c'.metric _) _ hlam V Φ hV hinj hmet D inter_subset_left hDm
  have hexp : ((c.dim : ℕ) : ℝ) / 2 = (n : ℝ) / 2 := by rw [hc]
  have e₂ := RegularChart.measure_image_slice_of_sigmaCompact
    (ν := thm1560NashMeasure R.flow (γ σ₂) hτ₂ hs₂) h₂.1 hν₂ hΦDm
  have e₁ := RegularChart.measure_image_slice_of_sigmaCompact
    (ν := thm1560NashMeasure R.flow (γ σ₁) hτ₁ hs₁) h₁.1 hν₁ hDm
  rw [(MeasurableEmbedding.subtype_coe hY).comap_apply,
    (MeasurableEmbedding.subtype_coe hX).comap_apply, heAD, hAD, e₂, e₁,
    hint _ (measurable_ofReal_regularPartHeatKernel_chart hI hIl c' (γ σ₂) h₂ hsx₂),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun hDm fun p hp => ?_
  obtain ⟨hpS, hpe⟩ := hpin p hp.1
  have hkp := hk ⟨_, hpS⟩
  rw [hpe] at hkp
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _), hexp,
    Real.div_rpow hτ₂.le hτ₁.le, div_mul_eq_mul_div]
  congr 1
  exact (div_eq_iff (Real.rpow_pos_of_pos hτ₁ _).ne').2 (hkp.trans (mul_comm _ _))

end RicciFlow.Bamler.Structure
