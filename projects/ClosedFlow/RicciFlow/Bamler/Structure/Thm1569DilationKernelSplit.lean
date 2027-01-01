/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569DilationModelSplit
import RicciFlow.Bamler.Structure.Thm1569RegularSliceDenseProof
import RicciFlow.Bamler.Structure.Thm1528NullConsequences

/-! # Theorem 15.69, child (2b): kernel equivariance at regular base points (J759)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69, proof l.5730–5732
("by Theorem 15.28(c),(d) it extends to a dilation on `𝒳`").

The frozen node `Thm1569DilationKernelRegularStatement` (`Thm1569DilationModelSplit.lean`) is
closed in `thm1569DilationKernelRegular_of_push` over one child:

* `Thm1569DilationKernelPushStatement` (new, below): for `s < t`, `s/t = s'/t'` and `x ∈ ℛ_t`,
  the slice dilation `D = ψ_{s'}⁻¹ ψ_s` pushes `ν_{x;s}` to `ν_{D' x;s'}`, `D' = ψ_{t'}⁻¹ ψ_t`.

## Over-strength check of the frozen node

The pairs are `s ≤ t < 0`, `s' ≤ t' < 0` with `s/t = s'/t'`, i.e. `(s', t') = (λs, λt)` with
`λ = t'/t > 0`. In a metric soliton with slice maps `ψ`, `D_λ = ψ_{λ·}⁻¹ ψ_·` is a flow
automorphism scaling time by `λ`, so `ν_{D_λ x; λs} = (D_λ)_* ν_{x;s}` for every `x`; pushing by
`ψ_{λs}` gives the frozen identity since `ψ_{λs} ∘ D_λ = ψ_s`. For `s = t` both sides are the
point mass at `ψ_t x` (`s' = t'`), proved here. No defect found.

## Proved here, without children

* `sliceDilation`, `val_sliceDilation`, `continuous_sliceDilation`: the slice dilation
  `ψ_{τ'}⁻¹ ∘ ψ_τ` and `ψ_{τ'} ∘ D = ψ_τ`.
* `kernel_dilation_eq_of_eq` (equal times: point masses).
* `kernel_dilation_eq_of_push` (a pushed kernel transports to the frozen identity).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal BoundedContinuousFunction
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Generic steps (proved) -/

section Generic

variable {I : Set ℝ} {F : MetricFlow.{u} I} {X : Type u} [MetricSpace X] [MeasurableSpace X]
  [BorelSpace X]

/-- The slice dilation `D = ψ_{τ'}⁻¹ ∘ ψ_τ : 𝒳_τ → 𝒳_{τ'}` of slice isometries onto rescalings of
one model `X`. -/
def sliceDilation {c : I → ℝ≥0} (ψ : ∀ t : I, F.Slice t ≃ᵢ ScaledMetric (c t) X) (τ τ' : I) :
    F.Slice τ → F.Slice τ' :=
  fun z => (ψ τ').symm (ScaledMetric.mk (ψ τ z).val)

omit [MeasurableSpace X] [BorelSpace X] in
/-- `ψ_{τ'} ∘ D = ψ_τ` in the model. -/
@[simp] theorem val_sliceDilation {c : I → ℝ≥0} (ψ : ∀ t : I, F.Slice t ≃ᵢ ScaledMetric (c t) X)
    (τ τ' : I) (z : F.Slice τ) : (ψ τ' (sliceDilation ψ τ τ' z)).val = (ψ τ z).val := by
  simp [sliceDilation]

omit [MeasurableSpace X] [BorelSpace X] in
/-- The slice dilation is continuous. -/
theorem continuous_sliceDilation {c : I → ℝ≥0} (hc : ∀ r, NeZero (c r))
    (ψ : ∀ t : I, F.Slice t ≃ᵢ ScaledMetric (c t) X) (τ τ' : I) :
    Continuous (sliceDilation ψ τ τ') := by
  have := hc τ
  exact (ψ τ').symm.continuous.comp
    (ScaledMetric.continuous_mk.comp (continuous_val_scaledIso (ψ τ)))

/-- **Equal times.** For `s = t`, `s' = t'` both transported kernels are the point mass at
`ψ_t x`. -/
theorem kernel_dilation_eq_of_eq {c : I → ℝ≥0} (hc : ∀ r, NeZero (c r))
    (ψ : ∀ t : I, F.Slice t ≃ᵢ ScaledMetric (c t) X) (s t s' t' : I) (hst : s ≤ t)
    (hst' : s' ≤ t') (h : s = t) (h' : s' = t') (x : F.Slice t) :
    (F.kernel s t hst x).map (fun y => (ψ s y).val) =
      (F.kernel s' t' hst' (sliceDilation ψ t t' x)).map (fun y => (ψ s' y).val) := by
  subst h h'
  have := hc s
  have := hc s'
  rw [F.kernel_refl, F.kernel_refl, Kernel.id_apply, Kernel.id_apply,
    Measure.map_dirac' (continuous_val_scaledIso (ψ s)).measurable,
    Measure.map_dirac' (continuous_val_scaledIso (ψ s')).measurable, val_sliceDilation]

/-- **Transport of a pushed kernel.** If `ν_{D' x;s'} = D_* ν_{x;s}` (`D = ψ_{s'}⁻¹ ψ_s`,
`D' = ψ_{t'}⁻¹ ψ_t`), then `(ψ_s)_* ν_{x;s} = (ψ_{s'})_* ν_{D' x;s'}`. -/
theorem kernel_dilation_eq_of_push {c : I → ℝ≥0} (hc : ∀ r, NeZero (c r))
    (ψ : ∀ t : I, F.Slice t ≃ᵢ ScaledMetric (c t) X) (s t s' t' : I) (hst : s ≤ t)
    (hst' : s' ≤ t') (x : F.Slice t)
    (h : F.kernel s' t' hst' (sliceDilation ψ t t' x) =
      (F.kernel s t hst x).map (sliceDilation ψ s s')) :
    (F.kernel s t hst x).map (fun y => (ψ s y).val) =
      (F.kernel s' t' hst' (sliceDilation ψ t t' x)).map (fun y => (ψ s' y).val) := by
  have := hc s
  have := hc s'
  rw [h, Measure.map_map (continuous_val_scaledIso (ψ s')).measurable
    (continuous_sliceDilation hc ψ s s').measurable]
  congr 1
  funext y
  exact (val_sliceDilation ψ s s' y).symm

end Generic

/-! ## The child -/

variable (E) in
/-- **Child (2b-push): the slice dilation pushes kernels to kernels at regular base points**
(TeX l.5731). In the setting of `Thm1569DilationKernelRegularStatement`, for `s < t < 0`,
`s' ≤ t' < 0` with `s/t = s'/t'` and `x ∈ ℛ_t`: `ν_{D' x;s'} = D_* ν_{x;s}` with
`D = ψ_{s'}⁻¹ ψ_s`, `D' = ψ_{t'}⁻¹ ψ_t`.

*Why true.* `λ = s'/s = t'/t > 0`. By the clauses and (15.70), `D_λ = ψ_{λ·}⁻¹ ψ_·` moves `ℛ`
along flow lines of `∂_𝔱 - ∇f` and is a parabolic dilation of the Ricci flow on `ℛ` scaling time
by `λ` (k-1). For bounded continuous `g` on `𝒳_{s'}`, `u(z) = ∫ g dν_{D_λ z;s'}` (`s ≤ 𝔱 z < 0`)
is then the `D_λ`-pullback of the metric-flow heat flow of `g`, a bounded solution of `□u = 0` on
`ℛ_{(s,0)}` continuous on `ℛ_{[s,0)}` (Bamler II Thm 9.12(c); k-2), with `u = g ∘ D` on `ℛ_s`.
By Theorem 15.28(d) (`Thm1528HeatFlowStatement`, `Δ ≥ 3`, windows from `Thm1569WindowSetting`)
`u(x) = ∫_{ℛ_s} g ∘ D dν_{x;s}`, and `ν_{x;s}(𝒮_s) = 0` (Thm 15.28(b), `IsMeasureZeroSubset`
form behind `limitRow_conjugate_singularSlice_null`; k-3). So `∫ g dν_{D' x;s'} = ∫ g ∘ D dν_{x;s}`
for all bounded continuous `g`, and the two probability measures agree. Est. 200–280 lines
(split: (k-1) dilation is a heat-flow map on `ℛ`; (k-2) regularity of the pulled-back heat flow;
(k-3) nullity of `𝒮_s` under `ν_{x;s}`; glue via 15.28(d) and testing against `g`). -/
def Thm1569DilationKernelPushStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 4 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ → Thm1569Complete R.flow n x₀ →
        ∀ (X : Type u) [MetricSpace X] [MeasurableSpace X] [BorelSpace X], CompleteSpace X →
        ∀ (ψ : ∀ t : (thm1569Neg R).times,
            (thm1569Neg R).flow.Slice t ≃ᵢ ScaledMetric (solitonScale t) X) (U : Set X),
          Thm1569DilationClauses R n x₀ ψ U →
          ∀ (s t s' t' : (thm1569Neg R).times) (hst : s ≤ t) (hst' : s' ≤ t'), s < t →
            (s : ℝ) / t = s' / t' → ∀ x : (thm1569Neg R).flow.Slice t,
            (⟨⟨t, t.2.2⟩, x⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
            (thm1569Neg R).flow.kernel s' t' hst' (sliceDilation ψ t t' x) =
              ((thm1569Neg R).flow.kernel s t hst x).map (sliceDilation ψ s s')

/-! ## The glue -/

/-- **`Thm1569DilationKernelRegularStatement` over the push child.** For `s = t` the ratio forces
`s' = t'` and both sides are point masses (`kernel_dilation_eq_of_eq`); for `s < t` push the
child's identity forward by `ψ_{s'}` (`kernel_dilation_eq_of_push`). -/
theorem thm1569DilationKernelRegular_of_push {n Δ : ℕ}
    (hPush : Thm1569DilationKernelPushStatement.{u} E n Δ) :
    Thm1569DilationKernelRegularStatement.{u} E n Δ := by
  intro _ hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp X _ _ _ hX ψ U hcl
    s t s' t' hst hst' hratio x hx
  have hc : ∀ r : (thm1569Neg R).times, NeZero (solitonScale (r : ℝ)) :=
    fun r => ⟨(solitonScale_pos r.2.1).ne'⟩
  rcases hst.lt_or_eq with hlt | heq
  · exact kernel_dilation_eq_of_push hc ψ s t s' t' hst hst' x
      (hPush hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp X hX ψ U hcl
        s t s' t' hst hst' hlt hratio x hx)
  · have ht0 : (t : ℝ) ≠ 0 := t.2.1.ne
    have ht0' : (t' : ℝ) ≠ 0 := t'.2.1.ne
    have h1 : (s' : ℝ) / t' = 1 := by
      rw [← hratio, heq, div_self ht0]
    have heq' : s' = t' := Subtype.ext ((div_eq_one_iff_eq ht0').1 h1)
    exact kernel_dilation_eq_of_eq hc ψ s t s' t' hst hst' heq heq' x

/-! ## The push child over (k-1), (k-2) and Theorem 15.28(d) -/

open scoped Classical in
/-- **`D_λ`-pullback** (`λ = s'/s`): `(D^* v)(z) = v(D_λ z)`, `D_λ z = ψ_{λ𝔱z}⁻¹ ψ_{𝔱z} z`, at
points with `𝔱 z < 0` and `λ 𝔱 z` a time of the flow; `0` elsewhere. -/
def thm1569DilationPullback (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {X : Type u} [MetricSpace X]
    (ψ : ∀ t : (thm1569Neg R).times,
      (thm1569Neg R).flow.Slice t ≃ᵢ ScaledMetric (solitonScale t) X)
    (s s' : (thm1569Neg R).times) (v : R.flow.SpaceTime → ℝ) (z : R.flow.SpaceTime) : ℝ :=
  if h : (z.time : ℝ) < 0 ∧ (s' : ℝ) / s * z.time ∈ R.times then
    v ⟨⟨(s' : ℝ) / s * z.time, h.2⟩,
      sliceDilation ψ ⟨z.time, h.1, z.time.2⟩
        ⟨(s' : ℝ) / s * z.time, mul_neg_of_pos_of_neg (div_pos_of_neg_of_neg s'.2.1 s.2.1) h.1,
          h.2⟩ z.point⟩
  else 0

/-- The pullback at a point of `𝒳_τ` is `v` at its dilation in `𝒳_{τ'}`, `τ' = λτ`. -/
theorem thm1569DilationPullback_apply {R : MetricFlowPair.{u} (Iic (0 : ℝ))} {X : Type u}
    [MetricSpace X] (ψ : ∀ t : (thm1569Neg R).times,
      (thm1569Neg R).flow.Slice t ≃ᵢ ScaledMetric (solitonScale t) X)
    (s s' τ τ' : (thm1569Neg R).times) (hτ' : (τ' : ℝ) = s' / s * τ) (v : R.flow.SpaceTime → ℝ)
    (p : (thm1569Neg R).flow.Slice τ) :
    thm1569DilationPullback R ψ s s' v ⟨⟨τ, τ.2.2⟩, p⟩ =
      v ⟨⟨τ', τ'.2.2⟩, sliceDilation ψ τ τ' p⟩ := by
  obtain ⟨τ', hτ'm⟩ := τ'
  simp only at hτ'
  subst hτ'
  unfold thm1569DilationPullback
  split_ifs with h
  · rfl
  · exact absurd ⟨τ.2.1, hτ'm.2⟩ h

/-- **`ν_{x;s}(𝒮_s) = 0`** for `s < 𝔱(x)`, `s < 0`, `Δ ≥ 3` (Theorem 15.28(b) with
Lemma 15.16(b), Definition 3.19 form): as `limitRow_conjugate_singularSlice_null`, reading the
measure-zero subset `{r̃ = 0}_s ⊇ 𝒮_s` at the kernel `ν_{x;s}`. -/
theorem limitRow_kernel_singularSlice_null {n Δ : ℕ} [NeZero (Module.finrank ℝ E)]
    (hn : Module.finrank ℝ E = n) (hΔ : CanonicalSplittingRegularity.{u} n Δ) (h3 : 3 ≤ Δ)
    {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    (hZ : IsLimitRowSlabLimit Z φ R C) (s τ : R.times) (hsτ : s < τ) (hs : (s : ℝ) < 0)
    (x : R.flow.Slice τ) :
    R.flow.kernel s τ hsτ.le x {y | (⟨s, y⟩ : R.flow.SpaceTime) ∉ R.flow.regularPart} = 0 := by
  obtain ⟨σ, hσ, rad, hrad⟩ := thm1528RadiusSelection (E := E) Y Z hlim φ R C hZ
  have hZ' := isLimitRowSlabLimit_subseq hZ hσ
  obtain ⟨N, hN⟩ := hZ'.exists_setting_restrict hlim ((s : ℝ) - 1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hradN := hrad _ N hlt hS
  have hsw : (s : ℝ) ∈ Ioo ((s : ℝ) - 1) 0 := ⟨by linarith, hs⟩
  have h0 := thm1528NullSliceEvery (E := E) hn hΔ h3 Y Z hlim (φ ∘ σ) R _ hZ' _ N hlt hS rad
    hradN s hsw
  refine measure_mono_null ?_ (h0 τ hsτ x)
  intro y hy
  exact ⟨hsw, thm1528RadiusSingular_of_chartRealization limitRowWindowChartRealization Y Z hlim
    (φ ∘ σ) R _ hZ' _ N hlt hS rad hradN _ hy hsw⟩

variable (E) in
/-- **Child (k-2): heat flows of bounded continuous data are regular heat solutions** (Bamler II,
Theorem 9.12(c),(f); used at TeX l.5090 and l.5731). For a limit-row slab limit, `t₀ < 0` and
`g` bounded continuous on `𝒳_{t₀}`, the metric-flow heat flow `z ↦ ∫ g dν_{z;t₀}` is bounded by
`‖g‖`, continuous on `ℛ_{[t₀,0)}` and a smooth solution of `□u = 0` in every regular chart at
times in `(t₀, 0)`.

*Why true.* Bound: `ν_{z;t₀}` are probability measures. Smoothness and `□ = 0` on `ℛ_{(t₀,0)}`:
Bamler II Thm 9.12(c) (heat flows over the left-open interval are smooth on the regular part).
Continuity at `y ∈ ℛ_{t₀}`: as `z → y` within `ℛ`, `ν_{z;t₀} → δ_y` weakly (in a regular chart
`ν_{z;t₀} = K(z;·) dg` near `y`, Thm 9.12(f); `Var(ν_{z;t₀}) ≤ H_n(𝔱 z - t₀) → 0`), and `g` is
bounded continuous. The same content as `Thm1528KernelHeatFlowRegularStatement` with continuous
initial data. Est. 80–150 lines over the regular-part heat-kernel API. -/
def Thm1569KernelHeatFlowRegularStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 4 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ (t₀ : R.times), (t₀ : ℝ) < 0 → ∀ g : R.flow.Slice t₀ →ᵇ ℝ,
        Thm1528RegularHeatSolution R.flow t₀ (thm1528KernelHeatFlow R.flow t₀ g)

variable (E) in
/-- **Child (k-1): the dilation pulls regular heat solutions back to regular heat solutions**
(TeX l.5730, "the flow of `τ∂_𝔱 - τ∇f_∞` is a dilation on `ℛ`"). In the setting of
`Thm1569DilationKernelRegularStatement`, for `s, s' < 0` (`λ = s'/s`) and a regular heat solution
`v` from `s'`, the pullback `v ∘ D_λ` is a regular heat solution from `s`.

*Why true.* By the clauses `ψ_τ(ℛ_τ) = U`, so `D_λ` maps `ℛ_{[s,0)}` onto `ℛ_{[s',0)}` (bound
and domain); for `y ∈ U`, `τ ↦ ψ_τ⁻¹ y` is a flow line of `∂_𝔱 - ∇f`, so `D_λ` is the flow of
`∂_𝔱 - ∇f` from time `τ` to `λτ`, smooth on `ℛ` (continuity). In soliton coordinates `(y, τ)`
(`∂_𝔱 - ∇f = ∂_τ`), (15.70) gives `g_τ = |τ| g_∞` (`L_{∂_𝔱-∇f} g = -2Ric - 2∇²f = -g/τ`) and
`∂_𝔱 f = |∇f|²` (trace of (15.70) and the conjugate heat equation of `K(x₀;·)`), so `f = f(y)`;
then `dD_λ(∂_𝔱) = λ ∂_𝔱` and `Δ_{g_τ}(v ∘ D_λ) = λ (Δ_{g_{λτ}} v) ∘ D_λ`, hence
`□(v ∘ D_λ) = λ (□v) ∘ D_λ = 0`. Est. 150–250 lines (split: flow-map identification of `D_λ`
on `ℛ`; metric scaling; chart computation). -/
def Thm1569DilationPullbackRegularStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 4 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ → Thm1569Complete R.flow n x₀ →
        ∀ (X : Type u) [MetricSpace X], CompleteSpace X →
        ∀ (ψ : ∀ t : (thm1569Neg R).times,
            (thm1569Neg R).flow.Slice t ≃ᵢ ScaledMetric (solitonScale t) X) (U : Set X),
          Thm1569DilationClauses R n x₀ ψ U →
          ∀ (s s' : (thm1569Neg R).times) (v : R.flow.SpaceTime → ℝ),
            Thm1528RegularHeatSolution R.flow s' v →
            Thm1528RegularHeatSolution R.flow s (thm1569DilationPullback R ψ s s' v)

/-- **The push child over (k-1), (k-2) and Theorem 15.28(d)** (explicit binder at the statement's
own `CSR(n,Δ)`, `4 ≤ Δ`). For bounded continuous `g` on `𝒳_{s'}`, `u = D_λ^*(heat flow of g)` is
a regular heat solution from `s` with `u = g ∘ D` on `𝒳_s`; 15.28(d) and `ν_{x;s}(𝒮_s) = 0`
give `∫ g dν_{D' x;s'} = u(x) = ∫ g ∘ D dν_{x;s}`; bounded continuous functions determine finite
measures. -/
theorem thm1569DilationKernelPush_of_children {n Δ : ℕ}
    (h1528d : Thm1528HeatFlowStatement.{u} E n Δ)
    (hHeat : Thm1569KernelHeatFlowRegularStatement.{u} E n Δ)
    (hPull : Thm1569DilationPullbackRegularStatement.{u} E n Δ) :
    Thm1569DilationKernelPushStatement.{u} E n Δ := by
  intro _ hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp X _ _ _ hX ψ U hcl
    s t s' t' hst hst' hlt hratio x hx
  have hc : ∀ r : (thm1569Neg R).times, NeZero (solitonScale (r : ℝ)) :=
    fun r => ⟨(solitonScale_pos r.2.1).ne'⟩
  have hs0 : (s : ℝ) ≠ 0 := s.2.1.ne
  have ht0 : (t : ℝ) ≠ 0 := t.2.1.ne
  have ht0' : (t' : ℝ) ≠ 0 := t'.2.1.ne
  have ht' : (t' : ℝ) = s' / s * t := by
    field_simp at hratio ⊢
    linarith
  have hs' : (s' : ℝ) = s' / s * s := by field_simp
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  rw [integral_map (continuous_sliceDilation hc ψ s s').aemeasurable
    g.continuous.aestronglyMeasurable]
  obtain ⟨M, hltM, hS⟩ := hW (-1) (by norm_num)
  have hu := hPull hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp X hX ψ U hcl
    s s' _ (hHeat hn hcsr hΔ Y Z hlim φ R C hZ hW ⟨s', s'.2.2⟩ s'.2.1 g)
  have key := h1528d hn hcsr (by omega) Y Z hlim φ R C hZ (-1) M hltM hS ⟨s, s.2.2⟩ _ hu
    ⟨⟨t, t.2.2⟩, x⟩ hx hst hlt t.2.1
  have hux : thm1569DilationPullback R ψ s s' (thm1528KernelHeatFlow R.flow ⟨s', s'.2.2⟩ g)
      ⟨⟨t, t.2.2⟩, x⟩ =
        ∫ y, g y ∂((thm1569Neg R).flow.kernel s' t' hst' (sliceDilation ψ t t' x)) := by
    rw [thm1569DilationPullback_apply ψ s s' t t' ht']
    unfold thm1528KernelHeatFlow
    exact dite_eq_left hst'
  have hus : ∀ y : (thm1569Neg R).flow.Slice s,
      thm1569DilationPullback R ψ s s' (thm1528KernelHeatFlow R.flow ⟨s', s'.2.2⟩ g)
        ⟨⟨s, s.2.2⟩, y⟩ = g (sliceDilation ψ s s' y) := by
    intro y
    rw [thm1569DilationPullback_apply ψ s s' s s' hs']
    exact thm1528KernelHeatFlow_initial R.flow ⟨s', s'.2.2⟩ g _
  have hnull := limitRow_kernel_singularSlice_null hn hcsr (by omega) hlim hZ ⟨s, s.2.2⟩
    ⟨t, t.2.2⟩ hlt s.2.1 x
  rw [← hux]
  refine key.trans (integral_congr_ae ?_)
  have hae : ∀ᵐ y ∂((thm1569Neg R).flow.kernel s t hst x),
      (⟨⟨s, s.2.2⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart :=
    ae_iff.2 hnull
  filter_upwards [hae] with y hy
  rw [Set.indicator_of_mem (by exact hy :
    y ∈ {y : R.flow.Slice ⟨s, s.2.2⟩ | (⟨⟨s, s.2.2⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart})]
  exact hus y

/-- **`Thm1569DilationKernelRegularStatement` over (k-1), (k-2) and Theorem 15.28(d)**. -/
theorem thm1569DilationKernelRegular_of_children {n Δ : ℕ}
    (h1528d : Thm1528HeatFlowStatement.{u} E n Δ)
    (hHeat : Thm1569KernelHeatFlowRegularStatement.{u} E n Δ)
    (hPull : Thm1569DilationPullbackRegularStatement.{u} E n Δ) :
    Thm1569DilationKernelRegularStatement.{u} E n Δ :=
  thm1569DilationKernelRegular_of_push (thm1569DilationKernelPush_of_children h1528d hHeat hPull)

end RicciFlow.Bamler.Structure
