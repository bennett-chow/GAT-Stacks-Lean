/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560Static
import RicciFlow.Bamler.Structure.LimitRowSpacetimeGlue
import RicciFlow.Bamler.Structure.RegularPartSliceEngine
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelTwoVariable

/-! # Theorem 15.60, conclusions (1) and (2), from the space-time glue

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.60 (`Thm_limit_from_static`,
TeX line 5453), first paragraphs of the proof (lines 5480–5510).

The frozen children `Thm1560RicciFlatStatement E` and `Thm1560KernelIdentityStatement E`
(`Thm1560Static.lean`) are reduced to

* Lane B's gluing child `LimitRowSpacetimeGlueAlongStatement E` (glued maps `ψ_k` of Theorem
  9.31 along a further subsequence, with the two-point kernel field `kernel_pairs`);
* `LimitRowRegularStarStatement E` (`ℛ ⊆ ℛ*`, `Cor_RRstar_RR`, frozen elsewhere);
* two new children, each about one family of glued maps and points of `ℛ*` at interior chart
  times:
  - `Thm1560RicciEnergyDetectsStatement E`: a point of `ℛ*` with `Ric_∞ ≠ 0` forces a positive
    lower bound for the rows' Ricci energy on a compact time interval in `(-∞, 0)`;
  - `Thm1560KernelTimeDerivStatement E`: the identity `∂_{𝔱,x₁} K + ∂_{𝔱,x₀} K = 0` at
    points of `ℛ*`, given the two chart time derivatives.

Proved here, with no new hypothesis:

* `mem_interior_times_of_regularPart`: a chart point that is regular, at a time
  interior to `I`, has interior chart time (another chart through it, with open times, runs
  inside the open image of the first chart). So conclusion (1) at chart *end* times needs no
  separate continuity argument: there are none in `ℛ_{(a,0)}`.
* `ℛ_{(a,0)} ⊆ ℛ*` is `thm1550Reg_subset_limitRowStar` (`Thm1550Full.lean`), from
  `LimitRowRegularStarStatement`.
* `exists_hasDerivAt_chartValue_kernel_left`, `exists_hasDerivAt_chartValue_kernel_right`: the
  two chart time derivatives in `Thm1560KernelIdentity` exist (Bamler II, Theorem 9.12(f),
  `contMDiffOn_regularPartHeatKernel_left`, `contMDiffOn_regularPartHeatKernel`).
* the headlines `thm1560RicciFlat_of_glue` and `thm1560KernelIdentity_of_glue`.

## Faithfulness

* Both frozen statements are over the window `Ioo a 0` only, with `ℛ_{(a,0)} = thm1550Reg`.
  If `a ≥ 0` that set is empty; otherwise `a < 0` and the window setting is non-degenerate.
* (1) quantifies over every regular chart and every chart time; by the interior-time lemma
  every chart point of `ℛ_{(a,0)}` is at an interior chart time, so the reduction to interior
  times is exact.
* The energy hypothesis (B) is used along the glue subsequence `φ ∘ ns` (a subsequence of the
  whole sequence, so the energies still tend to `0`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Intrinsic lemmas -/

/-- **Regular chart points at interior times of `I` have interior chart time.** If
`x = c(p, s)` is regular and `I` is a neighbourhood of `s`, then a chart `φ'` through `x` has
times a neighbourhood of `s`, and its worldline `r ↦ φ'(q, r)` stays in the open image of `c`
for `r` near `s`; image points have chart times, so `c.times` is a neighbourhood of `s`. -/
theorem mem_interior_times_of_regularPart {I : Set ℝ} {F : MetricFlow.{u} I}
    (c : F.RegularChart) {s : ℝ} (hs : s ∈ c.times) (p : c.Carrier) (hIs : I ∈ 𝓝 s)
    (hreg : c.toSpaceTime (p, ⟨s, hs⟩) ∈ F.regularPart) : s ∈ interior c.times := by
  obtain ⟨φ', hnhds, ⟨q, σ⟩, hq⟩ := hreg
  have hσ : (σ : ℝ) = s := congrArg (fun z : F.SpaceTime => (z.time : ℝ)) hq
  have hφ' : φ'.times ∈ 𝓝 s := by
    rw [← nhdsWithin_eq_nhds.2 hIs]
    exact hnhds
  let f : φ'.times → F.SpaceTime := fun r => φ'.toSpaceTime (q, r)
  have hf : Continuous f :=
    φ'.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_const.prodMk continuous_id)
  have hmem : f ⁻¹' range c.toSpaceTime ∈ 𝓝 σ :=
    hf.continuousAt.preimage_mem_nhds
      (c.isOpen_range_toSpaceTime.mem_nhds ⟨(p, ⟨s, hs⟩), hq.symm⟩)
  obtain ⟨u, hu, hsub⟩ := (mem_nhds_subtype _ _ _).1 hmem
  rw [hσ] at hu
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hu, hφ'] with r hru hrφ
  obtain ⟨⟨p', r'⟩, hr'⟩ := hsub (show (⟨r, hrφ⟩ : φ'.times) ∈ Subtype.val ⁻¹' u from hru)
  have hrr : (r' : ℝ) = r := congrArg (fun z : F.SpaceTime => (z.time : ℝ)) hr'
  exact hrr ▸ r'.2

/-- **`∂_{𝔱,x₁} K(x₁; y)` exists** at an interior chart time `s`, for `y ∈ ℛ` with
`𝔱(y) < s < T`, `T ∈ I` (Bamler II, Theorem 9.12(f): `K(·; y)` is smooth on `ℛ_{>𝔱(y)}`). -/
theorem exists_hasDerivAt_chartValue_kernel_left {I : Set ℝ} {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) {y : F.SpaceTime}
    (hy : y ∈ F.regularPart) (c : F.RegularChart) {s T : ℝ} (hs : s ∈ interior c.times)
    (hT : T ∈ I) (hsT : s < T) (hys : (y.time : ℝ) < s) (p : c.Carrier) :
    ∃ d : ℝ, HasDerivAt (fun σ => c.chartValue (fun x => F.regularPartHeatKernel x y) σ p) d s := by
  have hO : s ∈ c.openTimes :=
    ⟨interior_subset hs, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hs)⟩
  have hsm := contMDiffOn_regularPartHeatKernel_left hI hIl hy c hT
  have hU : {t | t ∈ c.openTimes ∧ (y.time : ℝ) < t ∧ t < T} ∈ 𝓝 s := by
    filter_upwards [(isOpen_openTimes_inter_Iio hI hIl c T hT).mem_nhds ⟨hO, hsT⟩,
      Ioi_mem_nhds hys] with t ht ht'
    exact ⟨ht.1, ht', ht.2⟩
  have hat := hsm.contMDiffAt (show _ ∈ 𝓝 (s, p) from prod_mem_nhds hU univ_mem)
  have hcomp : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun σ => c.chartValue (fun x => F.regularPartHeatKernel x y) σ p) s :=
    hat.comp s (contMDiffAt_id.prodMk contMDiffAt_const)
  exact ⟨_, (mdifferentiableAt_iff_differentiableAt.1
    (hcomp.mdifferentiableAt (by simp))).hasDerivAt⟩

/-- **`∂_{𝔱,x₀} K(x; x₀)` exists** at an interior chart time `s < 𝔱(x)` (Bamler II,
Theorem 9.12(f): `K(x; ·)` is smooth on `ℛ_{<𝔱(x)}`). -/
theorem exists_hasDerivAt_chartValue_kernel_right {I : Set ℝ} {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (x : F.SpaceTime)
    (c : F.RegularChart) {s : ℝ} (hs : s ∈ interior c.times) (hsx : s < x.time)
    (p : c.Carrier) :
    ∃ d : ℝ, HasDerivAt (fun σ => c.chartValue (fun y => F.regularPartHeatKernel x y) σ p) d s := by
  have hO : s ∈ c.openTimes :=
    ⟨interior_subset hs, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hs)⟩
  have hsm := contMDiffOn_regularPartHeatKernel hI hIl c x
  have hU : {t | t ∈ c.openTimes ∧ t < x.time} ∈ 𝓝 s :=
    (isOpen_openTimes_inter_Iio hI hIl c x.time x.time.2).mem_nhds ⟨hO, hsx⟩
  have hat := hsm.contMDiffAt (show _ ∈ 𝓝 (s, p) from prod_mem_nhds hU univ_mem)
  have hcomp : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun σ => c.chartValue (fun y => F.regularPartHeatKernel x y) σ p) s :=
    hat.comp s (contMDiffAt_id.prodMk contMDiffAt_const)
  exact ⟨_, (mdifferentiableAt_iff_differentiableAt.1
    (hcomp.mdifferentiableAt (by simp))).hasDerivAt⟩

/-! ## The children -/

variable (E) in
/-- **Child (Ricci energy detects `Ric_∞ ≠ 0`).** Source: proof of Theorem 15.60, first
sentence ("the vanishing of `Ric` follows … from (`eq_intint_Ric_to_0`)"), with the glued maps
of Bamler II, Theorem 9.31 (`LimitRowSpacetimeMapsAlong'`). *Why true:* let `x = c(p, s)` be a
point of `ℛ*` at an interior chart time with `Ric_∞(x) ≠ 0`. By `joint_metric` the pulled
back metrics `ψ_k^* g_k` converge to `g^∞` in `C^∞` on a compact chart neighbourhood
`B × [s - η, s + η] ⊂ ℛ*` of `(p, s)` (`s + η < 0` since `ℛ*` lies at window times); by the
naturality of `Ric` (`ricciTensor_mfderiv_eq_jetRicci`), `|Ric_{g_k}|² ∘ ψ_k → |Ric_∞|²`
uniformly there, so `|Ric_{g_k}|² ≥ m > 0` on `ψ_k(B × {σ})` for large `k`. By `density_lower`
the conjugate kernel density of `ν^k_{T_k + σ}` is `≥ c > 0` there, and by `injOn` and
`slice_metric` the `g_k`-volume of `ψ_k(B × {σ})` is `≥ vol_{g^∞_σ}(B) / 2`. Hence the energy
on `[s - η, s + η]` is eventually `≥ 2η · m · c · vol(B) / 2 > 0`. -/
def Thm1560RicciEnergyDetectsStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)) (κ : ℕ → ℕ),
      StrictMono κ → LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat κ →
      ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ interior c.times) (p : c.Carrier),
        c.toSpaceTime (p, ⟨s, interior_subset hs⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat →
        metricRicciAt (c.metric s) p ≠ 0 →
        ∃ t₁ t₂ : ℝ, t₂ < 0 ∧ ∃ δ : ℝ≥0∞, 0 < δ ∧
          ∀ᶠ k in atTop, δ ≤ thm1560RicciEnergyOn (Z (φ (κ k))) t₁ t₂

variable (E) in
/-- **Child (`eq_K_dt_invariant` on `ℛ*`, given the two derivatives).** Source: proof of
Theorem 15.60, paragraphs 2–3 (TeX lines 5482–5510). *Why true:* fix `t₀ = s₀` and
`u^∞ ∈ C^∞_c(ℛ_{t₀})`. Transplanting `u^∞` by `ψ_k` gives heat flows `u''ⁱ_h` on the rows,
starting at times `h` near `t₀`, with `∂_t u''ⁱ_h + ∂_h u''ⁱ_h = 0` at `t = h`, converging
locally smoothly on `ℛ*` (from `joint_metric`, `time_vector`, `density_joint` and the kernel
tie `kernel_pairs`: `u''ⁱ_h(ψ_k x₁) = ∫ Kⁱ(ψ_k x₁; ·) u''ⁱ_h dgⁱ_h`). Since
`□ ∂_h u''ⁱ = 0` and `□ ∂_t u''ⁱ = 2 Ric · ∇²u''ⁱ`, Cauchy–Schwarz and the weighted Hessian
bound give `∫ |∂_h u''ⁱ + ∂_t u''ⁱ| dν_{t₁} ≤ (2 ∫∫ |Ric|² dν)^{1/2} (∫ |∇u''ⁱ|² dν_h)^{1/2}
→ 0` by (B); with the kernel floor `density_lower`, `∂_h u''^∞ + ∂_t u''^∞ = 0`. Then
`u''^∞_h = ∫ u''^∞_h K dg_h` and integration by parts at `h = t₀`, with
`∂_{𝔱,x} K = -Δ_x K` (the conjugate heat equation with `R = 0`, by Ricci flatness), give
`∫ u^∞ (∂_{𝔱,x₁} K + ∂_{𝔱,x} K) dg_{t₀} = 0` for every `u^∞`; the integrand is continuous in
`x` (Theorem 9.12(f)), so the identity holds pointwise. -/
def Thm1560KernelTimeDerivStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) → Thm1560RicciEnergyVanishes Z →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)) (κ : ℕ → ℕ),
      StrictMono κ → LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat κ →
      Thm1560RicciFlatOn R.flow (thm1550Reg R.flow a) →
      ∀ (c₁ c₀ : R.flow.RegularChart) (s₁ s₀ : ℝ) (h₁ : s₁ ∈ interior c₁.times)
        (h₀ : s₀ ∈ interior c₀.times), s₀ < s₁ → ∀ (p₁ : c₁.Carrier) (p₀ : c₀.Carrier),
        c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat →
        c₀.toSpaceTime (p₀, ⟨s₀, interior_subset h₀⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat →
        ∀ d₁ d₀ : ℝ,
          HasDerivAt (fun σ => c₁.chartValue (fun x => R.flow.regularPartHeatKernel x
            (c₀.toSpaceTime (p₀, ⟨s₀, interior_subset h₀⟩))) σ p₁) d₁ s₁ →
          HasDerivAt (fun σ => c₀.chartValue (fun y => R.flow.regularPartHeatKernel
            (c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩)) y) σ p₀) d₀ s₀ →
          d₁ + d₀ = 0

/-! ## The headlines -/

/-- **Theorem 15.60, conclusion (1) (`Ric = 0` on `ℛ_{(a,0)}`), over the glue.** Every chart
point of `ℛ_{(a,0)}` is at an interior chart time and lies in `ℛ*`; glued maps along `φ ∘ ns`
and `Ric_∞ ≠ 0` would give a positive Ricci energy lower bound along `φ ∘ ns`, against (B). -/
theorem thm1560RicciFlat_of_glue (hglue : LimitRowSpacetimeGlueAlongStatement.{u} E)
    (hstar : LimitRowRegularStarStatement.{u} E)
    (hdet : Thm1560RicciEnergyDetectsStatement.{u} E) :
    Thm1560RicciFlatStatement.{u} E := by
  intro _ Y Z hlim hB φ R C hZ a M hlt hS c s hs p hx
  have ha : a < 0 := hx.2.1.trans hx.2.2
  have hI := fun o => hS.ordConnected_times o
  have hIn := limitRowWindow_nontrivial ha hlt hS
  have hcompat := hS.regularPartsCompatible'
  have hIs : R.times ∈ 𝓝 s := by
    rw [hZ.2.1]
    exact Iic_mem_nhds hx.2.2
  have hint : s ∈ interior c.times := mem_interior_times_of_regularPart c hs p hIs hx.1
  by_contra hne
  obtain ⟨ns, hns, ⟨D⟩⟩ := hglue Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat id strictMono_id
  have hxs := thm1550Reg_subset_limitRowStar hstar hlim hZ hS hI hIn hcompat hx
  obtain ⟨t₁, t₂, ht₂, δ, hδ, hev⟩ := hdet Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
    (id ∘ ns) (strictMono_id.comp hns) D c s hint p hxs hne
  have htend := (hB t₁ t₂ ht₂).comp (hZ.1.comp (strictMono_id.comp hns)).tendsto_atTop
  obtain ⟨k, hk1, hk2⟩ := (hev.and (htend.eventually (gt_mem_nhds hδ))).exists
  exact absurd hk1 (not_le.2 hk2)

/-- **Theorem 15.60, conclusion (2) (`eq_K_dt_invariant` on `ℛ_{(a,0)}`), over the glue.** The
two chart time derivatives exist by Theorem 9.12(f); the identity is the translation child at
the points of `ℛ* ⊇ ℛ_{(a,0)}`, for glued maps along `φ ∘ ns`. -/
theorem thm1560KernelIdentity_of_glue (hglue : LimitRowSpacetimeGlueAlongStatement.{u} E)
    (hstar : LimitRowRegularStarStatement.{u} E)
    (htr : Thm1560KernelTimeDerivStatement.{u} E) :
    Thm1560KernelIdentityStatement.{u} E := by
  intro _ Y Z hlim hB φ R C hZ a M hlt hS hflat c₁ c₀ s₁ s₀ h₁ h₀ h01 p₁ p₀ hx₁ hx₀
  have ha : a < 0 := hx₁.2.1.trans hx₁.2.2
  have hI := fun o => hS.ordConnected_times o
  have hIn := limitRowWindow_nontrivial ha hlt hS
  have hcompat := hS.regularPartsCompatible'
  have hRt : R.times = Iic 0 := hZ.2.1
  have hRo : R.times.OrdConnected := by rw [hRt]; exact ordConnected_Iic
  have hRl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := by
    rw [hRt]
    exact fun t ht => ⟨t - 1, by simp only [mem_Iic] at ht ⊢; linarith, by linarith⟩
  have h0 : (0 : ℝ) ∈ R.times := by rw [hRt]; exact mem_Iic.2 le_rfl
  obtain ⟨ns, hns, ⟨D⟩⟩ := hglue Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat id strictMono_id
  obtain ⟨d₁, hd₁⟩ := exists_hasDerivAt_chartValue_kernel_left hRo hRl hx₀.1 c₁ h₁ h0
    hx₁.2.2 h01 p₁
  obtain ⟨d₀, hd₀⟩ := exists_hasDerivAt_chartValue_kernel_right hRo hRl
    (c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩)) c₀ h₀ h01 p₀
  exact ⟨d₁, d₀, hd₁, hd₀, htr Y Z hlim hB φ R C hZ a M hlt hS hI hIn hcompat (id ∘ ns)
    (strictMono_id.comp hns) D hflat c₁ c₀ s₁ s₀ h₁ h₀ h01 p₁ p₀
    (thm1550Reg_subset_limitRowStar hstar hlim hZ hS hI hIn hcompat hx₁)
    (thm1550Reg_subset_limitRowStar hstar hlim hZ hS hI hIn hcompat hx₀) d₁ d₀ hd₁ hd₀⟩

end RicciFlow.Bamler.Structure
