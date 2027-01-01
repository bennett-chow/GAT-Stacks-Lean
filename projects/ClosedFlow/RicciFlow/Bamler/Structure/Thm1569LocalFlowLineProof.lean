/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569CompletenessProof
import RicciFlow.Bamler.Structure.Thm1560WorldlineProof
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelPositive
import DifferentialGeometry.Topology.Manifold.ContMDiffLogarithm

/-! # Theorem 15.69: local flow lines of `∂_𝔱 - ∇f`, over a Picard–Lindelöf child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69 (TeX l.5581), proof
paragraph "Next, suppose that `Δ ≥ 3`" (TeX l.5722–5726: "any maximal trajectory `γ` of
`τ∂_𝔱 - τ∇f`"), and the trajectories of Claim 15.65 (TeX l.5506).

The frozen child `Thm1569LocalFlowLineStatement` (`Thm1569CompletenessProof.lean`) is closed in
`thm1569LocalFlowLine_of_chartGradientFlow` over one generic child:

* `ChartGradientFlowStatement` — local existence (Picard–Lindelöf) of an integral curve of the
  time-dependent gradient field `-∇_{g_s} F(s, ·)` on a manifold, for a jointly smooth metric
  family and a jointly smooth function.

## The glue (proved here)

1. *Potential in a chart* (`thm1569_chartValue_potential_contMDiffOn`,
   `thm1569_potential_slice_contMDiff`): in a regular chart, at interior chart times `s < 0`,
   `f = -log K(x₀; ·) - (n/2) log(4π|s|)` is the kernel density of `ν_{x₀;s}` read in the
   chart (`regularPartHeatKernel_toSpaceTime_eq`) under `-log`, jointly smooth (Definition 9.11
   (5), `IsConjugateHeatOn.jointSmooth`) and positive (`MetricFlowPair.regularPartHeatKernel_pos`).
2. *One chart*: the child gives `β` through the chart point of `x`; `γ σ = c(β σ, σ)`.
3. *Every chart* (`mfderiv_gradientFun_eq_of_isometry`): regular charts of the limit are
   compatible (`thm1560_compat`, from `H`-concentration); the transition `χ` is a local
   diffeomorphism and an isometry of `g_σ` at nearby times, and `f` is a function on space-time,
   so `dχ(∇f) = ∇f`, and `χ ∘ β` is the lift of `γ` in the other chart. No ODE uniqueness is
   needed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The child -/

/-- **Child (Picard–Lindelöf for a time-dependent gradient field on a manifold).** Let
`(g_s)` be a family of Riemannian metrics on an `d`-manifold `M` that is jointly smooth across
`[a, b] × M` (`MetricFamilyLocallySmoothOn`), and `F : ℝ → M → ℝ` jointly smooth on
`(a, b) × M`. Then through every `p ∈ M` at every time `σ ∈ (a, b)` passes a local solution
`β` of `β'(s) = -∇_{g_s} F(s, ·)(β s)`. Source: the ODE step implicit in TeX l.5723 (trajectories
of `τ∂_𝔱 - τ∇f`). *Why true:* in a chart of `M` around `p`, the field is
`(s, y) ↦ -G(s, y)⁻¹ dF(s, y)`, `G` the Gram matrix of `g_s`, which is `C^∞` near `(σ, p)` by
the joint smoothness of `g` (local smooth extension `l` agreeing with `g` on `[a, b] × M`) and of
`F`; Picard–Lindelöf (`IsPicardLindelof`) gives a `C^1` solution in coordinates on a short
interval around `σ` staying in the chart, and its coordinate derivative is the manifold
derivative. -/
def ChartGradientFlowStatement : Prop :=
  ∀ (d : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] (g : ℝ → SmoothRiemannianMetric (𝓡 d) M) (a b : ℝ),
    MetricFamilyLocallySmoothOn g a b → ∀ F : ℝ → M → ℝ,
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × M => F z.1 z.2)
      (Ioo a b ×ˢ univ) →
    ∀ σ ∈ Ioo a b, ∀ p : M, ∃ ε > 0, ∃ β : ℝ → M, β σ = p ∧
      ∀ s ∈ Ioo (σ - ε) (σ + ε), HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) β s
        ((1 : ℝ →L[ℝ] ℝ).smulRight (-gradientFun (g s) (F s) (β s)))

/-! ## Naturality of the gradient under local isometries -/

/-- **The gradient is natural under local isometries.** If `χ` is a local diffeomorphism at `y`
whose differential pulls `g'` back to `g` at `y`, and `f = f' ∘ χ` near `y` with `f'`
differentiable at `χ y`, then `dχ_y(∇_g f(y)) = ∇_{g'} f'(χ y)`. -/
theorem mfderiv_gradientFun_eq_of_isometry {d d' : ℕ} {M : Type*} {M' : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin d')) M']
    [IsManifold (𝓡 d') ∞ M']
    (g : SmoothRiemannianMetric (𝓡 d) M) (g' : SmoothRiemannianMetric (𝓡 d') M')
    {χ : M → M'} {y : M} (hχ : IsLocalDiffeomorphAt (𝓡 d) (𝓡 d') ∞ χ y)
    (hiso : ∀ v w : TangentSpace (𝓡 d) y, g'.inner (χ y) (mfderiv (𝓡 d) (𝓡 d') χ y v)
      (mfderiv (𝓡 d) (𝓡 d') χ y w) = g.inner y v w)
    {f : M → ℝ} {f' : M' → ℝ} (hf' : MDifferentiableAt (𝓡 d') 𝓘(ℝ, ℝ) f' (χ y))
    (hff : f =ᶠ[𝓝 y] f' ∘ χ) :
    mfderiv (𝓡 d) (𝓡 d') χ y (gradientFun g f y) = gradientFun g' f' (χ y) := by
  symm
  apply gradientFun_eq_of_flat
  have hd : MDifferentiableAt (𝓡 d) (𝓡 d') χ y := hχ.mdifferentiableAt (by simp)
  have hmv : mvfderiv (𝓡 d) f y = mvfderiv (𝓡 d) (f' ∘ χ) y := by
    unfold mvfderiv
    rw [hff.mfderiv_eq]
    rfl
  ext w'
  set e := hχ.mfderivToContinuousLinearEquiv (by simp)
  obtain ⟨w, rfl⟩ : ∃ w, mfderiv (𝓡 d) (𝓡 d') χ y w = w' := ⟨e.symm w', e.apply_symm_apply w'⟩
  simp only [ContinuousLinearMap.coe_coe, metricFlatEquiv_apply]
  rw [hiso, inner_gradientFun, hmv, mvfderiv_comp_apply y hf' hd w]

/-! ## The potential in a regular chart -/

section Potential

variable {R : MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- The time set of the pair is order connected. -/
theorem thm1569_ordConnected_times (hT : R.times = Iic 0) : R.times.OrdConnected := by
  rw [hT]
  exact ordConnected_Iic

/-- Every time of the pair has an earlier time. -/
theorem thm1569_exists_lt_times (hT : R.times = Iic 0) :
    ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := by
  rw [hT]
  intro t ht
  exact ⟨t - 1, by rw [mem_Iic] at ht ⊢; linarith, by linarith⟩

/-- A negative time is an interior time of the pair. -/
theorem thm1569_times_mem_nhds (hT : R.times = Iic 0) {s : ℝ} (hs : s < 0) : R.times ∈ 𝓝 s := by
  rw [hT]
  exact Iic_mem_nhds hs

/-- An interior chart time is a relatively open chart time. -/
theorem thm1569_mem_openTimes {I : Set ℝ} {F : MetricFlow.{u} I} {c : F.RegularChart} {s : ℝ}
    (hs : s ∈ interior c.times) : s ∈ c.openTimes :=
  ⟨interior_subset hs, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hs)⟩

/-- **The potential read in a regular chart** at a relatively open chart time `s < 𝔱(x₀)`:
`f(c(q, s)) = -log v(s, q) - (n/2) log(4π(𝔱(x₀) - s))`, `v` the kernel density of `ν_{x₀;s}`. -/
theorem thm1569_potential_toSpaceTime (hT : R.times = Iic 0) (n : ℕ) (x₀ : R.flow.SpaceTime)
    (c : R.flow.RegularChart) {s : ℝ} (h : s ∈ c.times) (hs : s ∈ c.openTimes)
    (hsx : s < x₀.time) (q : c.Carrier) :
    thm1569Potential R.flow n x₀ (c.toSpaceTime (q, ⟨s, h⟩)) =
      -Real.log (c.kernelDensity x₀ s q) -
        (n : ℝ) / 2 * Real.log (4 * Real.pi * ((x₀.time : ℝ) - s)) := by
  unfold thm1569Potential
  rw [regularPartHeatKernel_toSpaceTime_eq (thm1569_ordConnected_times hT)
    (thm1569_exists_lt_times hT) c x₀ hs hsx q]
  rfl

/-- The kernel density is positive at relatively open chart times `s < 𝔱(x₀)`. -/
theorem thm1569_kernelDensity_pos (hT : R.times = Iic 0) (x₀ : R.flow.SpaceTime)
    (c : R.flow.RegularChart) {s : ℝ} (hs : s ∈ c.openTimes) (hsx : s < x₀.time)
    (q : c.Carrier) : 0 < c.kernelDensity x₀ s q := by
  rw [← regularPartHeatKernel_toSpaceTime_eq (thm1569_ordConnected_times hT)
    (thm1569_exists_lt_times hT) c x₀ hs hsx q]
  exact R.regularPartHeatKernel_pos (thm1569_ordConnected_times hT) (thm1569_exists_lt_times hT)
    (c.isRegularPoint _ hs.2) hsx

/-- An interior chart time before `𝔱(x₀)` is a kernel time. -/
theorem thm1569_mem_kernelTimes (hT : R.times = Iic 0) (x₀ : R.flow.SpaceTime)
    (c : R.flow.RegularChart) {s : ℝ} (hs : s ∈ interior c.times) (hsx : s < x₀.time) :
    s ∈ c.kernelTimes x₀.time :=
  c.mem_kernelTimes_of_mem_nhdsWithin (thm1569_ordConnected_times hT)
    (thm1569_mem_openTimes hs).2 (c.times_subset (interior_subset hs)) x₀.time.2 hsx

/-- **The potential is smooth on each slice** of a regular chart at an interior chart time
`s < 𝔱(x₀)`. -/
theorem thm1569_potential_slice_contMDiff (hT : R.times = Iic 0) (n : ℕ) (x₀ : R.flow.SpaceTime)
    (c : R.flow.RegularChart) {s : ℝ} (hs : s ∈ interior c.times) (hsx : s < x₀.time) :
    ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞
      (fun q => thm1569Potential R.flow n x₀ (c.toSpaceTime (q, ⟨s, interior_subset hs⟩))) := by
  have hk := thm1569_mem_kernelTimes hT x₀ c hs hsx
  have hsm := (c.isConjugateHeatOn_kernelDensity x₀ hk hk le_rfl).sliceSmooth s ⟨le_rfl, le_rfl⟩
  have hO := thm1569_mem_openTimes hs
  have h1 : ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (fun q => -Real.log (c.kernelDensity x₀ s q) -
      (n : ℝ) / 2 * Real.log (4 * Real.pi * ((x₀.time : ℝ) - s))) univ :=
    (hsm.contMDiffOn.log fun q _ => (thm1569_kernelDensity_pos hT x₀ c hO hsx q).ne').neg.sub
      contMDiffOn_const
  rw [← contMDiffOn_univ]
  exact h1.congr fun q _ => thm1569_potential_toSpaceTime hT n x₀ c _ hO hsx q

/-- **The potential is jointly smooth in a regular chart** on `(a, b) × M'`, for kernel times
`a ≤ b` of `𝔱(x₀)` with `(a, b)` relatively open chart times. -/
theorem thm1569_chartValue_potential_contMDiffOn (hT : R.times = Iic 0) (n : ℕ)
    (x₀ : R.flow.SpaceTime) (c : R.flow.RegularChart) {a b : ℝ}
    (ha : a ∈ c.kernelTimes x₀.time) (hb : b ∈ c.kernelTimes x₀.time) (hab : a ≤ b)
    (hsub : Ioo a b ⊆ c.openTimes) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 c.dim)) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × c.Carrier => c.chartValue (thm1569Potential R.flow n x₀) z.1 z.2)
      (Ioo a b ×ˢ univ) := by
  have hj := (c.isConjugateHeatOn_kernelDensity x₀ ha hb hab).jointSmooth
  have hlt : ∀ z ∈ Ioo a b ×ˢ (univ : Set c.Carrier), z.1 < x₀.time :=
    fun z hz => hz.1.2.trans hb.2.1
  have h1 := hj.log fun z hz => (thm1569_kernelDensity_pos hT x₀ c (hsub hz.1) (hlt z hz)
    z.2).ne'
  have h4 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 c.dim)) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × c.Carrier => 4 * Real.pi * ((x₀.time : ℝ) - z.1)) (Ioo a b ×ˢ univ) :=
    contMDiffOn_const.mul (contMDiffOn_const.sub contMDiff_fst.contMDiffOn)
  have h5 := h4.log fun z hz => by
    have := hlt z hz
    have : (0 : ℝ) < 4 * Real.pi * ((x₀.time : ℝ) - z.1) := by
      have := Real.pi_pos
      have : (0 : ℝ) < (x₀.time : ℝ) - z.1 := by linarith
      positivity
    exact this.ne'
  refine (h1.neg.sub ((contMDiffOn_const (c := (n : ℝ) / 2)).mul h5)).congr fun z hz => ?_
  rw [c.chartValue_of_mem _ (hsub hz.1).1]
  exact thm1569_potential_toSpaceTime hT n x₀ c _ (hsub hz.1) (hlt z hz) z.2

end Potential

/-! ## The closure -/

variable (E) in
/-- **Local flow lines of `∂_𝔱 - ∇f` (Theorem 15.69), over the Picard–Lindelöf child.** -/
theorem thm1569LocalFlowLine_of_chartGradientFlow {n Δ : ℕ}
    (hODE : ChartGradientFlowStatement.{u}) : Thm1569LocalFlowLineStatement.{u} E n Δ := by
  classical
  intro _ _ _ _ _ _ Y Z _ φ R C hZ _ x₀ hx₀ W _ _ _ _ x hx hxt
  have hT : R.times = Iic 0 := hZ.2.1
  obtain ⟨c, hcN, ⟨p, t⟩, hp⟩ := hx
  have hxσ : (x.time : ℝ) = t := by rw [← hp]; rfl
  set σ₀ : ℝ := (t : ℝ) with hσ₀
  have hσ0 : σ₀ < 0 := hxσ ▸ hxt
  have hcn : c.times ∈ 𝓝 σ₀ := by
    rw [← nhdsWithin_eq_nhds.2 (thm1569_times_mem_nhds hT hσ0), ← hxσ]
    exact hcN
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hcn
  set δ : ℝ := min ε (-σ₀) / 4 with hδ
  have hδ0 : 0 < δ := by
    have : 0 < min ε (-σ₀) := lt_min hε (by linarith)
    positivity
  have hδε : δ * 4 ≤ ε := by
    have := min_le_left ε (-σ₀)
    rw [hδ]; linarith
  have hδσ : δ * 4 ≤ -σ₀ := by
    have := min_le_right ε (-σ₀)
    rw [hδ]; linarith
  -- the open interval `O` of interior chart times, all negative
  have hO : Ioo (σ₀ - 2 * δ) (σ₀ + 2 * δ) ⊆ interior c.times := by
    refine interior_maximal (fun s hs => hball ?_) isOpen_Ioo
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  have hOneg : ∀ s ∈ Ioo (σ₀ - 2 * δ) (σ₀ + 2 * δ), s < 0 := fun s hs => by linarith [hs.2]
  have hx0 : (x₀.time : ℝ) = 0 := hx₀
  have hOk : ∀ s ∈ Ioo (σ₀ - 2 * δ) (σ₀ + 2 * δ), s ∈ c.kernelTimes x₀.time := fun s hs =>
    thm1569_mem_kernelTimes hT x₀ c (hO hs) (by rw [hx0]; exact hOneg s hs)
  have hamem : σ₀ - δ ∈ Ioo (σ₀ - 2 * δ) (σ₀ + 2 * δ) := ⟨by linarith, by linarith⟩
  have hbmem : σ₀ + δ ∈ Ioo (σ₀ - 2 * δ) (σ₀ + 2 * δ) := ⟨by linarith, by linarith⟩
  have hab : Ioo (σ₀ - δ) (σ₀ + δ) ⊆ Ioo (σ₀ - 2 * δ) (σ₀ + 2 * δ) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  have hsm : MetricFamilyLocallySmoothOn c.metric (σ₀ - δ) (σ₀ + δ) :=
    c.isRicciFlowOn.locallySmooth _ (interior_subset (hO hamem)) _
      (interior_subset (hO hbmem)) (by linarith)
  have hF := thm1569_chartValue_potential_contMDiffOn hT n x₀ c (hOk _ hamem) (hOk _ hbmem)
    (by linarith) fun s hs => thm1569_mem_openTimes (hO (hab hs))
  obtain ⟨ε₁, hε₁, β, hβ0, hβ⟩ := hODE c.dim c.Carrier c.metric _ _ hsm _ hF σ₀
    ⟨by linarith, by linarith⟩ p
  set ε₂ : ℝ := min ε₁ δ with hε₂
  have hε₂0 : 0 < ε₂ := lt_min hε₁ hδ0
  have hJβ : Ioo (σ₀ - ε₂) (σ₀ + ε₂) ⊆ Ioo (σ₀ - ε₁) (σ₀ + ε₁) :=
    Ioo_subset_Ioo (by linarith [min_le_left ε₁ δ]) (by linarith [min_le_left ε₁ δ])
  have hJO : Ioo (σ₀ - ε₂) (σ₀ + ε₂) ⊆ Ioo (σ₀ - 2 * δ) (σ₀ + 2 * δ) :=
    Ioo_subset_Ioo (by linarith [min_le_right ε₁ δ]) (by linarith [min_le_right ε₁ δ])
  let γ : ℝ → R.flow.SpaceTime := fun s =>
    if h : s ∈ c.times then c.toSpaceTime (β s, ⟨s, h⟩) else x
  have hγ : ∀ s (h : s ∈ c.times), γ s = c.toSpaceTime (β s, ⟨s, h⟩) :=
    fun s h => by simp only [γ, dite_eq_left h]
  refine ⟨Ioo (σ₀ - ε₂) (σ₀ + ε₂), isOpen_Ioo, ordConnected_Ioo, ?_, ?_, γ, ?_, ?_⟩
  · rw [hxσ]; exact ⟨by linarith, by linarith⟩
  · exact fun s hs => hOneg s (hJO hs)
  · rw [hxσ, hγ _ t.2, ← hp]
    exact congrArg (fun q => c.toSpaceTime (q, t)) hβ0
  intro s hs
  have hsI := hO (hJO hs)
  have hs0 := hOneg s (hJO hs)
  have hsO := thm1569_mem_openTimes hsI
  refine ⟨by rw [hγ s hsO.1]; rfl, by rw [hγ s hsO.1]; exact c.isRegularPoint _ hsO.2, ?_⟩
  intro c' hσ' p' hp'
  have hsO' := thm1569_mem_openTimes hσ'
  have hpp : c.toSpaceTime (β s, ⟨s, hsO.1⟩) = c'.toSpaceTime (p', ⟨s, hsO'.1⟩) :=
    (hγ s hsO.1).symm.trans hp'.symm
  obtain ⟨χ, U, Jt, hU, hβU, hχp, hJt, hJc, hJc', hdiff, hiso, htr⟩ :=
    thm1560_compat hZ c c' (β s, ⟨s, hsO⟩) (p', ⟨s, hsO'⟩) (Subtype.ext hpp)
  have hJt' : Jt ∈ 𝓝 s := by
    rw [← nhdsWithin_eq_nhds.2 (thm1569_times_mem_nhds hT hs0)]
    exact hJt
  have hsJt : s ∈ Jt := mem_of_mem_nhds hJt'
  have htr' : ∀ y ∈ U, ∀ s' (h1 : s' ∈ c.openTimes) (h2 : s' ∈ c'.openTimes), s' ∈ Jt →
      c.toSpaceTime (y, ⟨s', h1.1⟩) = c'.toSpaceTime (χ y, ⟨s', h2.1⟩) :=
    fun y hy s' h1 h2 h3 => congrArg Subtype.val (htr y hy s' h1 h2 h3)
  have hβs := hβ s (hJβ hs)
  let χ₀ : c.Carrier → c'.Carrier := χ
  refine ⟨χ₀ ∘ β, hχp, ?_, ?_⟩
  · have hU' : β ⁻¹' U ∈ 𝓝 s := hβs.continuousAt.preimage_mem_nhds (hU.mem_nhds hβU)
    filter_upwards [hJt', hU', isOpen_Ioo.mem_nhds hs] with s' h1 h2 h3 hs'c'
    rw [hγ s' (interior_subset (hO (hJO h3)))]
    exact (htr' (β s') h2 s' (hJc h1) (hJc' h1) h1).symm
  · have hd : IsLocalDiffeomorphAt (𝓡 c.dim) (𝓡 c'.dim) ∞ χ₀ (β s) := hdiff ⟨β s, hβU⟩
    have hmd : MDifferentiableAt (𝓡 c.dim) (𝓡 c'.dim) χ₀ (β s) := hd.mdifferentiableAt (by simp)
    have hf' := (thm1569_potential_slice_contMDiff hT n x₀ c' hσ'
      (by rw [hx0]; exact hs0)).mdifferentiableAt (by simp) (x := χ₀ (β s))
    have hff : c.chartValue (thm1569Potential R.flow n x₀) s =ᶠ[𝓝 (β s)]
        (fun q => thm1569Potential R.flow n x₀ (c'.toSpaceTime (q, ⟨s, interior_subset hσ'⟩)))
          ∘ χ₀ := by
      filter_upwards [hU.mem_nhds hβU] with y hy
      rw [c.chartValue_of_mem _ hsO.1]
      exact congrArg (thm1569Potential R.flow n x₀) (htr' y hy s hsO hsO' hsJt)
    have hnat := mfderiv_gradientFun_eq_of_isometry (c.metric s) (c'.metric s) hd
      (hiso s hsJt (β s) hβU) hf' hff
    refine (HasMFDerivAt.comp s hmd.hasMFDerivAt hβs).congr_mfderiv ?_
    have key : ∀ (r : ℝ) (v : TangentSpace (𝓡 c.dim) (β s)),
        mfderiv (𝓡 c.dim) (𝓡 c'.dim) χ₀ (β s) (r • -v) =
          r • -(mfderiv (𝓡 c.dim) (𝓡 c'.dim) χ₀ (β s) v) := fun r v => by
      rw [map_smul, map_neg]
    exact ContinuousLinearMap.ext fun (r : ℝ) =>
      (key r _).trans (congrArg (fun v => r • -v) hnat)

end RicciFlow.Bamler.Structure
