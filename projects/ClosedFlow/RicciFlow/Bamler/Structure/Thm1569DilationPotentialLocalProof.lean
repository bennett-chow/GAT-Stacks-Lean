/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569DilationPotentialInvProof
import RicciFlow.Bamler.Structure.Thm1569ModelManifoldSplit
import RicciFlow.Analysis.Manifold.RiemannianVolumeHomothetyImageProof
import RicciFlow.Analysis.Heat.SmoothKernelMeasure

/-! # Theorem 15.69, child (2-pot-U-loc) over the flow map (J762)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69, proof l.5730–5732 (the
soliton model's `map_probability`).

`Thm1569DilationPotentialLocalStatement` (`Thm1569DilationPotentialInvProof.lean`) is closed here
in `thm1569DilationPotentialLocal_of_children`, with `V = X`, over

* (FM-s) `Thm1569FlowMapSmoothStatement` and (FM-g) `Thm1569FlowMapMetricStatement`
  (`Thm1569ModelManifoldSplit.lean`), explicit binders: the flow map `Φ : ℛ_t → ℛ_s` is smooth
  and `Φ^* g_s = (s/t) g_t`;
* (K-rep) `Thm1569NegKernelSliceRepStatement`: `ν_t|ℛ_t = (toSlice)_* (K(x₀;·) dg_t)` on the slice
  manifold `ℛ_t` (Bamler II Thm 9.12(f), `R.conjugate = ν_{x₀;·}`);
* (K-cont) `Thm1569NegKernelSliceContinuousStatement`: `z ↦ K(x₀; z)` is continuous on `ℛ_t`;
* (K-scale) `Thm1569NegKernelFlowScaleStatement`: along flow lines of `∂_𝔱 - ∇f`,
  `K(x₀; z) = (s/t)^{n/2} K(x₀; Φ z)` (`f ∘ Φ = f`, `thm1569DilationPotential'`, and
  `K = (4π|t|)^{-n/2} e^{-f}`).

Proved here: the generic homothety change of variables for densities
`map_withDensity_of_bijective_homothety` (from the proved `riemannianVolumeHomothetyImage`:
`Φ^* g₂ = λ g₁` and `w₁ = λ^{m/2} w₂ ∘ Φ` give `Φ_*(w₁ dvol₁) = w₂ dvol₂`), the construction of the
flow map `Φ = toSlice⁻¹ ∘ ψ_s⁻¹ ∘ ψ_t ∘ toSlice` and its bijectivity from the dilation clauses,
and the assembly. `thm1569DilationModel_of_flowMap_kernel` closes child (2)
`Thm1569DilationModelStatement` over (FM-s), (FM-g), the three kernel children and (2-ker).

## Check of the children (Gaussian test)

`ℝⁿ`, `K(x₀; x, t) = (4π|t|)^{-n/2} e^{-|x|²/4|t|}`, `Φ(x) = (s/t)^{1/2} x`:
`K(x₀; Φ x, s) = (4π|s|)^{-n/2} e^{-|x|²/4|t|} = (t/s)^{n/2} K(x₀; x, t)`, i.e.
`K(x₀; x, t) = (s/t)^{n/2} K(x₀; Φ x, s)` (K-scale); `Φ^* g = (s/t) g` (FM-g), so
`Φ_*(K_t dx) = K_s dx`, the Gaussian of variance `2|s|`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

/-! ## Generic: homothety change of variables for densities -/

/-- **Homothety push-forward of a density measure.** If `Φ : M₁ → M₂` is a bijection between
Riemannian `m`-manifolds, differentiable with `Φ^* g₂ = λ g₁` (`λ > 0`), and
`w₁ = λ^{m/2} w₂ ∘ Φ` with `w₂` measurable, then `Φ_* (w₁ dvol_{g₁}) = w₂ dvol_{g₂}`. -/
theorem map_withDensity_of_bijective_homothety {m : ℕ} {M₁ M₂ : Type u}
    [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M₁] [IsManifold (𝓡 m) ∞ M₁]
    [T2Space M₁] [SigmaCompactSpace M₁] [TopologicalSpace M₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M₂] [IsManifold (𝓡 m) ∞ M₂] [T2Space M₂]
    [SigmaCompactSpace M₂] (g₁ : SmoothRiemannianMetric (𝓡 m) M₁)
    (g₂ : SmoothRiemannianMetric (𝓡 m) M₂) {lam : ℝ} (hlam : 0 < lam) {Φ : M₁ → M₂}
    (hbij : Function.Bijective Φ)
    (hΦ : ∀ p, MDifferentiableAt (𝓡 m) (𝓡 m) Φ p ∧ ∀ v w : TangentSpace (𝓡 m) p,
      g₂.inner (Φ p) (mfderiv (𝓡 m) (𝓡 m) Φ p v) (mfderiv (𝓡 m) (𝓡 m) Φ p w) =
        lam * g₁.inner p v w)
    {w₁ : M₁ → ℝ≥0∞} {w₂ : M₂ → ℝ≥0∞} (hw₂ : Measurable w₂)
    (hw : ∀ p, w₁ p = ENNReal.ofReal (lam ^ ((m : ℝ) / 2)) * w₂ (Φ p)) :
    ((riemannianVolumeMeasure (𝓡 m) M₁ g₁).withDensity w₁).map Φ =
      (riemannianVolumeMeasure (𝓡 m) M₂ g₂).withDensity w₂ := by
  have : BorelSpace M₁ := RicciFlow.Analysis.Heat.SmoothKernel.borelSpace_borelOf M₁
  have : BorelSpace M₂ := RicciFlow.Analysis.Heat.SmoothKernel.borelSpace_borelOf M₂
  have hΦm : Measurable Φ :=
    (continuous_iff_continuousAt.2 fun p => (hΦ p).1.continuousAt).measurable
  ext S hS
  have hH := RicciFlow.Analysis.Manifold.riemannianVolumeHomothetyImage M₁ M₂ rfl g₁ g₂ lam
    hlam univ Φ isOpen_univ hbij.1.injOn (fun p _ => hΦ p) (Φ ⁻¹' S) (subset_univ _) (hΦm hS)
  rw [image_preimage_eq S hbij.2] at hH
  rw [Measure.map_apply hΦm hS, withDensity_apply _ (hΦm hS), withDensity_apply _ hS,
    hH.2 w₂ hw₂, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_congr_fun (hΦm hS) fun p _ => hw p

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The kernel children -/

/-- The slice point `toSlice : ℛ_t → 𝒳_t` of the slice manifold at a negative time `t`, as a map
into the slice of the negative-time restriction `thm1569Neg R`. -/
def thm1569NegToSlice (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (n : ℕ)
    (t : (thm1569Neg R).times) : SliceManifold R.flow (t : ℝ) n → (thm1569Neg R).flow.Slice t :=
  fun z => SliceManifold.toSlice t.2.2 z

/-- `thm1569NegToSlice` is continuous (`SliceManifold.continuous_toSlice`). -/
theorem continuous_thm1569NegToSlice (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (n : ℕ)
    (t : (thm1569Neg R).times) : Continuous (thm1569NegToSlice R n t) :=
  SliceManifold.continuous_toSlice t.2.2

variable (E) in
/-- **(K-rep) `ν_t|ℛ_t = K(x₀;·) dg_t` on the slice manifold** (Bamler II Thm 9.12(f); TeX
l.5582, `dν_{x₀} = (4πτ)^{-n/2} e^{-f} dg`). In the setting of
`Thm1569DilationPotentialLocalStatement`, for every `t < 0` (and any σ-compactness instance on
`ℛ_t`), the restriction of `ν_{x₀;t} = R.conjugate_t` to `ℛ_t` is the push-forward along
`toSlice : ℛ_t → 𝒳_t` of `K(x₀;·) dvol_{g_t}`.

*Why true.* `𝒳_0 = {x₀}`, so `R.conjugate_t = ν_{x₀;t}`
(`ConjugateHeatFlow.probability_eq_kernel_of_subsingleton`); in each regular chart `c` with
`t ∈ c.openTimes`, `c_t^* ν_{x₀;t} = K(x₀; c(·, t)) dg'_t`
(`comap_kernel_eq_withDensity_regularPartHeatKernel`); `ι_c : c.Carrier → ℛ_t` is an injective
local isometry, so `vol_{g_t}` on its open image is `(ι_c)_* dg'_t`; every point of `ℛ_t` lies in
such a chart of dimension `n` (`thm1569_exists_sliceManifold_toSlice`); glue over a countable
cover of the σ-compact `ℛ_t` (as in `codimTwoBadRowSliceDensityMass`). Est. 100–150 lines. -/
def Thm1569NegKernelSliceRepStatement (n Δ : ℕ) : Prop :=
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
        ∀ (t : (thm1569Neg R).times) [SigmaCompactSpace (SliceManifold R.flow (t : ℝ) n)],
          ((thm1569Neg R).conjugate.probability t :
              Measure ((thm1569Neg R).flow.Slice t)).restrict
              {x | (⟨⟨t, t.2.2⟩, x⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart} =
            ((riemannianVolumeMeasure (𝓡 n) (SliceManifold R.flow (t : ℝ) n)
                (SliceManifold.metric R.flow (t : ℝ) n)).withDensity fun z =>
                  ENNReal.ofReal (R.flow.regularPartHeatKernel x₀
                    ((z : R.flow.regularPart) : R.flow.SpaceTime))).map
              (thm1569NegToSlice R n t)

variable (E) in
/-- **(K-cont) `K(x₀;·)` is continuous on the slice manifold `ℛ_t`** (`t < 0`). In the setting of
`Thm1569DilationPotentialLocalStatement`.

*Why true.* Near `z`, `ℛ_t` is the open image of `ι_c` for the regular chart `c` at `z`
(`isOpenEmbedding_toSliceManifold`), and `K(x₀; c(·, t))` is the chart value of the smooth
regular-part heat kernel (Thm 9.12, `regularPartHeatKernel` chart identity). Est. 30–60 lines. -/
def Thm1569NegKernelSliceContinuousStatement (n Δ : ℕ) : Prop :=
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
        ∀ t : ℝ, t < 0 →
          Continuous fun z : SliceManifold R.flow t n =>
            R.flow.regularPartHeatKernel x₀ ((z : R.flow.regularPart) : R.flow.SpaceTime)

variable (E) in
/-- **(K-scale) `K(x₀;·)` scales by `(s/t)^{n/2}` along flow lines** (TeX l.5730, (15.71)). In
the setting of `Thm1569DilationPotentialLocalStatement`, for `t, s < 0` and a map
`Φ : ℛ_t → ℛ_s` along flow lines of `∂_𝔱 - ∇f`, `K(x₀; z) = (s/t)^{n/2} K(x₀; Φ z)`.

*Why true.* `f = -log K(x₀;·) - (n/2) log(4πτ)` is constant along flow lines
(`thm1569DilationPotential'`, (15.71)), and `K(x₀;·) > 0` on `ℛ`, so
`K(x₀; z) = (4π|t|)^{-n/2} e^{-f(z)}` and `K(x₀; Φ z) = (4π|s|)^{-n/2} e^{-f(z)}`; the ratio is
`(|s|/|t|)^{n/2} = (s/t)^{n/2}`. Est. 60–100 lines (positivity of `K` on `ℛ`; `f` constant along
one flow line from `thm1569DilationPotential'`; the algebra). -/
def Thm1569NegKernelFlowScaleStatement (n Δ : ℕ) : Prop :=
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
        ∀ (t s : ℝ), t < 0 → s < 0 →
        ∀ Φ : SliceManifold R.flow t n → SliceManifold R.flow s n,
          Thm1569FlowMapLines R n x₀ t s Φ → ∀ z : SliceManifold R.flow t n,
            R.flow.regularPartHeatKernel x₀ ((z : R.flow.regularPart) : R.flow.SpaceTime) =
              (s / t) ^ ((n : ℝ) / 2) *
                R.flow.regularPartHeatKernel x₀ ((Φ z : R.flow.regularPart) : R.flow.SpaceTime)

/-! ## The glue -/

/-- **(2-pot-U-loc) over (FM-s), (FM-g), (K-rep), (K-cont), (K-scale).** With `V = X`: both
transported regular parts are push-forwards of `K(x₀;·) dg` along `ψ ∘ toSlice`, and the flow map
`Φ = toSlice⁻¹ ψ_s⁻¹ ψ_t toSlice` carries `K(x₀;·) dg_t` to `K(x₀;·) dg_s`
(`map_withDensity_of_bijective_homothety`, `λ = s/t`). -/
theorem thm1569DilationPotentialLocal_of_children {n Δ : ℕ}
    (hFS : Thm1569FlowMapSmoothStatement.{u} E n Δ)
    (hFG : Thm1569FlowMapMetricStatement.{u} E n Δ)
    (hRep : Thm1569NegKernelSliceRepStatement.{u} E n Δ)
    (hCont : Thm1569NegKernelSliceContinuousStatement.{u} E n Δ)
    (hScale : Thm1569NegKernelFlowScaleStatement.{u} E n Δ) :
    Thm1569DilationPotentialLocalStatement.{u} E n Δ := by
  intro _ hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp X _ _ _ hX ψ U hcl
    s t y _hy
  refine ⟨univ, isOpen_univ, mem_univ y, ?_⟩
  rw [Measure.restrict_univ, Measure.restrict_univ]
  have hR : R.times = Iic 0 := hZ.2.1
  have hIo : R.times.OrdConnected := by rw [hR]; exact ordConnected_Iic
  have hIn : R.times.Nontrivial := by
    rw [hR]
    exact ⟨-1, show (-1 : ℝ) ≤ 0 by norm_num, 0, show (0 : ℝ) ≤ 0 from le_rfl, by norm_num⟩
  have : SigmaCompactSpace (SliceManifold R.flow (s : ℝ) n) :=
    SliceManifold.sigmaCompactSpace hIo hIn
  have : SigmaCompactSpace (SliceManifold R.flow (t : ℝ) n) :=
    SliceManifold.sigmaCompactSpace hIo hIn
  have : BorelSpace (SliceManifold R.flow (s : ℝ) n) :=
    RicciFlow.Analysis.Heat.SmoothKernel.borelSpace_borelOf _
  have : BorelSpace (SliceManifold R.flow (t : ℝ) n) :=
    RicciFlow.Analysis.Heat.SmoothKernel.borelSpace_borelOf _
  have : NeZero (solitonScale s) := ⟨(solitonScale_pos s.2.1).ne'⟩
  have : NeZero (solitonScale t) := ⟨(solitonScale_pos t.2.1).ne'⟩
  have hs0 : (s : ℝ) < 0 := s.2.1
  have ht0 : (t : ℝ) < 0 := t.2.1
  have hval : ∀ (r : (thm1569Neg R).times) (a b : ScaledMetric (solitonScale r) X),
      a.val = b.val → a = b := by
    intro r a b h
    cases a
    cases b
    cases h
    rfl
  -- the slice maps of the regular slices land in `U`
  have hzU : ∀ z : SliceManifold R.flow t n,
      (ψ t (thm1569NegToSlice R n t z)).val ∈ U := by
    intro z
    refine (hcl.1 t _).1 ?_
    rw [ScaledMetric.mk_val, IsometryEquiv.symm_apply_apply]
    exact sliceManifold_mk_toSlice_mem t.2.2 z
  have hwU : ∀ w : SliceManifold R.flow s n,
      (ψ s (thm1569NegToSlice R n s w)).val ∈ U := by
    intro w
    refine (hcl.1 s _).1 ?_
    rw [ScaledMetric.mk_val, IsometryEquiv.symm_apply_apply]
    exact sliceManifold_mk_toSlice_mem s.2.2 w
  -- the flow map `Φ = toSlice⁻¹ ψ_s⁻¹ ψ_t toSlice` and its inverse
  have hΦex : ∀ z : SliceManifold R.flow t n, ∃ w : SliceManifold R.flow s n,
      thm1569NegToSlice R n s w =
        (ψ s).symm (ScaledMetric.mk
          (ψ t (thm1569NegToSlice R n t z)).val) :=
    fun z => thm1569_exists_sliceManifold_toSlice hlim hZ hW hn s.2.2 hs0 _
      ((hcl.1 s _).2 (hzU z))
  have hΨex : ∀ w : SliceManifold R.flow s n, ∃ z : SliceManifold R.flow t n,
      thm1569NegToSlice R n t z =
        (ψ t).symm (ScaledMetric.mk
          (ψ s (thm1569NegToSlice R n s w)).val) :=
    fun w => thm1569_exists_sliceManifold_toSlice hlim hZ hW hn t.2.2 ht0 _
      ((hcl.1 t _).2 (hwU w))
  choose Φ hΦ using hΦex
  have hΦψ : ∀ z : SliceManifold R.flow t n,
      (ψ s (thm1569NegToSlice R n s (Φ z))).val =
        (ψ t (thm1569NegToSlice R n t z)).val := by
    intro z
    rw [hΦ z, IsometryEquiv.apply_symm_apply]
  have hΦinj : Function.Injective Φ := by
    intro z z' h
    have h1 : (ψ t (thm1569NegToSlice R n t z)).val =
        (ψ t (thm1569NegToSlice R n t z')).val := by
      rw [← hΦψ z, ← hΦψ z', h]
    exact SliceManifold.injective_toSlice t.2.2 ((ψ t).injective (hval t _ _ h1))
  have hΦsurj : Function.Surjective Φ := by
    intro w
    obtain ⟨z, hz⟩ := hΨex w
    have h2 : (ψ s (thm1569NegToSlice R n s (Φ z))).val =
        (ψ s (thm1569NegToSlice R n s w)).val := by
      rw [hΦψ z, hz, IsometryEquiv.apply_symm_apply]
    exact ⟨z, SliceManifold.injective_toSlice s.2.2 ((ψ s).injective (hval s _ _ h2))⟩
  have hlines : Thm1569FlowMapLines R n x₀ t s Φ := by
    intro z
    obtain ⟨γ, hγ, hfl⟩ := hcl.2 _ (hzU z)
    refine ⟨γ, ?_, ?_, hfl⟩
    · rw [hγ t, ScaledMetric.mk_val, IsometryEquiv.symm_apply_apply]
      exact SliceManifold.mk_toSlice t.2.2 z
    · rw [hγ s, ← hΦ z]
      exact SliceManifold.mk_toSlice s.2.2 (Φ z)
  -- (FM-s), (FM-g), (K-scale), (K-cont)
  have hsm := hFS hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp t s ht0 hs0
    Φ hlines
  have hlam : (0 : ℝ) < s / t := div_pos_of_neg_of_neg hs0 ht0
  have hws : Measurable fun w : SliceManifold R.flow s n => ENNReal.ofReal
      (R.flow.regularPartHeatKernel x₀ ((w : R.flow.regularPart) : R.flow.SpaceTime)) :=
    ENNReal.measurable_ofReal.comp
      (hCont hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp s hs0).measurable
  have hmapΦ := map_withDensity_of_bijective_homothety (SliceManifold.metric R.flow t n)
    (SliceManifold.metric R.flow s n) hlam ⟨hΦinj, hΦsurj⟩
    (fun z => ⟨hsm.mdifferentiableAt (by simp), fun v w =>
      hFG hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp t s ht0 hs0 Φ hlines
        hsm z v w⟩) hws
    (w₁ := fun z => ENNReal.ofReal
      (R.flow.regularPartHeatKernel x₀ ((z : R.flow.regularPart) : R.flow.SpaceTime)))
    (fun z => by
      rw [hScale hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp t s ht0 hs0 Φ
        hlines z, ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _)])
  -- assembly
  have hψs := (continuous_val_scaledIso (ψ s)).measurable
  have hψt := (continuous_val_scaledIso (ψ t)).measurable
  have hιs := (continuous_thm1569NegToSlice R n s).measurable
  have hιt := (continuous_thm1569NegToSlice R n t).measurable
  rw [hRep hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp s,
    hRep hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp t,
    Measure.map_map hψs hιs, Measure.map_map hψt hιt, ← hmapΦ,
    Measure.map_map (hψs.comp hιs) hsm.continuous.measurable]
  congr 1
  funext z
  exact hΦψ z

/-- **Child (2) `Thm1569DilationModelStatement` over (FM-s), (FM-g), (K-rep), (K-cont),
(K-scale) and (2-ker).** -/
theorem thm1569DilationModel_of_flowMap_kernel {n Δ : ℕ}
    (hFS : Thm1569FlowMapSmoothStatement.{u} E n Δ)
    (hFG : Thm1569FlowMapMetricStatement.{u} E n Δ)
    (hRep : Thm1569NegKernelSliceRepStatement.{u} E n Δ)
    (hCont : Thm1569NegKernelSliceContinuousStatement.{u} E n Δ)
    (hScale : Thm1569NegKernelFlowScaleStatement.{u} E n Δ)
    (hKer : Thm1569DilationKernelRegularStatement.{u} E n Δ) :
    Thm1569DilationModelStatement.{u} E n Δ :=
  thm1569DilationModel_of_local_kernel
    (thm1569DilationPotentialLocal_of_children hFS hFG hRep hCont hScale) hKer

end RicciFlow.Bamler.Structure
