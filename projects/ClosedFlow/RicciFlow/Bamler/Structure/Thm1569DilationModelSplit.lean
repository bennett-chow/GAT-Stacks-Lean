/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569StructureSplit
import RicciFlow.Bamler.MetricFlow.HeatFlow

/-! # Theorem 15.69, child (2): the slice isometries carry a soliton model (J740)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69, proof l.5730–5732
("by Theorem 15.28(c),(d) it extends to a dilation on `𝒳`. Therefore `(𝒳, ν_{x∞;t})` is a
metric soliton").

The frozen node `Thm1569DilationModelStatement` (`Thm1569StructureSplit.lean`) is closed in
`thm1569DilationModel_of_children` over three children:

* `Thm1569DilationPotentialInvStatement` (new, below): `(ψ_s)_* μ_s = (ψ_t)_* μ_t`.
* `Thm1569DilationKernelRegularStatement` (new, below): dilation equivariance of the kernels at
  regular base points.
* `Thm1569RegularSliceDenseStatement` (frozen sibling, child (3) of J707): `ℛ_t` dense in `𝒳_t`.

Proved here, without children:

* `solitonModel_of_dilation` (generic assembly): over any soliton times, slice isometries `ψ`
  with potential invariance and kernel equivariance (`s/t = s'/t'`, `ψ_t x = ψ_{t'} x'`) are the
  slice maps of a `SolitonModel`; `ν'_{y;σ}` is the transported kernel at a pair of times
  realizing `σ` (`IsSolitonTimes.setOf_log_div_eq_Ici`).
* `kernel_dilation_eq_of_dense` (continuity extension): kernel equivariance on a dense set of base
  points extends to every base point (`continuous_kernelProbability`, weak topology `T2`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Generic steps (proved) -/

section Generic

variable {I : Set ℝ} {F : MetricFlow.{u} I} {X : Type u} [MetricSpace X] [MeasurableSpace X]
  [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
/-- The model-valued slice map of a scaled isometry is continuous. -/
theorem continuous_val_scaledIso {t : I} {c : ℝ≥0} [NeZero c]
    (ψ : F.Slice t ≃ᵢ ScaledMetric c X) : Continuous (fun x => (ψ x).val) :=
  ScaledMetric.continuous_val.comp ψ.continuous

/-- **Continuity extension of kernel equivariance.** If the transported kernels
`(ψ_s)_* ν_{x;s}` and `(ψ_{s'})_* ν_{ψ_{t'}⁻¹ ψ_t x; s'}` agree for `x` in a dense set `D`, they
agree for every `x` (both sides are weakly continuous in `x`). -/
theorem kernel_dilation_eq_of_dense {c : I → ℝ≥0} (hc : ∀ r, NeZero (c r))
    (ψ : ∀ t : I, F.Slice t ≃ᵢ ScaledMetric (c t) X) (s t s' t' : I) (hst : s ≤ t)
    (hst' : s' ≤ t') {D : Set (F.Slice t)} (hD : Dense D)
    (h : ∀ x ∈ D, (F.kernel s t hst x).map (fun y => (ψ s y).val) =
      (F.kernel s' t' hst' ((ψ t').symm (ScaledMetric.mk (ψ t x).val))).map
        (fun y => (ψ s' y).val)) (x : F.Slice t) :
    (F.kernel s t hst x).map (fun y => (ψ s y).val) =
      (F.kernel s' t' hst' ((ψ t').symm (ScaledMetric.mk (ψ t x).val))).map
        (fun y => (ψ s' y).val) := by
  have := hc t
  have hmap : ∀ r : I, Continuous (fun P : ProbabilityMeasure (F.Slice r) =>
      P.map (fun y => (ψ r y).val)) := fun r =>
    have := hc r
    ProbabilityMeasure.continuous_map (continuous_val_scaledIso (ψ r))
  have hx' : Continuous (fun x : F.Slice t => (ψ t').symm (ScaledMetric.mk (ψ t x).val)) :=
    (ψ t').symm.continuous.comp
      (ScaledMetric.continuous_mk.comp (continuous_val_scaledIso (ψ t)))
  have hL : Continuous (fun x => (F.kernelProbability s t hst x).map (fun y => (ψ s y).val)) :=
    (hmap s).comp (F.continuous_kernelProbability s t hst)
  have hR : Continuous (fun x => (F.kernelProbability s' t' hst'
      ((ψ t').symm (ScaledMetric.mk (ψ t x).val))).map (fun y => (ψ s' y).val)) :=
    (hmap s').comp ((F.continuous_kernelProbability s' t' hst').comp hx')
  have heq := Continuous.ext_on hD hL hR (fun x hx => Subtype.ext (h x hx))
  exact congrArg (fun P : ProbabilityMeasure X => (P : Measure X)) (congrFun heq x)

/-- **Generic soliton assembly** (journal Def. 3.42). Over soliton times, slice isometries
`ψ_t : 𝒳_t ≃ᵢ (X, √|t| d)` such that `(ψ_t)_* μ_t` does not depend on `t` and the transported
kernels are dilation-equivariant (`s/t = s'/t'`, base points with the same image) are the slice
maps of a soliton model. -/
theorem solitonModel_of_dilation (hI : IsSolitonTimes I) (μ : F.ConjugateHeatFlow)
    (ψ : ∀ t : I, F.Slice t ≃ᵢ ScaledMetric (solitonScale t) X)
    (hpot : ∀ s t : I, (μ.probability s : Measure (F.Slice s)).map (fun x => (ψ s x).val) =
      (μ.probability t : Measure (F.Slice t)).map (fun x => (ψ t x).val))
    (hker : ∀ (s t s' t' : I) (hst : s ≤ t) (hst' : s' ≤ t'), (s : ℝ) / t = s' / t' →
      ∀ x : F.Slice t, (F.kernel s t hst x).map (fun y => (ψ s y).val) =
        (F.kernel s' t' hst' ((ψ t').symm (ScaledMetric.mk (ψ t x).val))).map
          (fun y => (ψ s' y).val)) :
    ∃ S : SolitonModel hI F μ X, S.slice = ψ := by
  obtain ⟨t₀, ht₀⟩ := hI.nonempty
  have hex : ∀ σ : ℝ, 0 ≤ σ → ∃ s ∈ I, ∃ t ∈ I, s ≤ t ∧ Real.log (s / t) = σ := by
    intro σ hσ
    have hmem : σ ∈ {σ | ∃ s ∈ I, ∃ t ∈ I, s ≤ t ∧ Real.log (s / t) = σ} := by
      rw [hI.setOf_log_div_eq_Ici]
      exact hσ
    exact hmem
  choose sσ hsσ tσ htσ hstσ heσ using hex
  refine ⟨{ slice := ψ
            potential := (μ.probability ⟨t₀, ht₀⟩).map (fun x => (ψ ⟨t₀, ht₀⟩ x).val)
            map_probability := fun t => hpot t ⟨t₀, ht₀⟩
            measure := fun σ hσ y =>
              (F.kernelProbability ⟨sσ σ hσ, hsσ σ hσ⟩ ⟨tσ σ hσ, htσ σ hσ⟩ (hstσ σ hσ)
                ((ψ ⟨tσ σ hσ, htσ σ hσ⟩).symm (ScaledMetric.mk y))).map
                (fun z => (ψ ⟨sσ σ hσ, hsσ σ hσ⟩ z).val)
            map_kernel := ?_ }, rfl⟩
  intro s t hst x
  set σ := Real.log ((s : ℝ) / t)
  have hσ : 0 ≤ σ := Real.log_div_nonneg_of_le_of_neg hst (hI.neg t.2)
  have hpos : 0 < (s : ℝ) / t := div_pos_of_neg_of_neg (hI.neg s.2) (hI.neg t.2)
  have hpos' : 0 < sσ σ hσ / tσ σ hσ :=
    div_pos_of_neg_of_neg (hI.neg (hsσ σ hσ)) (hI.neg (htσ σ hσ))
  have hratio : (s : ℝ) / t = sσ σ hσ / tσ σ hσ :=
    Real.log_injOn_pos hpos hpos' (heσ σ hσ).symm
  exact hker s t ⟨sσ σ hσ, hsσ σ hσ⟩ ⟨tσ σ hσ, htσ σ hσ⟩ hst (hstσ σ hσ) hratio x

end Generic

/-! ## The children -/

variable (E) in
/-- **Child (2a): invariance of the potential measure** (TeX l.5731; journal Def. 3.42(2)). In the
setting of `Thm1569DilationModelStatement`, `(ψ_s)_* ν_{x₀;s} = (ψ_t)_* ν_{x₀;t}` for all
`s, t < 0`.

*Why true.* `R.conjugate = ν_{x₀;·}` (`𝒳_0 = {x₀}` by full support). On `ℛ_t`, `ν_{x₀;t}` has
density `K(x₀;·) = (4π|t|)^{-n/2} e^{-f}` (definition of `f`); by the clauses
`ψ_s⁻¹ ∘ ψ_t` maps `ℛ_t` onto `ℛ_s` along flow lines of `∂_𝔱 - ∇f`, along which `f` is constant
(`thm1569DilationPotential'`) and `dg` scales by `(s/t)^{n/2}` (trace of (15.70),
`thm1569PotentialTrace`). So the restrictions to `U` agree; `ν_{x₀;t}(𝒳_t ∖ ℛ_t) = 0` for every
`t < 0` (Thm 15.28(b), `thm1528NullSliceEvery`) gives the rest. Est. 150–250 lines (split:
regular part `U`; singular null set). -/
def Thm1569DilationPotentialInvStatement (n Δ : ℕ) : Prop :=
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
          ∀ s t : (thm1569Neg R).times,
            ((thm1569Neg R).conjugate.probability s :
                Measure ((thm1569Neg R).flow.Slice s)).map (fun x => (ψ s x).val) =
              ((thm1569Neg R).conjugate.probability t :
                Measure ((thm1569Neg R).flow.Slice t)).map (fun x => (ψ t x).val)

variable (E) in
/-- **Child (2b): kernel equivariance at regular base points** (TeX l.5731, "by Theorem
15.28(c),(d) it extends to a dilation on `𝒳`"). In the setting of
`Thm1569DilationModelStatement`, for `s ≤ t < 0`, `s' ≤ t' < 0` with `s/t = s'/t'` and `x ∈ ℛ_t`,
`(ψ_s)_* ν_{x;s} = (ψ_{s'})_* ν_{x';s'}` where `x' = ψ_{t'}⁻¹ ψ_t x`.

*Why true.* By the clauses, `D = ψ_{s'}⁻¹ ψ_s` (on each slice) moves `ℛ` along flow lines of
`∂_𝔱 - ∇f`; by (15.70) it is a parabolic dilation of the Ricci flow on `ℛ` by `λ = t'/t`, and it
preserves the heat operator `∂_𝔱 - Δ` up to the factor `λ`. For bounded continuous `h` on `X`,
`x ↦ ∫ h∘ψ_s dν_{x;s}` and `x ↦ ∫ h∘ψ_{s'} dν_{D x;s'}` are bounded heat flows on `ℛ_{(s,0)}` with
the same initial data, hence heat flows of `𝒳` (Thm 15.28(d)) that agree; (15.71) gives the same
for the kernels directly. Est. 200–300 lines (split: dilation is a heat-flow map on `ℛ`;
uniqueness via 15.28(d); integration against `h`). -/
def Thm1569DilationKernelRegularStatement (n Δ : ℕ) : Prop :=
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
          ∀ (s t s' t' : (thm1569Neg R).times) (hst : s ≤ t) (hst' : s' ≤ t'),
            (s : ℝ) / t = s' / t' → ∀ x : (thm1569Neg R).flow.Slice t,
            (⟨⟨t, t.2.2⟩, x⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
            ((thm1569Neg R).flow.kernel s t hst x).map (fun y => (ψ s y).val) =
              ((thm1569Neg R).flow.kernel s' t' hst'
                ((ψ t').symm (ScaledMetric.mk (ψ t x).val))).map (fun y => (ψ s' y).val)

/-! ## The glue -/

/-- **`Thm1569DilationModelStatement` over its children.** Potential invariance (2a); kernel
equivariance at regular base points (2b), extended to all base points by density of `ℛ_t`
(child (3)) and weak continuity (`kernel_dilation_eq_of_dense`); assembly by
`solitonModel_of_dilation`. -/
theorem thm1569DilationModel_of_children {n Δ : ℕ}
    (hPot : Thm1569DilationPotentialInvStatement.{u} E n Δ)
    (hKer : Thm1569DilationKernelRegularStatement.{u} E n Δ)
    (hDense : Thm1569RegularSliceDenseStatement.{u} E n Δ) :
    Thm1569DilationModelStatement.{u} E n Δ := by
  intro _ hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp hI X _ _ _ hX ψ U hcl
  refine solitonModel_of_dilation hI _ ψ
    (hPot hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp X hX ψ U hcl) ?_
  intro s t s' t' hst hst' hratio x
  exact kernel_dilation_eq_of_dense (c := fun r => solitonScale r)
    (fun r => ⟨(solitonScale_pos (hI.neg r.2)).ne'⟩) ψ s t s' t' hst hst'
    (hDense hn hcsr hΔ Y Z hlim φ R C hZ hW t)
    (fun x hx => hKer hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp X hX ψ U
      hcl s t s' t' hst hst' hratio x hx) x

end RicciFlow.Bamler.Structure
