/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenChartCoareaLocal

/-! # The product chart of a regular split fiber

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_Slicing`, lines
6942–6975 (step 1: the product chart).

`SplitFiberProductChartStatementGen`: near a point `Φ v₀` of a smooth immersed chart `Φ` of
the regular fiber `{y(t, ·) = a}`, there is a smooth injective map `Ψ(b, v)` on an open set
`O ⊇ B̄_∞(a, ρ₀) × B̄(v₀, ε)` of `ℝ^k × ℝ²`, into `U`, with `y(Ψ(b, v)) = b` and
`Ψ(a, v) = Φ v`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-- **Child: the product chart of a regular split fiber.** Bamler III, proof of
`Prop_Slicing`, lines 6942–6975 (step 1). Hypotheses as in
`SplitFiberChartProductSliceStatementGen` (without injectivity of `Φ`). Conclusion: every
`v₀ ∈ B(0, R)` has `ε, ρ₀ > 0` with `B̄(v₀, ε) ⊆ B(0, R)`, an open
`O ⊇ B̄_∞(a, ρ₀) × B̄(v₀, ε)` of `ℝ^k × ℝ²` and a map `Ψ` smooth and injective on `O`, with
`Ψ(O) ⊆ U`, `y(t, Ψ(b, v)) = b` on `O`, and `(a, v) ∈ O`, `Ψ(a, v) = Φ v` for
`v ∈ B(v₀, 2ε)`.

Why true: in the chart `φ` at `p₀ = Φ v₀` put `F = y ∘ φ⁻¹`, `Φ̃ = φ ∘ Φ`, and let `N` be a
right inverse of the onto `dF(φ p₀)` (`RegularSplitFiber`). With `Θ(s, v) = Φ̃ v + N s`, the map
`G(s, v) = (F(Θ(s, v)), v)` has derivative the identity at `(0, v₀)` (as `F ∘ Φ̃ = a`), so it
is a local diffeomorphism there; `A ∘ Θ` (`A` a left inverse of the injective `dΘ(0, v₀)`)
is too, so `Θ` is injective near `(0, v₀)`. Then `Ψ = φ⁻¹ ∘ Θ ∘ G⁻¹` on a small neighbourhood
of `(a, v₀)` works, since `G(0, v) = (a, v)`.

Size: 250–350 lines (two applications of the inverse function theorem in a chart). -/
def SplitFiberProductChartStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (X : ClosedUnitRicciSource.{u} E) (y : Fin (n - 2) → ℝ → X.data.M → ℝ) (t : ℝ)
    (a : Fin (n - 2) → ℝ),
    (∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y j t)) →
    RegularSplitFiber X y t a →
    ∀ U : Set X.data.M, IsOpen U →
    ∀ (Φ : EuclideanSpace ℝ (Fin 2) → X.data.M) (R : ℝ),
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) ∞ Φ (Metric.ball 0 R) →
      MapsTo Φ (Metric.ball 0 R) (splitFiber y t a ∩ U) →
      (∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
        Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v)) →
      ∀ v₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, ∃ ε > 0, ∃ ρ₀ > 0,
        Metric.closedBall v₀ ε ⊆ Metric.ball 0 R ∧
        ∃ (Ψ : (Fin (n - 2) → ℝ) × EuclideanSpace ℝ (Fin 2) → X.data.M)
          (O : Set ((Fin (n - 2) → ℝ) × EuclideanSpace ℝ (Fin 2))),
          IsOpen O ∧ Metric.closedBall a ρ₀ ×ˢ Metric.closedBall v₀ ε ⊆ O ∧
          ContMDiffOn 𝓘(ℝ, (Fin (n - 2) → ℝ) × EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) ∞ Ψ O ∧
          InjOn Ψ O ∧ (∀ p ∈ O, Ψ p ∈ U ∧ ∀ j, y j t (Ψ p) = p.1 j) ∧
          ∀ v ∈ Metric.ball v₀ (2 * ε), (a, v) ∈ O ∧ Ψ (a, v) = Φ v

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Generic

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **The product chart, generic form.** -/
private theorem exists_productChart {k : ℕ} (Y : Fin k → M → ℝ)
    (hY : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (Y j)) (a : Fin k → ℝ) (U : Set M)
    (hU : IsOpen U) (Φ : EuclideanSpace ℝ (Fin 2) → M) (R : ℝ)
    (hΦ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) ∞ Φ (Metric.ball 0 R))
    (hmaps : MapsTo Φ (Metric.ball 0 R) ({x | ∀ j, Y j x = a j} ∩ U))
    (v₀ : EuclideanSpace ℝ (Fin 2)) (hv₀ : v₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)
    (hsurj : Function.Surjective
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) (fun x j => Y j x) (Φ v₀)))
    (himm : Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v₀)) :
    ∃ ε > 0, ∃ ρ₀ > 0, Metric.closedBall v₀ ε ⊆ Metric.ball 0 R ∧
      ∃ (Ψ : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2) → M)
        (O : Set ((Fin k → ℝ) × EuclideanSpace ℝ (Fin 2))),
        IsOpen O ∧ Metric.closedBall a ρ₀ ×ˢ Metric.closedBall v₀ ε ⊆ O ∧
        ContMDiffOn 𝓘(ℝ, (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) ∞ Ψ O ∧
        InjOn Ψ O ∧ (∀ p ∈ O, Ψ p ∈ U ∧ ∀ j, Y j (Ψ p) = p.1 j) ∧
        ∀ v ∈ Metric.ball v₀ (2 * ε), (a, v) ∈ O ∧ Ψ (a, v) = Φ v := by
  classical
  set p₀ := Φ v₀ with hp₀
  set φ := extChartAt 𝓘(ℝ, E) p₀ with hφ
  have hφt : IsOpen φ.target := isOpen_extChartAt_target p₀
  have hφs : IsOpen φ.source := isOpen_extChartAt_source p₀
  have hp₀s : p₀ ∈ φ.source := mem_extChartAt_source p₀
  have hp₀t : φ p₀ ∈ φ.target := mem_extChartAt_target p₀
  let Yv : M → (Fin k → ℝ) := fun x j => Y j x
  have hYv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) ∞ Yv := contMDiff_pi_space.2 fun j => hY j
  let Ft : E → (Fin k → ℝ) := fun x => Yv (φ.symm x)
  let Φt : EuclideanSpace ℝ (Fin 2) → E := fun v => φ (Φ v)
  have hFt : ContDiffOn ℝ ∞ Ft φ.target :=
    contMDiffOn_iff_contDiffOn.1 (hYv.comp_contMDiffOn (contMDiffOn_extChartAt_symm p₀))
  set W2 : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 R ∩ Φ ⁻¹' φ.source with hW2_def
  have hW2 : IsOpen W2 := hΦ.continuousOn.isOpen_inter_preimage Metric.isOpen_ball hφs
  have hΦt : ContDiffOn ℝ ∞ Φt W2 := by
    refine contMDiffOn_iff_contDiffOn.1 ?_
    have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ φ.source := by
      rw [hφ, extChartAt_source]
      exact contMDiffOn_extChartAt
    exact h1.comp (hΦ.mono inter_subset_left) fun v hv => hv.2
  have hv₀W : v₀ ∈ W2 := ⟨hv₀, hp₀s⟩
  have hFΦ : ∀ v ∈ W2, Ft (Φt v) = a := by
    intro v hv
    funext j
    change Y j (φ.symm (φ (Φ v))) = a j
    rw [φ.left_inv hv.2]
    exact (hmaps hv.1).1 j
  let dF := fderiv ℝ Ft (φ p₀)
  let dΦ := fderiv ℝ Φt v₀
  have hFd : HasFDerivAt Ft dF (φ p₀) :=
    ((hFt.contDiffAt (hφt.mem_nhds hp₀t)).differentiableAt (by simp)).hasFDerivAt
  have hΦd : HasFDerivAt Φt dΦ v₀ :=
    ((hΦt.contDiffAt (hW2.mem_nhds hv₀W)).differentiableAt (by simp)).hasFDerivAt
  have hFΦd : dF.comp dΦ = 0 := by
    have h1 : HasFDerivAt (Ft ∘ Φt) (dF.comp dΦ) v₀ := hFd.comp v₀ hΦd
    have h2 : HasFDerivAt (Ft ∘ Φt) (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin k → ℝ)) v₀ :=
      (hasFDerivAt_const a v₀).congr_of_eventuallyEq (by
        filter_upwards [hW2.mem_nhds hv₀W] with v hv
        exact hFΦ v hv)
    exact h1.unique h2
  have hmF : ∀ w, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) Yv p₀ w = dF w := by
    intro w
    rw [(hYv.mdifferentiableAt (by simp)).mfderiv]
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    rfl
  have hmΦ : ∀ w, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v₀ w = dΦ w := by
    intro w
    have hmd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v₀ :=
      (hΦ.mdifferentiableOn (by simp)).mdifferentiableAt (Metric.isOpen_ball.mem_nhds hv₀)
    rw [hmd.mfderiv]
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    rfl
  have hsF : Function.Surjective dF := fun s => by
    obtain ⟨w, hw⟩ := hsurj s
    exact ⟨w, (hmF w).symm.trans hw⟩
  have hiΦ : Function.Injective dΦ := fun w w' h => himm ((hmΦ w).trans (h.trans (hmΦ w').symm))
  obtain ⟨N0, hN0⟩ := (dF : E →ₗ[ℝ] (Fin k → ℝ)).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hsF)
  let N : (Fin k → ℝ) →L[ℝ] E := LinearMap.toContinuousLinearMap N0
  have hN : ∀ s, dF (N s) = s := fun s => LinearMap.congr_fun hN0 s
  have hdFΦ : ∀ v, dF (dΦ v) = 0 := fun v => by
    simpa using DFunLike.congr_fun hFΦd v
  -- the maps `Θ` and `G`
  let Θ : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2) → E := fun q => Φt q.2 + N q.1
  let G : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2) → (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2) :=
    fun q => (Ft (Θ q), q.2)
  set q₀ : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2) := (0, v₀) with hq₀_def
  have hΘc : ContDiffOn ℝ ∞ Θ {q | q.2 ∈ W2} :=
    (hΦt.comp contDiffOn_snd fun q hq => hq).add (N.contDiff.comp contDiff_fst).contDiffOn
  have hS2 : IsOpen {q : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2) | q.2 ∈ W2} :=
    hW2.preimage continuous_snd
  set V0 : Set ((Fin k → ℝ) × EuclideanSpace ℝ (Fin 2)) :=
    {q | q.2 ∈ W2} ∩ Θ ⁻¹' φ.target with hV0_def
  have hV0 : IsOpen V0 := hΘc.continuousOn.isOpen_inter_preimage hS2 hφt
  have hΘq₀ : Θ q₀ = φ p₀ := by
    change φ (Φ v₀) + N 0 = φ p₀
    rw [map_zero, add_zero]
  have hq₀V : q₀ ∈ V0 := ⟨hv₀W, by rw [mem_preimage, hΘq₀]; exact hp₀t⟩
  have hGc : ContDiffOn ℝ ∞ G V0 :=
    (hFt.comp (hΘc.mono inter_subset_left) fun q hq => hq.2).prodMk contDiffOn_snd
  let dΘ : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
    dΦ.comp (ContinuousLinearMap.snd ℝ _ _) + N.comp (ContinuousLinearMap.fst ℝ _ _)
  have hΘd : HasFDerivAt Θ dΘ q₀ := by
    have h := (hΦd.comp q₀ (hasFDerivAt_snd (p := q₀))).add
      (N.hasFDerivAt.comp q₀ (hasFDerivAt_fst (p := q₀)))
    exact h
  have hFd' : HasFDerivAt Ft dF (Θ q₀) := by rw [hΘq₀]; exact hFd
  have hdFΘ : ∀ q, dF (dΘ q) = q.1 := fun q => by
    simp [dΘ, hdFΦ, hN]
  have hGd : HasFDerivAt G (ContinuousLinearEquiv.refl ℝ
      ((Fin k → ℝ) × EuclideanSpace ℝ (Fin 2)) : _ →L[ℝ] _) q₀ := by
    have h1 : HasFDerivAt G ((dF.comp dΘ).prod (ContinuousLinearMap.snd ℝ (Fin k → ℝ)
        (EuclideanSpace ℝ (Fin 2)))) q₀ :=
      (hFd'.comp q₀ hΘd).prodMk (hasFDerivAt_snd (p := q₀))
    have heq : (dF.comp dΘ).prod (ContinuousLinearMap.snd ℝ (Fin k → ℝ)
        (EuclideanSpace ℝ (Fin 2))) = (ContinuousLinearEquiv.refl ℝ
          ((Fin k → ℝ) × EuclideanSpace ℝ (Fin 2)) : _ →L[ℝ] _) := by
      refine ContinuousLinearMap.ext fun q => ?_
      exact Prod.ext (hdFΘ q) rfl
    rw [heq] at h1
    exact h1
  have hGs := (hGc.contDiffAt (hV0.mem_nhds hq₀V)).hasStrictFDerivAt' hGd (by simp)
  let e1 := hGs.toOpenPartialHomeomorph G
  have he1 : ⇑e1 = G := rfl
  -- injectivity of `Θ` near `q₀`
  have hdΘinj : Function.Injective dΘ := by
    intro q q' h
    have hs : q.1 = q'.1 := by rw [← hdFΘ q, ← hdFΘ q', h]
    have h' : dΦ q.2 + N q.1 = dΦ q'.2 + N q'.1 := h
    rw [hs] at h'
    exact Prod.ext hs (hiΦ (add_right_cancel h'))
  let dΘl : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] E := dΘ
  obtain ⟨A0, hA0⟩ := dΘl.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (show Function.Injective dΘl from hdΘinj))
  let A : E →L[ℝ] (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2) := LinearMap.toContinuousLinearMap A0
  have hA : ∀ q, A (dΘ q) = q := fun q => LinearMap.congr_fun hA0 q
  have hHd : HasFDerivAt (fun q => A (Θ q)) (ContinuousLinearEquiv.refl ℝ
      ((Fin k → ℝ) × EuclideanSpace ℝ (Fin 2)) : _ →L[ℝ] _) q₀ := by
    have h1 : HasFDerivAt (fun q => A (Θ q)) (A.comp dΘ) q₀ := A.hasFDerivAt.comp q₀ hΘd
    have heq : A.comp dΘ = (ContinuousLinearEquiv.refl ℝ
        ((Fin k → ℝ) × EuclideanSpace ℝ (Fin 2)) : _ →L[ℝ] _) := by
      refine ContinuousLinearMap.ext fun q => ?_
      exact hA q
    rw [heq] at h1
    exact h1
  have hHs := ((A.contDiff.contDiffAt).comp q₀
    (hΘc.contDiffAt (hS2.mem_nhds hv₀W))).hasStrictFDerivAt' hHd (by simp)
  let e2 := hHs.toOpenPartialHomeomorph (fun q => A (Θ q))
  have he2 : ⇑e2 = fun q => A (Θ q) := rfl
  -- the good set
  have hGdc : ContinuousOn (fderiv ℝ G) V0 := hGc.continuousOn_fderiv_of_isOpen hV0 (by simp)
  have hφsc : ContinuousOn φ.symm φ.target :=
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) p₀).continuousOn
  have hΘU : ContinuousOn (fun q => φ.symm (Θ q)) V0 :=
    hφsc.comp (hΘc.continuousOn.mono inter_subset_left) fun q hq => hq.2
  set Wf : Set ((Fin k → ℝ) × EuclideanSpace ℝ (Fin 2)) :=
    ((V0 ∩ (fderiv ℝ G) ⁻¹' range (fun L : ((Fin k → ℝ) × EuclideanSpace ℝ (Fin 2)) ≃L[ℝ]
      ((Fin k → ℝ) × EuclideanSpace ℝ (Fin 2)) => (L : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2)
        →L[ℝ] (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2)))) ∩
      (V0 ∩ (fun q => φ.symm (Θ q)) ⁻¹' U)) ∩ (e1.source ∩ e2.source) with hWf_def
  have hWf : IsOpen Wf :=
    ((hGdc.isOpen_inter_preimage hV0 ContinuousLinearEquiv.isOpen).inter
      (hΘU.isOpen_inter_preimage hV0 hU)).inter (e1.open_source.inter e2.open_source)
  have hq₀W : q₀ ∈ Wf := by
    refine ⟨⟨⟨hq₀V, ?_⟩, hq₀V, ?_⟩, hGs.mem_toOpenPartialHomeomorph_source,
      hHs.mem_toOpenPartialHomeomorph_source⟩
    · exact ⟨ContinuousLinearEquiv.refl ℝ _, hGd.fderiv.symm⟩
    · change φ.symm (Θ q₀) ∈ U
      rw [hΘq₀, φ.left_inv hp₀s]
      exact (hmaps hv₀).2
  set O : Set ((Fin k → ℝ) × EuclideanSpace ℝ (Fin 2)) := e1.target ∩ e1.symm ⁻¹' Wf
    with hO_def
  have hO : IsOpen O := e1.continuousOn_symm.isOpen_inter_preimage e1.open_target hWf
  let Ψ : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2) → M := fun p => φ.symm (Θ (e1.symm p))
  -- the slice `b = a`
  have hslice : ∀ v, ((0 : Fin k → ℝ), v) ∈ Wf → (a, v) ∈ O ∧ Ψ (a, v) = Φ v := by
    intro v hv
    have hvW2 : v ∈ W2 := hv.1.1.1.1
    have hG0 : e1 (0, v) = (a, v) := by
      rw [he1]
      change (Ft (Φt v + N 0), v) = (a, v)
      rw [map_zero, add_zero, hFΦ v hvW2]
    have hsrc : ((0 : Fin k → ℝ), v) ∈ e1.source := hv.2.1
    have hinv : e1.symm (a, v) = (0, v) := by rw [← hG0]; exact e1.left_inv hsrc
    refine ⟨⟨hG0 ▸ e1.map_source hsrc, by rw [mem_preimage, hinv]; exact hv⟩, ?_⟩
    change φ.symm (Θ (e1.symm (a, v))) = Φ v
    rw [hinv]
    change φ.symm (φ (Φ v) + N 0) = Φ v
    rw [map_zero, add_zero, φ.left_inv hvW2.2]
  have ha₀O : (a, v₀) ∈ O := (hslice v₀ hq₀W).1
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO (a, v₀) ha₀O
  obtain ⟨r', hr', hr'W⟩ := Metric.isOpen_iff.1 hWf q₀ hq₀W
  obtain ⟨r'', hr'', hr''R⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball v₀ hv₀
  refine ⟨min (min (r / 2) (r' / 2)) (r'' / 2), by positivity, r / 2, by positivity,
    ?_, Ψ, O, hO, ?_, ?_, ?_, ?_, ?_⟩
  · refine (Metric.closedBall_subset_ball ?_).trans hr''R
    exact (min_le_right _ _).trans_lt (half_lt_self hr'')
  · rintro ⟨b, v⟩ ⟨hb, hv⟩
    refine hrO ?_
    rw [Metric.mem_ball, Prod.dist_eq]
    rw [Metric.mem_closedBall] at hb hv
    refine max_lt (hb.trans_lt (half_lt_self hr)) (hv.trans_lt ?_)
    exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr)
  · intro p hp
    have hq : e1.symm p ∈ Wf := hp.2
    obtain ⟨L, hL⟩ := hq.1.1.2
    have hqV : e1.symm p ∈ V0 := hq.1.1.1
    have hL' : (L : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2) →L[ℝ]
        (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2)) = fderiv ℝ G (e1.symm p) := hL
    have hGq : HasFDerivAt e1 (L : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2) →L[ℝ]
        (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2)) (e1.symm p) := by
      rw [he1, hL']
      exact ((hGc.contDiffAt (hV0.mem_nhds hqV)).differentiableAt (by simp)).hasFDerivAt
    have hsymm : ContDiffAt ℝ ∞ e1.symm p :=
      e1.contDiffAt_symm hp.1 hGq (hGc.contDiffAt (hV0.mem_nhds hqV))
    have hΘs : ContDiffAt ℝ ∞ (fun p => Θ (e1.symm p)) p :=
      (hΘc.contDiffAt (hS2.mem_nhds hqV.1)).comp p hsymm
    have hφq : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm (Θ (e1.symm p)) :=
      (contMDiffOn_extChartAt_symm p₀).contMDiffAt (hφt.mem_nhds hqV.2)
    exact (hφq.comp p (contMDiffAt_iff_contDiffAt.2 hΘs)).contMDiffWithinAt
  · intro p hp p' hp' h
    have hq := hp.2
    have hq' := hp'.2
    have hΘ : Θ (e1.symm p) = Θ (e1.symm p') := φ.symm.injOn hq.1.1.1.2 hq'.1.1.1.2 h
    have hq_eq : e1.symm p = e1.symm p' := by
      refine e2.injOn hq.2.2 hq'.2.2 ?_
      rw [he2]
      change A (Θ (e1.symm p)) = A (Θ (e1.symm p'))
      rw [hΘ]
    rw [← e1.right_inv hp.1, ← e1.right_inv hp'.1, hq_eq]
  · intro p hp
    have hq := hp.2
    refine ⟨hq.1.2.2, fun j => ?_⟩
    have hG : G (e1.symm p) = p := e1.right_inv hp.1
    have h1 := congrArg Prod.fst hG
    exact congrFun h1 j
  · intro v hv
    refine hslice v (hr'W ?_)
    rw [Metric.mem_ball] at hv
    have hε : 2 * min (min (r / 2) (r' / 2)) (r'' / 2) ≤ r' := by
      have := (min_le_left (min (r / 2) (r' / 2)) (r'' / 2)).trans (min_le_right _ _)
      linarith
    rw [Metric.mem_ball, Prod.dist_eq]
    change max (dist (0 : Fin k → ℝ) 0) (dist v v₀) < r'
    rw [dist_self]
    exact max_lt hr' (hv.trans_le hε)

end Generic

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-- **The product chart of a regular split fiber.** -/
theorem splitFiberProductChartGen {n : ℕ} : SplitFiberProductChartStatementGen.{u} E n := by
  intro _ _ X y t a hy hreg U hU Φ R hΦ hmaps himm v₀ hv₀
  exact exists_productChart (fun j => y j t) hy a U hU Φ R hΦ hmaps v₀ hv₀
    (hreg (Φ v₀) (hmaps hv₀).1) (himm v₀ hv₀)

end RicciFlow.Bamler.Structure
