/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorDiracSupportedWeakData
public import Smoothability.Analysis.SupportedGraphMollification
public import Smoothability.Analysis.HaarMollifier

/-! # Supported smooth graph approximation of original Dirac annihilators -/
public section
noncomputable section
open Bundle TauCeti MeasureTheory Module Set Filter
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  (s : TangentSpinLift I M)
local instance supportedGraphAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance supportedGraphSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance supportedGraphBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance supportedGraphVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance supportedGraphSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance supportedGraphMem (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- ONE original native-compatible localization sends every native Dirac
annihilator, after a genuine compact cutoff, to actual smooth Q-graph
approximants with one compact buffer. No unknown weak gradient or H1
preimage is an input, and the actual cutoff forcing is retained. -/
theorem exists_spinorL2_coordinateLocalization_annihilator_graph
    (a b : M) (β : Basis (Fin 4) ℝ F) (K : Set M) (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt F (TangentSpace I) a).baseSet)
    (hb : K ⊆ s.smoothFrameLiftCover.cover b) (Ω : TopologicalSpace.Opens F)
    (hΩK : (Ω : Set F) ⊆ (extChartAt I a) '' K)
    (hΩ : (Ω : Set F) ⊆ interior (extChartAt I a).target) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    let ν := (Module.finBasis ℝ F).addHaar
    let C := fun j y => (s.spinorDiracChartPrincipalCoefficient a b β j y).restrictScalars ℝ
    ∃ A : s.SpinorL2 →L[ℝ] Lp S 2 (ν.restrict Ω),
      (∀ ζ : s.SmoothSpinorL2, A (s.spinorL2Embedding ζ) =ᵐ[ν.restrict Ω]
        (fun x => (s.spinorConnectionChart b).continuousLinearMapAt ℝ x
          (s.toSpinorSection ζ x)) ∘ (extChartAt I a).symm) ∧
      ∀ v : s.SpinorL2,
        (∀ ψ : s.SmoothSpinorH1, inner ℂ (s.spinorH1Dirac (s.spinorH1Embedding ψ)) v = 0) →
        ∀ χ : F → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ω →
        let w := fun y => chartVolumeDensity (I := I) a ((extChartAt I a).symm y) • A v y
        let u := fun y => χ y • w y
        let f := fun y => ∑ j : Fin 4, fderiv ℝ χ y (β j) • C j y (w y)
        MemLp u 2 ν ∧ MemLp f 2 ν ∧
          (∀ y, y ∉ tsupport χ → u y = 0 ∧ f y = 0) ∧
          ∃ Φ : ℝ → F → S,
          (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ L : Set F, IsCompact L ∧ L ⊆ Ω ∧
            ∀ ε : ℝ, 0 < ε → ε < ε₀ →
              ContDiff ℝ ∞ (Φ ε) ∧ tsupport (Φ ε) ⊆ L ∧
                tsupport (s.spinorDiracChartFormalTranspose a b β (Φ ε)) ⊆ L ∧
                MemLp (Φ ε) 2 ν ∧
                MemLp (s.spinorDiracChartFormalTranspose a b β (Φ ε)) 2 ν) ∧
          Tendsto (fun ε => eLpNorm (Φ ε - u) 2 ν) (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (fun ε => eLpNorm
            (s.spinorDiracChartFormalTranspose a b β (Φ ε) - f) 2 ν) (𝓝[>] 0) (𝓝 0) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let ν := (Module.finBasis ℝ F).addHaar
  let _ : Measure.IsNegInvariant ν := ⟨by
    change Measure.map (fun x : F => -x) ν = ν
    simpa only [neg_one_smul, abs_inv, abs_pow, abs_neg, abs_one, one_pow, inv_one,
      ENNReal.ofReal_one, one_smul] using
      (Measure.map_addHaar_smul ν (r := (-1 : ℝ)) (by norm_num))⟩
  let R := ContinuousLinearMap.restrictScalarsL ℂ S S ℝ ℝ
  let C := fun j y => R (s.spinorDiracChartPrincipalCoefficient a b β j y)
  let Z := fun y => R (s.spinorDiracChartTransposeZeroCoefficient a b β y)
  have hcover : ∀ y ∈ Ω, (extChartAt I a).symm y ∈ s.smoothFrameLiftCover.cover b := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hΩK hy
    have hxs : x ∈ (extChartAt I a).source := by
      simpa only [extChartAt_source, TangentBundle.trivializationAt_baseSet] using ha hx
    rw [(extChartAt I a).left_inv hxs]
    exact hb hx
  have hC (j : Fin 4) : ContDiffOn ℝ ∞ (C j) Ω := R.contDiff.comp_contDiffOn
    (s.contDiffOn_spinorDiracChartPrincipalCoefficient a b β j Ω hΩ hcover)
  have hZ : ContDiffOn ℝ ∞ Z Ω := R.contDiff.comp_contDiffOn
    (s.contDiffOn_spinorDiracChartTransposeZeroCoefficient a b β Ω Ω.isOpen hΩ hcover)
  obtain ⟨ρ, hρ, hcρ, _, hnρ, hmρ⟩ := exists_original_haar_mollifier ν
  obtain ⟨A, hA, hdata⟩ :=
    s.exists_spinorL2_coordinateLocalization_annihilator_cutoff a b β K hK ha hb Ω hΩK hΩ
  refine ⟨A, hA, fun v hv χ hχ hc hs => ?_⟩
  obtain ⟨hu, hf, hsupport, htests⟩ := hdata v hv χ hχ hc hs
  let w := fun y => chartVolumeDensity (I := I) a ((extChartAt I a).symm y) • A v y
  let u := fun y => χ y • w y
  let f := fun y => ∑ j : Fin 4, fderiv ℝ χ y (β j) • C j y (w y)
  have hw : FirstOrderGraphMollification.WeakEquation ν C Z β u f :=
    fun η hη hcη => (htests η hη hcη).2.2.2.2
  have huK : ∀ᵐ y ∂ν, y ∉ tsupport χ → u y = 0 :=
    Eventually.of_forall fun y hy => (hsupport y hy).1
  have hg := SupportedMollification.exists_supported_graph_mollification ν β hc.isCompact
    Ω.isOpen hs hC hZ hu hf huK hw hρ hcρ hnρ hmρ
  have he (φ : F → S) : FirstOrderGraphMollification.firstOrder C Z β φ =
      s.spinorDiracChartFormalTranspose a b β φ := rfl
  simp only [he] at hg
  exact ⟨hu, hf, hsupport, fun ε => L2ApproximateIdentity.mollify ν ρ ε u, hg⟩

end Smoothability.TangentSpinLift
