/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentDiracDensityLp
public import Smoothability.Topology.TangentDiracScalarTest
public import Smoothability.Topology.TangentDiracWeakTerms
public import Smoothability.Topology.TangentSpinorDiracTestPairing
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The actual vector weak equation of original Dirac annihilators -/
public section
noncomputable section
open Bundle TauCeti MeasureTheory Module Set
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  (s : TangentSpinLift I M)
local instance weakDiracAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance weakDiracSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance weakDiracBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance weakDiracVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance weakDiracSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance weakDiracMem (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- ONE original L2 localization, chosen before unknowns and tests, turns every
native Dirac annihilator into a local vector weak solution of the ACTUAL Q.
All terms are separately integrable on whole original Haar. No weak gradients,
H1 membership or new representative of the original unknown are assumed. -/
theorem exists_spinorL2_coordinateLocalization_annihilator_weakEquation
    (a b : M) (β : Basis (Fin 4) ℝ F) (K : Set M) (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt F (TangentSpace I) a).baseSet)
    (hb : K ⊆ s.smoothFrameLiftCover.cover b) (Ω : TopologicalSpace.Opens F)
    (hΩK : (Ω : Set F) ⊆ (extChartAt I a) '' K)
    (hΩ : (Ω : Set F) ⊆ interior (extChartAt I a).target) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    let ν := (Module.finBasis ℝ F).addHaar
    let C := fun j y => (s.spinorDiracChartPrincipalCoefficient a b β j y).restrictScalars ℝ
    let Z := fun y => (s.spinorDiracChartTransposeZeroCoefficient a b β y).restrictScalars ℝ
    ∃ A : s.SpinorL2 →L[ℝ] Lp S 2 (ν.restrict Ω),
      (∀ ζ : s.SmoothSpinorL2, A (s.spinorL2Embedding ζ) =ᵐ[ν.restrict Ω]
        (fun x => (s.spinorConnectionChart b).continuousLinearMapAt ℝ x
          (s.toSpinorSection ζ x)) ∘ (extChartAt I a).symm) ∧
      ∀ v : s.SpinorL2,
        (∀ ψ : s.SmoothSpinorH1, inner ℂ (s.spinorH1Dirac (s.spinorH1Embedding ψ)) v = 0) →
        let w := fun y => chartVolumeDensity (I := I) a ((extChartAt I a).symm y) • A v y
        MemLp w 2 (ν.restrict Ω) ∧
          ∀ η : F → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ω →
            (∀ j, Integrable (fun y => fderiv ℝ η y (β j) • C j y (w y)) ν) ∧
            (∀ j, Integrable (fun y => η y • fderiv ℝ (C j) y (β j) (w y)) ν) ∧
            Integrable (fun y => η y • Z y (w y)) ν ∧
            (0 : S) = -(∑ j : Fin 4, ∫ y, fderiv ℝ η y (β j) • C j y (w y) ∂ν) -
              (∑ j : Fin 4, ∫ y, η y • fderiv ℝ (C j) y (β j) (w y) ∂ν) +
                ∫ y, η y • Z y (w y) ∂ν := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let ν := (Module.finBasis ℝ F).addHaar
  let R := ContinuousLinearMap.restrictScalarsL ℂ S S ℝ ℝ
  let C := fun j y => R (s.spinorDiracChartPrincipalCoefficient a b β j y)
  let Z := fun y => R (s.spinorDiracChartTransposeZeroCoefficient a b β y)
  let B := fun y => R (spinorHermitianAdjointRealCLM (s.spinorDiracChartZeroCoefficient a b y))
  let δ := fun y => chartVolumeDensity (I := I) a ((extChartAt I a).symm y)
  obtain ⟨A, hA, hraw⟩ :=
    s.exists_spinorL2_coordinateLocalization_annihilator_tests a b K hK ha hb Ω hΩK hΩ
  refine ⟨A, hA, fun v hv => ?_⟩
  let w := fun y => δ y • A v y
  have hw : MemLp w 2 (ν.restrict Ω) :=
    s.memLp_two_originalDiracChartDensity_smul a K hK ha Ω hΩK (A v) (Lp.memLp (A v))
  refine ⟨hw, fun η hη hc hs => ?_⟩
  have hbΩ (y : F) (hy : y ∈ (Ω : Set F)) :
      (extChartAt I a).symm y ∈ s.smoothFrameLiftCover.cover b := by
    obtain ⟨x, hx, rfl⟩ := hΩK hy
    have hxs : x ∈ (extChartAt I a).source := by
      simpa only [extChartAt_source, TangentBundle.trivializationAt_baseSet] using ha hx
    rw [(extChartAt I a).left_inv hxs]
    exact hb hx
  obtain ⟨hl, hd, hz, hbi⟩ :=
    s.integrable_spinorDiracChart_weak_terms ν a b β Ω Ω.isOpen hΩ hbΩ w hw η hη hc hs
  change (∀ j, Integrable (fun y => fderiv ℝ η y (β j) • C j y (w y)) ν) at hl
  change (∀ j, Integrable (fun y => η y • fderiv ℝ (C j) y (β j) (w y)) ν) at hd
  change Integrable (fun y => η y • B y (w y)) ν at hbi
  let z := fun y => -(∑ j : Fin 4, fderiv ℝ η y (β j) • C j y (w y)) +
    η y • B y (w y)
  have hsum : Integrable (fun y => ∑ j : Fin 4, fderiv ℝ η y (β j) • C j y (w y)) ν :=
    integrable_finsetSum Finset.univ (fun j _ => hl j)
  have hzi : Integrable z ν := hsum.neg.add hbi
  have hη0 (y : F) (hy : y ∉ tsupport η) : η y = 0 :=
    image_eq_zero_of_notMem_tsupport hy
  have hz0 (y : F) (hy : y ∉ tsupport η) : z y = 0 := by
    simp only [z, hη0 y hy, fderiv_of_notMem_tsupport ℝ hy, zero_apply,
      zero_smul, Finset.sum_const_zero, neg_zero, add_zero]
  have hcoord (i : Fin 4) : (∫ y, z y ∂ν) i = 0 := by
    let φ : F → S := fun y => η y • (Pi.single i 1 : S)
    have hφ : ContDiff ℝ ∞ φ := hη.smul_const _
    have hcφ : HasCompactSupport φ := hc.smul_right
    have hsφ : tsupport φ ⊆ Ω :=
      (tsupport_smul_subset_left η (fun _ => (Pi.single i 1 : S))).trans hs
    have he (y : F) : (δ y : ℂ) * spinorHermitian
        (s.spinorDiracChartOperator a b φ y) (A v y) = z y i :=
      s.spinorDiracChartOperator_scalarTest_pairing a b β η y
        (hη.differentiable (by simp) y) (δ y) (A v y) i
    have ht : (∫ y in Ω, z y i ∂ν) = 0 :=
      (integral_congr_ae (Filter.Eventually.of_forall he)).symm.trans
        (hraw v hv φ hφ hcφ hsφ).2
    have hwhole : (∫ y, z y i ∂ν) = 0 := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set F))
        (fun y hy => congrArg (fun u : S => u i) (hz0 y (fun hyη => hy (hs hyη))))]
      exact ht
    let ev : S →L[ℝ] ℂ := ContinuousLinearMap.proj i
    have heval := ev.integral_comp_comm hzi
    exact heval.symm.trans hwhole
  have hvec : (∫ y, z y ∂ν) = 0 := funext hcoord
  have hrawvec : -(∑ j : Fin 4, ∫ y, fderiv ℝ η y (β j) • C j y (w y) ∂ν) +
      (∫ y, η y • B y (w y) ∂ν) = 0 := by
    change (∫ y, -(∑ j : Fin 4, fderiv ℝ η y (β j) • C j y (w y)) +
      η y • B y (w y) ∂ν) = 0 at hvec
    rw [integral_add (f := fun y => -(∑ j : Fin 4, fderiv ℝ η y (β j) • C j y (w y)))
      hsum.neg hbi, integral_neg,
      integral_finsetSum Finset.univ (fun j _ => hl j)] at hvec
    exact hvec
  have hcorrection (y : F) (hy : y ∈ (Ω : Set F)) :
      Z y = B y + ∑ j : Fin 4, fderiv ℝ (C j) y (β j) := by
    have hder (j : Fin 4) : fderiv ℝ (C j) y (β j) =
        R (fderiv ℝ (s.spinorDiracChartPrincipalCoefficient a b β j) y (β j)) := by
      have hj := (s.contDiffOn_spinorDiracChartPrincipalCoefficient
        a b β j Ω hΩ hbΩ).differentiableOn (by simp)
      have heq := (R.hasFDerivAt.comp y
        (hj.differentiableAt (Ω.isOpen.mem_nhds hy)).hasFDerivAt).fderiv
      exact congrArg (fun L : F →L[ℝ] (S →L[ℝ] S) => L (β j)) heq
    change R (spinorHermitianAdjointRealCLM (s.spinorDiracChartZeroCoefficient a b y) +
      ∑ j : Fin 4, fderiv ℝ (s.spinorDiracChartPrincipalCoefficient a b β j) y (β j)) = _
    rw [map_add, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact (hder j).symm
  have hzsplit (y : F) : η y • Z y (w y) = η y • B y (w y) +
      ∑ j : Fin 4, η y • fderiv ℝ (C j) y (β j) (w y) := by
    by_cases hy : y ∈ (Ω : Set F)
    · rw [hcorrection y hy]
      simp only [_root_.add_apply, _root_.sum_apply, smul_add, Finset.smul_sum]
    · have hyη : y ∉ tsupport η := fun ht => hy (hs ht)
      simp only [hη0 y hyη, zero_smul, Finset.sum_const_zero, add_zero]
  have hzint : (∫ y, η y • Z y (w y) ∂ν) = (∫ y, η y • B y (w y) ∂ν) +
      ∑ j : Fin 4, ∫ y, η y • fderiv ℝ (C j) y (β j) (w y) ∂ν := by
    simp_rw [hzsplit]
    rw [integral_add hbi (integrable_finsetSum Finset.univ (fun j _ => hd j)),
      integral_finsetSum Finset.univ (fun j _ => hd j)]
  refine ⟨hl, hd, hz, ?_⟩
  change (0 : S) = -(∑ j : Fin 4, ∫ y, fderiv ℝ η y (β j) • C j y (w y) ∂ν) -
    (∑ j : Fin 4, ∫ y, η y • fderiv ℝ (C j) y (β j) (w y) ∂ν) +
      ∫ y, η y • Z y (w y) ∂ν
  rw [hzint]
  calc
    0 = -(∑ j : Fin 4, ∫ y, fderiv ℝ η y (β j) • C j y (w y) ∂ν) +
        (∫ y, η y • B y (w y) ∂ν) := hrawvec.symm
    _ = _ := by abel

end Smoothability.TangentSpinLift
