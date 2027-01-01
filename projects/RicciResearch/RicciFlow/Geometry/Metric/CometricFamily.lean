/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.OneFormRepresentations
import DifferentialGeometry.Bundle.Hom
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric.CometricFamilyRegularity

/-!
# Inverse-metric coefficients on arbitrary time sets

Joint smoothness of the metric on a closed time slab gives joint smoothness
of its inverse there. Using inversion of the metric's flat map retains the
endpoint regularity and does not require an open time interval.
-/

noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry.Manifold
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Metric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance : FiberBundle E (TangentSpace I : M → Type _) :=
  TangentSpace.fiberBundle (I := I) (M := M)
private local instance : VectorBundle ℝ E (TangentSpace I : M → Type _) :=
  TangentSpace.vectorBundle (I := I) (M := M)

/-- The actual inverse metric, acting on covectors, is jointly smooth on
every time set on which the metric is jointly smooth, including endpoints. -/
theorem inverseMetricSharpFib_jointContMDiffOn
    (g : ℝ → SmoothRiemannianMetric I M) {S : Set ℝ}
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : M × ℝ => (⟨p.1, (g p.2).inner p.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (univ ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E →L[ℝ] E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SModel 1 ℝ E →L[ℝ] E)
        (E := fun x : M => Tensor0SSpace 1 I x →L[ℝ] TangentSpace I x) p.1
        (inverseMetricSharpFib (g p.2) p.1)) (univ ×ˢ S) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hinvert (t : ℝ) (x : M) : ((g t).inner x).IsInvertible := by
    let e := ((metricFlatMap (g t) x).trans
      LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
    exact ⟨e, by ext v w; rfl⟩
  have hi := ContMDiffOn.clm_bundle_inverse (𝕜 := ℝ) (I := I)
    (J := I.prod 𝓘(ℝ, ℝ)) (F₁ := E) (F₂ := E →L[ℝ] ℝ)
    (V₁ := TangentSpace I) (V₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ)
    (b := Prod.fst) hg (fun p _ => hinvert p.2 p.1)
  apply contMDiffOn_clm_section_of_apply
  intro A
  have hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] ℝ) p.1 (cotangentToCLM (A p.1)))
      (univ ×ˢ S) :=
    (cotangentToCLM_contMDiff A).comp_contMDiffOn contMDiffOn_fst
  have h := ContMDiffOn.clm_bundle_apply (b := Prod.fst) hi hA
  apply h.congr
  intro p _
  congr 1
  obtain ⟨e, he⟩ := hinvert p.2 p.1
  apply e.injective
  change e.toContinuousLinearMap _ = e.toContinuousLinearMap _
  rw [he]
  have hcancel : (g p.2).inner p.1
      (((g p.2).inner p.1).inverse (cotangentToCLM (A p.1))) =
        cotangentToCLM (A p.1) := by
    rw [← he]
    simp
  rw [hcancel]
  apply ContinuousLinearMap.ext
  intro v
  rw [inverseMetricSharpFib_inner]
  rfl

private theorem raiseSlot_joint (s : ℕ)
    {S : Set ℝ}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : M × ℝ => (⟨p.1, (g_fam p.2).inner p.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (univ ×ˢ S))
    (Y : ∀ p : M × ℝ, Tensor0SBundle.Tensor0SSpace (s + 2) I p.1)
    (hY : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel (s + 2) ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel (s + 2) ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace (s + 2) I z) p.1 (Y p))
      ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel 1 (s + 1) ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 1 (s + 1) ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace 1 (s + 1) I z) p.1
        (cometricRaiseSlot0Fib (I := I) (g_fam p.2) s p.1 (Y p)))
      ((Set.univ : Set M) ×ˢ S) := by
  apply contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := Tensor0SBundle.Tensor0SModel 1 ℝ E)
    (V₁ := fun x : M => Tensor0SBundle.Tensor0SSpace 1 I x)
    (F₂ := Tensor0SBundle.Tensor0SModel (s + 1) ℝ E)
    (V₂ := fun x : M => Tensor0SBundle.Tensor0SSpace (s + 1) I x)
    (φ := fun p : M × ℝ => (show Tensor0SBundle.Tensor0SSpace 1 I p.1 →L[ℝ]
        Tensor0SBundle.Tensor0SSpace (s + 1) I p.1 from
      cometricRaiseSlot0Fib (I := I) (g_fam p.2) s p.1 (Y p)))
    (S := S)
  intro β
  have hsharp := inverseMetricSharpFib_jointContMDiffOn (I := I) g_fam hG
  have hβjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel 1 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 1 ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace 1 I z) p.1 (β p.1))
      ((Set.univ : Set M) ×ˢ S) := by
    have hβM : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel 1 ℝ E)) ∞
        (fun x : M => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 1 ℝ E)
          (E := fun z : M => Tensor0SBundle.Tensor0SSpace 1 I z) x (β x)) := β.contMDiff
    exact hβM.comp_contMDiffOn contMDiffOn_fst
  have hsharpβ : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) p.1
        (inverseMetricSharpFib (I := I) (g_fam p.2) p.1 (β p.1)))
      ((Set.univ : Set M) ×ˢ S) :=
    ContMDiffOn.clm_bundle_apply (b := Prod.fst) hsharp hβjoint
  set sharpβ : ∀ p : M × ℝ, TangentSpace I p.1 :=
    fun p => inverseMetricSharpFib (I := I) (g_fam p.2) p.1 (β p.1)
  have hraise := interiorProductField_jointContMDiffOn_vecJoint (I := I) (s := s + 1)
    (S := S) (X := sharpβ) hsharpβ (α := fun p => Y p) hY
  refine hraise.congr (fun p _ => ?_)
  change TotalSpace.mk' (Tensor0SBundle.Tensor0SModel (s + 1) ℝ E)
      (E := fun z : M => Tensor0SBundle.Tensor0SSpace (s + 1) I z) p.1
      (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) (s + 1) p.1
        (sharpβ p) (Y p)) =
    TotalSpace.mk' (Tensor0SBundle.Tensor0SModel (s + 1) ℝ E)
      (E := fun z : M => Tensor0SBundle.Tensor0SSpace (s + 1) I z) p.1
      ((show Tensor0SBundle.Tensor0SSpace 1 I p.1 →L[ℝ]
          Tensor0SBundle.Tensor0SSpace (s + 1) I p.1 from
        cometricRaiseSlot0Fib (I := I) (g_fam p.2) s p.1 (Y p)) (β p.1))
  congr 1

private theorem doubleTrace_apply_joint (p : ℕ)
    {S : Set ℝ}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : M × ℝ => (⟨p.1, (g_fam p.2).inner p.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (univ ×ˢ S))
    (Y : ∀ q : M × ℝ, Tensor0SBundle.Tensor0SSpace (p + 2) I q.1)
    (hY : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel (p + 2) ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel (p + 2) ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace (p + 2) I z) q.1 (Y q))
      ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel p ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel p ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace p I z) q.1
        (cometricDoubleTraceFib (I := I) (g_fam q.2) p q.1 (Y q)))
      ((Set.univ : Set M) ×ˢ S) := by
  have hraise := raiseSlot_joint (I := I) p g_fam hG Y hY
  have htrace := contractTraceField_jointContMDiffOn (I := I) 0 p
    (S := S)
    (fun q : M × ℝ => cometricRaiseSlot0Fib (I := I) (g_fam q.2) p q.1 (Y q))
    hraise
  have hunit : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel 0 ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 0 ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace 0 I z) q.1
        (DifferentialGeometry.Geometry.Connection.unitZeroSec (I := I) (M := M) q.1))
      ((Set.univ : Set M) ×ˢ S) :=
    (DifferentialGeometry.Geometry.Connection.unitZeroSec (I := I)
      (M := M)).contMDiff.comp_contMDiffOn
      contMDiffOn_fst
  have htraceUnit := ContMDiffOn.clm_bundle_apply (b := Prod.fst) htrace hunit
  refine htraceUnit.congr (fun q _ => ?_)
  congr 1
  apply Tensor0SBundle.Tensor0SSpace.toModel_injective
  beta_reduce
  rw [cometricDoubleTraceFib_toModel]
  rw [← model_contract_trace_raiseSlot0ModelL (E := E) p
    (cometricLmodel (I := I) (g_fam q.2) q.1)
    (Tensor0SBundle.Tensor0SSpace.toModel (Y q))]
  rw [contract_trace_unitZero_toModel (I := I) p q.1
    (cometricRaiseSlot0Fib (I := I) (g_fam q.2) p q.1 (Y q))]
  congr 1


/-- The inverse-metric double-trace coefficient is jointly smooth up to
any included time endpoints. No spatial frame is chosen in the coefficient. -/
theorem cometricDoubleTraceFib_jointContMDiffOn
    (g : ℝ → SmoothRiemannianMetric I M) {S : Set ℝ}
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : M × ℝ => (⟨p.1, (g p.2).inner p.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (univ ×ˢ S))
    (p : ℕ) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel (p + 2) p ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (TensorRSModel (p + 2) p ℝ E)
        (E := fun x : M => TensorRSSpace (p + 2) p I x) q.1
        (cometricDoubleTraceFib (g q.2) p q.1)) (univ ×ˢ S) := by
  apply contMDiffOn_clm_section_of_apply
  intro Y
  exact doubleTrace_apply_joint p g hg (fun q : M × ℝ => Y q.1)
    (Y.contMDiff.comp_contMDiffOn contMDiffOn_fst)

end RicciFlow.Geometry.Metric
