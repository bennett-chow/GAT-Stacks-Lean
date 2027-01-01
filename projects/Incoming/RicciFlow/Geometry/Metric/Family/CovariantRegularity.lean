/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.HomPair
import DifferentialGeometry.Bundle.PartialMfderiv.Basic
import DifferentialGeometry.Bundle.ContinuousLinearMapSection.ParametricSmoothness
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.TensorThirdOrder
import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs

/-!
# Joint regularity of the actual moving Levi-Civita connection

The Koszul identity first gives all scalar tests against fixed smooth fields.
Smooth bundle inversion then recovers the covariant derivative as a Hom section,
and the intrinsic Hilbert--Schmidt pairing gives the covariant-gradient energy.
-/

noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Curvature.MetricFamilySmoothOn
open DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
/-- The actual Levi-Civita pairing varies jointly smoothly with the metric. -/
theorem covariantPair_jointContMDiffOn (hg : MetricFamilySmoothOn D g)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (g p.1).inner p.2
        ((LeviCivita (g p.1)).toFun Y p.2 (X p.2)) (Z p.2))
      (D.regular ×ˢ (univ : Set M)) := by
  intro p hp
  have hpair (U W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => (g q.1).inner q.2 (U q.2) (W q.2)) p :=
    hg.pairSmoothAt (D.regular_isOpen.mem_nhds hp.1) ![U, W]
  have hd (U W A : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => (d% (fun y => (g q.1).inner y (U y) (W y)))
          q.2 (A q.2)) p :=
    contMDiffAt_partial_mvfderiv_apply_infty (hpair U W) (A.contMDiff p.2)
  let bracket (U W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨VectorField.mlieBracket I U W, mlieBracket_contMDiff U.contMDiff W.contMDiff⟩
  have hs := (((((hd Y Z X).add (hd X Z Y)).sub (hd X Y Z)).add
    (hpair (bracket X Y) Z)).sub (hpair (bracket X Z) Y)).sub
      (hpair (bracket Y Z) X)
  have hh := (contMDiffAt_const (c := (1 / 2 : ℝ))).mul hs
  convert hh.contMDiffWithinAt using 1
  funext q
  have hk := koszul_identity (LeviCivita (g q.1))
    (LeviCivita_torsion_eq_zero (g q.1)) (LeviCivita_isMetricCompatible (g q.1))
    (X.contMDiff.mdifferentiable (by simp) q.2)
    (Y.contMDiff.mdifferentiable (by simp) q.2)
    (Z.contMDiff.mdifferentiable (by simp) q.2)
  change (g q.1).inner q.2 ((LeviCivita (g q.1)).toFun Y q.2 (X q.2)) (Z q.2) =
    (1 / 2 : ℝ) * (directionalDeriv (fun y => (g q.1).inner y (Y y) (Z y)) q.2 (X q.2) +
      directionalDeriv (fun y => (g q.1).inner y (X y) (Z y)) q.2 (Y q.2) -
      directionalDeriv (fun y => (g q.1).inner y (X y) (Y y)) q.2 (Z q.2) +
      (g q.1).inner q.2 (VectorField.mlieBracket I X Y q.2) (Z q.2) -
      (g q.1).inner q.2 (VectorField.mlieBracket I X Z q.2) (Y q.2) -
      (g q.1).inner q.2 (VectorField.mlieBracket I Y Z q.2) (X q.2))
  linarith only [hk]

/-- The actual Levi-Civita derivative of a fixed smooth field is jointly smooth. -/
theorem leviCivita_section_jointContMDiffOn (hg : MetricFamilySmoothOn D g)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : M × ℝ => (⟨p.1, (LeviCivita (g p.2)).toFun Y p.1⟩ :
        TotalSpace (E →L[ℝ] E) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x)))
      ((univ : Set M) ×ˢ D.regular) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hlow : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : M × ℝ => (⟨p.1, ((g p.2).inner p.1).comp
        ((LeviCivita (g p.2)).toFun Y p.1)⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      ((univ : Set M) ×ˢ D.regular) := by
    apply contMDiffOn_clm_section_of_apply
      (F₁ := E) (V₁ := TangentSpace I) (F₂ := E →L[ℝ] ℝ)
      (V₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ)
    intro X
    apply contMDiffOn_clm_section_of_apply
      (F₁ := E) (V₁ := TangentSpace I) (F₂ := ℝ) (V₂ := fun _ : M => ℝ)
    intro Z p hp
    rw [Bundle.contMDiffWithinAt_totalSpace]
    refine ⟨contMDiffWithinAt_fst, ?_⟩
    have hs : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun q : M × ℝ => (g q.2).inner q.1
          ((LeviCivita (g q.2)).toFun Y q.1 (X q.1)) (Z q.1))
        ((univ : Set M) ×ˢ D.regular) :=
      (hg.covariantPair_jointContMDiffOn X Y Z).comp
      (contMDiffOn_snd.prodMk contMDiffOn_fst) (fun _ h => ⟨h.2, h.1⟩)
    simpa using hs p hp
  have hmetric : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : M × ℝ => (⟨p.1, (g p.2).inner p.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      ((univ : Set M) ×ˢ D.regular) := by
    intro p hp
    exact ((hg.metricCLMSmoothAt (D.regular_isOpen.mem_nhds hp.2)).comp p
      (contMDiffAt_snd.prodMk contMDiffAt_fst)).contMDiffWithinAt
  have hinv (p : M × ℝ) : ((g p.2).inner p.1).IsInvertible := by
    let e := ((DifferentialGeometry.Geometry.Operator.metricFlatMap (g p.2) p.1).trans
      LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
    exact ⟨e, by ext v w; rfl⟩
  have hginv := ContMDiffOn.clm_bundle_inverse (𝕜 := ℝ) (I := I)
    (J := I.prod 𝓘(ℝ, ℝ)) (F₁ := E) (F₂ := E →L[ℝ] ℝ)
    (V₁ := TangentSpace I) (V₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ)
    (b := Prod.fst) (φ := fun p : M × ℝ => (g p.2).inner p.1) hmetric
    (fun p _ => hinv p)
  have hcomp := ContMDiffOn.clm_bundle_comp (𝕜 := ℝ) (I := I)
    (J := I.prod 𝓘(ℝ, ℝ)) (F₁ := E) (F₂ := E →L[ℝ] ℝ) (F₃ := E)
    (V₁ := TangentSpace I) (V₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ)
    (V₃ := TangentSpace I) (b := Prod.fst)
    (φ := fun p : M × ℝ => ((g p.2).inner p.1).comp
      ((LeviCivita (g p.2)).toFun Y p.1))
    (ψ := fun p : M × ℝ => ((g p.2).inner p.1).inverse) hginv hlow
  apply hcomp.congr
  intro p _
  congr 1
  obtain ⟨e, he⟩ := hinv p
  rw [← he]
  ext v
  simp

/-- Covariant-gradient energy uses the actual moving metric on both slots. -/
theorem covariantEnergyPair_jointContMDiffOn (hg : MetricFamilySmoothOn D g)
    (U W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : M × ℝ =>
        (Tensor0SBundle.MetricFiberData.hom
          (Tensor0SBundle.tangentMetricData (g p.2) p.1).metric
          (Tensor0SBundle.tangentMetricData (g p.2) p.1).metric).inner
          ((LeviCivita (g p.2)).toFun U p.1).toLinearMap
          ((LeviCivita (g p.2)).toFun W p.1).toLinearMap)
      ((univ : Set M) ×ˢ D.regular) :=
  hg.homPair_jointContMDiffOn _ _
    (hg.leviCivita_section_jointContMDiffOn U)
    (hg.leviCivita_section_jointContMDiffOn W)
end DifferentialGeometry.Geometry.Curvature.MetricFamilySmoothOn
end

