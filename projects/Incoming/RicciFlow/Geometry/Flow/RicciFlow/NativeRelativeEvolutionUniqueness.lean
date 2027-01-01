/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeEvolutionUniqueness
import RicciFlow.Analysis.Sobolev.OpenFamilyForms
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction

/-! # Intrinsic equations and uniqueness for relative open evolutions -/
noncomputable section
open DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

theorem exists_native_open_intrinsic_equations
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {T C B KR KS : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ Icc (0 : ℝ) T, VectorConnectionBound q (g t) B)
    (hR : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (g t) x v v| ≤ KR * (g t).inner x v v)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M, |metricScalarAt (g t) x| ≤ KS)
    (U : TopologicalSpace.Opens M) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let qU := q.restrictOpen U
    let gU := fun t => (g t).restrictOpen U
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let jv := TensorH1ComplToTensorL2 q 1 0
    let jvU := TensorH1ComplToTensorL2 qU 1 0
    let Jv := vectorOpenH1Isometry q U
    let js := scalarH1ToL2 q
    let jsU := scalarH1ToL2 qU
    let Js := scalarOpenH1Isometry q U
    let Ls := scalarOpenL2Isometry q U
    ∃ (hbU : ∀ t ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set U) qU (gU t) C)
      (hAU : ∀ t ∈ Icc (0 : ℝ) T, VectorConnectionBound qU (gU t) B)
      (hRU : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : U) (v : TangentSpace I x),
        |ricciTensor (gU t) x v v| ≤ KR * (gU t).inner x v v)
      (_ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : U, |metricScalarAt (gU t) x| ≤ KS),
    (∀ L : TensorL2 1 0 qU →ₗᵢ[ℝ] TensorL2 1 0 q,
      (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := U),
        ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
          (∀ x : M, Y.val x = extendOpenTangentField U X.val x) ∧
          L (compactTangentTensorEquiv qU X) =
            (compactTangentTensorEquiv q Y : TensorL2 1 0 q)) →
      ∀ (u : TensorL2 1 0 qU) (a : timeL2 (TensorH1Compl qU 1 0) T)
        (v : C(Icc (0 : ℝ) T, TensorL2 1 0 qU))
        (p : timeH1 (TensorH1Compl qU 1 0 →L[ℝ] ℝ) T),
        (∀ᵐ t ∂ν, ∀ z, p.toFun t z = vectorMetricFamilyMass q g hb hA (pt t) (Jv (a t)) (Jv z)) ∧
        (∀ᵐ t ∂ν, ∀ z, p.deriv t z = vectorMetricFamilyFlux q g hb hA hR (pt t) (Jv (a t)) (Jv z)) ∧
        (∀ z, p.initial z = ⟪L u, jv (Jv z)⟫_ℝ) ∧
        (fun t => v (pt t)) =ᵐ[ν] (fun t => jvU (a t)) ∧
        (∀ t z, vectorL2FamilyMass q g hb t (L (v t)) (jv (Jv z)) = p.toFun t z) →
        p.toFun =ᵐ[ν] (fun t => vectorMetricFamilyMass qU gU hbU hAU (pt t) (a t)) ∧
        p.deriv =ᵐ[ν] (fun t => vectorMetricFamilyFlux qU gU hbU hAU hRU (pt t) (a t)) ∧
        p.initial = (innerSL ℝ u).comp jvU ∧
        (fun t => v (pt t)) =ᵐ[ν] (fun t => jvU (a t)) ∧
        (∀ t z, vectorL2FamilyMass qU gU hbU t (v t) (jvU z) = p.toFun t z)) ∧
    (      ∀ (u : Lp ℝ 2 (riemannianVolumeMeasure I U qU)) (a : timeL2 (TensorH1Compl qU 0 0) T)
        (v : C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I U qU)))
        (p : timeH1 (TensorH1Compl qU 0 0 →L[ℝ] ℝ) T),
        (∀ᵐ t ∂ν, ∀ z, p.toFun t z = scalarMetricFamilyMass q g hb (pt t) (Js (a t)) (Js z)) ∧
        (∀ᵐ t ∂ν, ∀ z, p.deriv t z = -scalarMetricFamilyEnergy q g hb (pt t) (Js (a t)) (Js z)) ∧
        (∀ z, p.initial z = ⟪Ls u, js (Js z)⟫_ℝ) ∧
        (fun t => v (pt t)) =ᵐ[ν] (fun t => jsU (a t)) ∧
        (∀ t z, scalarL2MetricFamilyMass q g hb t (Ls (v t)) (js (Js z)) = p.toFun t z) →
        p.toFun =ᵐ[ν] (fun t => scalarMetricFamilyMass qU gU hbU (pt t) (a t)) ∧
        p.deriv =ᵐ[ν] (fun t => -scalarMetricFamilyEnergy qU gU hbU (pt t) (a t)) ∧
        p.initial = (innerSL ℝ u).comp jsU ∧
        (fun t => v (pt t)) =ᵐ[ν] (fun t => jsU (a t)) ∧
        (∀ t z, scalarL2MetricFamilyMass qU gU hbU t (v t) (jsU z) = p.toFun t z))
 := by
  classical
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  intro _σ qU gU ν pt jv jvU Jv js jsU Js Ls
  obtain ⟨hbU, hAU, hRU, hScU, hv, hs, hsm, hvm⟩ :=
    exists_native_open_family_forms q g hb hA hR hSc U
  refine ⟨hbU, hAU, hRU, hScU, ?_, ?_⟩
  · intro L hL u a v p hp
    obtain ⟨hm, hd, hi, ha, ht⟩ := hp
    have hj (z : TensorH1Compl qU 1 0) : jv (Jv z) = L (jvU z) :=
      ((exists_unique_native_vector_open_H1_extension q U).choose_spec.1.2 L hL).1 z
    refine ⟨?_, ?_, ?_, ha, ?_⟩
    · filter_upwards [hm] with t hmt
      apply ContinuousLinearMap.ext
      intro z
      exact (hmt z).trans (hv (pt t) (a t) z).1
    · filter_upwards [hd] with t hdt
      apply ContinuousLinearMap.ext
      intro z
      exact (hdt z).trans (hv (pt t) (a t) z).2.2.2
    · apply ContinuousLinearMap.ext
      intro z
      rw [hi z, hj z, L.inner_map_map]
      rfl
    · intro t z
      calc
        _ = vectorL2FamilyMass q g hb t (L (v t)) (L (jvU z)) :=
          (hvm L hL t (v t) (jvU z)).1.symm
        _ = p.toFun t z := by rw [← hj z]; exact ht t z
  · intro u a v p hp
    obtain ⟨hm, hd, hi, ha, ht⟩ := hp
    have hj (z : TensorH1Compl qU 0 0) : js (Js z) = Ls (jsU z) :=
      scalarOpenH1Isometry_scalar q U z
    refine ⟨?_, ?_, ?_, ha, ?_⟩
    · filter_upwards [hm] with t hmt
      apply ContinuousLinearMap.ext
      intro z
      exact (hmt z).trans (hs (pt t) (a t) z).1
    · filter_upwards [hd] with t hdt
      apply ContinuousLinearMap.ext
      intro z
      exact (hdt z).trans (congrArg Neg.neg (hs (pt t) (a t) z).2)
    · apply ContinuousLinearMap.ext
      intro z
      rw [hi z, hj z, Ls.inner_map_map]
      rfl
    · intro t z
      calc
        _ = scalarL2MetricFamilyMass q g hb t (Ls (v t)) (Ls (jsU z)) :=
          (hsm t (v t) (jsU z)).symm
        _ = p.toFun t z := by rw [← hj z]; exact ht t z


theorem native_relative_vector_operators_unique
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C B KR KS : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hA : ∀ t ∈ Icc (0 : ℝ) T,
      VectorConnectionBound (S.family.metric c) (S.family.metric (c - t)) B)
    (hR : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric (c - t)) x v v| ≤
        KR * (S.family.metric (c - t)).inner x v v)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS)
    (U : TopologicalSpace.Opens M) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let qU := q.restrictOpen U
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let jv := TensorH1ComplToTensorL2 q 1 0
    let jvU := TensorH1ComplToTensorL2 qU 1 0
    let Jv := vectorOpenH1Isometry q U
    ∀ L₁ L₂ : TensorL2 1 0 qU →ₗᵢ[ℝ] TensorL2 1 0 q,
      (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := U),
        ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
          (∀ x : M, Y.val x = extendOpenTangentField U X.val x) ∧
          L₁ (compactTangentTensorEquiv qU X) =
            (compactTangentTensorEquiv q Y : TensorL2 1 0 q)) →
      (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := U),
        ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
          (∀ x : M, Y.val x = extendOpenTangentField U X.val x) ∧
          L₂ (compactTangentTensorEquiv qU X) =
            (compactTangentTensorEquiv q Y : TensorL2 1 0 q)) →
    ∀ (P₁ P₂ : TensorL2 1 0 qU →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 qU))
      (Q₁ Q₂ : TensorL2 1 0 qU →L[ℝ] timeL2 (TensorH1Compl qU 1 0) T),
      (∀ u : TensorL2 1 0 qU,
        ∃ p : timeH1 (TensorH1Compl qU 1 0 →L[ℝ] ℝ) T,
          (∀ᵐ t ∂ν, ∀ z, p.toFun t z = vectorMetricFamilyMass q g hb hA (pt t) (Jv (Q₁ u t))
            (Jv z)) ∧
          (∀ᵐ t ∂ν, ∀ z, p.deriv t z = vectorMetricFamilyFlux q g hb hA hR (pt t) (Jv (Q₁ u t))
            (Jv z)) ∧
          (∀ z, p.initial z = ⟪L₁ u, jv (Jv z)⟫_ℝ) ∧
          (fun t => (P₁ u) (pt t)) =ᵐ[ν] (fun t => jvU (Q₁ u t)) ∧
          (∀ t z, vectorL2FamilyMass q g hb t (L₁ ((P₁ u) t)) (jv (Jv z)) = p.toFun t z)) →
      (∀ u : TensorL2 1 0 qU,
        ∃ p : timeH1 (TensorH1Compl qU 1 0 →L[ℝ] ℝ) T,
          (∀ᵐ t ∂ν, ∀ z, p.toFun t z = vectorMetricFamilyMass q g hb hA (pt t) (Jv (Q₂ u t))
            (Jv z)) ∧
          (∀ᵐ t ∂ν, ∀ z, p.deriv t z = vectorMetricFamilyFlux q g hb hA hR (pt t) (Jv (Q₂ u t))
            (Jv z)) ∧
          (∀ z, p.initial z = ⟪L₂ u, jv (Jv z)⟫_ℝ) ∧
          (fun t => (P₂ u) (pt t)) =ᵐ[ν] (fun t => jvU (Q₂ u t)) ∧
          (∀ t z, vectorL2FamilyMass q g hb t (L₂ ((P₂ u) t)) (jv (Jv z)) = p.toFun t z)) →
      P₁ = P₂ ∧ Q₁ = Q₂
 := by
  classical
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  intro q g _σ qU ν pt jv jvU Jv L₁ L₂ hL₁ hL₂ P₁ P₂ Q₁ Q₂ h₁ h₂
  obtain ⟨hbU, hAU, hRU, hScU, hrv, _hrs⟩ :=
    exists_native_open_intrinsic_equations q g hT hb hA hR hSc U
  apply native_vector_evolution_operators_unique (solutionOnRestrictOpen S U)
    (isSolutionOn_restrictOpen S hS U) hT hKR hKS hreg hbU hAU hRU hScU P₁ P₂ Q₁ Q₂
  · intro u
    obtain ⟨p, hp⟩ := h₁ u
    exact ⟨p, hrv L₁ hL₁ u (Q₁ u) (P₁ u) p hp⟩
  · intro u
    obtain ⟨p, hp⟩ := h₂ u
    exact ⟨p, hrv L₂ hL₂ u (Q₂ u) (P₂ u) p hp⟩


theorem native_relative_scalar_operators_unique
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C B KR KS : ℝ} (hT : 0 < T) (_hKR : 0 ≤ KR) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hA : ∀ t ∈ Icc (0 : ℝ) T,
      VectorConnectionBound (S.family.metric c) (S.family.metric (c - t)) B)
    (hR : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric (c - t)) x v v| ≤
        KR * (S.family.metric (c - t)).inner x v v)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS)
    (U : TopologicalSpace.Opens M) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let qU := q.restrictOpen U
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let js := scalarH1ToL2 q
    let jsU := scalarH1ToL2 qU
    let Js := scalarOpenH1Isometry q U
    let Ls := scalarOpenL2Isometry q U
    ∀ (P₁ P₂ : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ] C(Icc (0 : ℝ) T, Lp ℝ 2
      (riemannianVolumeMeasure I U qU)))
      (Q₁ Q₂ : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ] timeL2 (TensorH1Compl qU 0 0) T),
      (∀ u : Lp ℝ 2 (riemannianVolumeMeasure I U qU),
        ∃ p : timeH1 (TensorH1Compl qU 0 0 →L[ℝ] ℝ) T,
          (∀ᵐ t ∂ν, ∀ z, p.toFun t z = scalarMetricFamilyMass q g hb (pt t) (Js (Q₁ u t)) (Js z)) ∧
          (∀ᵐ t ∂ν, ∀ z, p.deriv t z = -scalarMetricFamilyEnergy q g hb (pt t) (Js (Q₁ u t))
            (Js z)) ∧
          (∀ z, p.initial z = ⟪Ls u, js (Js z)⟫_ℝ) ∧
          (fun t => (P₁ u) (pt t)) =ᵐ[ν] (fun t => jsU (Q₁ u t)) ∧
          (∀ t z, scalarL2MetricFamilyMass q g hb t (Ls ((P₁ u) t)) (js (Js z)) = p.toFun t z)) →
      (∀ u : Lp ℝ 2 (riemannianVolumeMeasure I U qU),
        ∃ p : timeH1 (TensorH1Compl qU 0 0 →L[ℝ] ℝ) T,
          (∀ᵐ t ∂ν, ∀ z, p.toFun t z = scalarMetricFamilyMass q g hb (pt t) (Js (Q₂ u t)) (Js z)) ∧
          (∀ᵐ t ∂ν, ∀ z, p.deriv t z = -scalarMetricFamilyEnergy q g hb (pt t) (Js (Q₂ u t))
            (Js z)) ∧
          (∀ z, p.initial z = ⟪Ls u, js (Js z)⟫_ℝ) ∧
          (fun t => (P₂ u) (pt t)) =ᵐ[ν] (fun t => jsU (Q₂ u t)) ∧
          (∀ t z, scalarL2MetricFamilyMass q g hb t (Ls ((P₂ u) t)) (js (Js z)) = p.toFun t z)) →
      P₁ = P₂ ∧ Q₁ = Q₂
 := by
  classical
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  intro q g _σ qU ν pt js jsU Js Ls P₁ P₂ Q₁ Q₂ h₁ h₂
  obtain ⟨hbU, hAU, hRU, hScU, _hrv, hrs⟩ :=
    exists_native_open_intrinsic_equations q g hT hb hA hR hSc U
  apply native_scalar_evolution_operators_unique (solutionOnRestrictOpen S U)
    (isSolutionOn_restrictOpen S hS U) hT hKS hreg hbU hScU P₁ P₂ Q₁ Q₂
  · intro u
    obtain ⟨p, hp⟩ := h₁ u
    exact ⟨p, hrs u (Q₁ u) (P₁ u) p hp⟩
  · intro u
    obtain ⟨p, hp⟩ := h₂ u
    exact ⟨p, hrs u (Q₂ u) (P₂ u) p hp⟩

end DifferentialGeometry.PDE.RicciFlow
