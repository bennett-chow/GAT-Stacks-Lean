/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.Bilinear
import RicciFlow.Geometry.Connection.GaugeFrame

/-! # Actual type (1,2) tensors transported by a smooth gauge

The transported tensor is s B(phi·,phi·), where s=phi⁻¹. Its coefficients
in the actual inverse frame and pulled-back metric are unchanged. The induced
connection is transported as well; parallelness is a conclusion.
-/

noncomputable section
open Bundle DifferentialGeometry
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

namespace ContMDiffSection
variable (B : Cₛ^∞⟮I; E →L[ℝ] E →L[ℝ] E,
    (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)⟯)
  (φ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
  (hφ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))))

/-- Full transport of a bilinear tangent tensor by the inverse gauge.
Smoothness is derived from that of the tensor and forward gauge. -/
def gaugeBilinear : Cₛ^∞⟮I; E →L[ℝ] E →L[ℝ] E,
    (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)⟯ := by
  refine ⟨fun x => (ContinuousLinearMap.compL ℝ _ _ _ (φ x).symm.toContinuousLinearMap).comp
    ((B x).bilinearComp (φ x).toContinuousLinearMap (φ x).toContinuousLinearMap), ?_⟩
  apply contMDiff_continuousLinearMap_section_of_apply
  intro X
  apply contMDiff_continuousLinearMap_section_of_apply
  intro Y
  have hi : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (φ x).symm.toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
        (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))) := by
    simpa only [ContinuousLinearMap.inverse_equiv] using
      hφ.clm_bundle_inverse (fun _ => ContinuousLinearMap.isInvertible_equiv)
  exact hi.clm_bundle_apply
    ((B.contMDiff.clm_bundle_apply (hφ.clm_bundle_apply X.contMDiff)).clm_bundle_apply
      (hφ.clm_bundle_apply Y.contMDiff))

theorem gaugeBilinear_apply (x : M) (v w : TangentSpace I x) :
    B.gaugeBilinear φ hφ x v w = (φ x).symm (B x (φ x v) (φ x w)) := rfl

/-- Every ordered coefficient is exactly unchanged in the pulled-back metric
and actual inverse frame. No orthogonality or smallness assumption is needed. -/
theorem gaugeBilinear_coefficient (g : SmoothRiemannianMetric I M)
    (x : M) (v w z : TangentSpace I x) :
    (g.gaugeMetric φ hφ).inner x
      (B.gaugeBilinear φ hφ x ((φ x).symm v) ((φ x).symm w)) ((φ x).symm z) =
      g.inner x (B x v w) z := by
  change g.inner x (φ x ((φ x).symm
    (B x (φ x ((φ x).symm v)) (φ x ((φ x).symm w))))) (φ x ((φ x).symm z)) = _
  simp only [ContinuousLinearEquiv.apply_symm_apply]

end ContMDiffSection

namespace CovariantDerivative

/-- The genuine induced type (1,2) connection commutes with full tensor
transport. The differentiation direction remains the same tangent vector. -/
theorem bilinear_gauge_apply
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (B : Cₛ^∞⟮I; E →L[ℝ] E →L[ℝ] E,
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)⟯)
    (φ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
        (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))))
    (x : M) (v a b : TangentSpace I x) :
    (pullbackFiberwiseLinearEquiv (fun x => (φ x).toLinearEquiv)
      (hφ.of_le (show (1 : WithTop ℕ∞) ≤ ∞ from by simp)).clm_bundle_map D).bilinear
        (B.gaugeBilinear φ hφ) x v a b =
      (φ x).symm (D.bilinear B x v (φ x a) (φ x b)) := by
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) x a
  obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) x b
  let FX : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun y => φ y (X y), hφ.clm_bundle_apply X.contMDiff⟩
  let FY : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun y => φ y (Y y), hφ.clm_bundle_apply Y.contMDiff⟩
  rw [← hX, ← hY, bilinear_apply]
  change _ = (φ x).symm (D.bilinear B x v (FX x) (FY x))
  rw [bilinear_apply]
  change (φ x).symm (D (fun y => φ y
      ((φ y).symm (B y (φ y (X y)) (φ y (Y y))))) x v) -
      (φ x).symm (B x (φ x ((φ x).symm (D FX x v))) (φ x (Y x))) -
      (φ x).symm (B x (φ x (X x)) (φ x ((φ x).symm (D FY x v)))) = _
  simp only [ContinuousLinearEquiv.apply_symm_apply, map_sub]
  rfl

/-- Full tensor transport preserves genuine parallelness for the transported
connection. No statement about a projection is assumed. -/
theorem bilinear_gauge_eq_zero
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (B : Cₛ^∞⟮I; E →L[ℝ] E →L[ℝ] E,
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)⟯)
    (φ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
        (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))))
    (x : M) (hB : D.bilinear B x = 0) :
    (pullbackFiberwiseLinearEquiv (fun x => (φ x).toLinearEquiv)
      (hφ.of_le (show (1 : WithTop ℕ∞) ≤ ∞ from by simp)).clm_bundle_map D).bilinear
        (B.gaugeBilinear φ hφ) x = 0 := by
  ext v a b
  rw [bilinear_gauge_apply, hB]
  simp

end CovariantDerivative
