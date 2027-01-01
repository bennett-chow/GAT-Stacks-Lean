/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialExteriorAtlasSelector
import RicciFlow.VolumeDichotomy.SignedAxialExteriorAtlasPrincipal
import RicciFlow.VolumeDichotomy.SignedAxialExteriorAtlasTrace
import RicciFlow.VolumeDichotomy.SignedIntrinsicSpectrumRegularity

/-! # Actual smooth principal germs at every potential-regular simple-top point -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set Matrix DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology BigOperators Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy
private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
private local instance : ChartedSpace Mat Mat := chartedSpaceSelf _
private def exteriorGermEntry (i j : Fin 3) : Mat →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- The normal, unit top field, top value, and lower trace are all produced
from the genuine intrinsic spectrum. Only the top value is required simple;
pointwise lower principal bases may vary arbitrarily through lower ties. -/
theorem exists_exterior_smooth_principal_germ (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (hdim : Module.finrank ℝ E = 4) (x : M)
    (hp : 0 < normGradSqFun g f x)
    (hgap : signedPrincipalSpectrum g x (potentialUnitNormal g f x) 2 <
      signedPrincipalSpectrum g x (potentialUnitNormal g f x) 0) :
    ∃ (ν n : SmoothTangentField (I := I) (M := M)) (w b : C^∞⟮I, M; ℝ⟯),
      ∀ᶠ y in 𝓝 x,
        let μ := signedPrincipalSpectrum g y (potentialUnitNormal g f y)
        ν y = potentialUnitNormal g f y ∧ w y = μ 0 ∧ b y = μ 1 + μ 2 ∧
        ∃ e : Module.Basis (Fin 4) ℝ (TangentSpace I y),
          (∀ i j, g.inner y (e i) (e j) = if i = j then 1 else 0) ∧
          e 0 = ν y ∧ e 1 = n y ∧
          pointwiseHorizontalHodgeMatrix g y (fun i => e i.succ) = Matrix.diagonal μ ∧
          μ 1 ≤ μ 2 ∧ μ 2 < μ 0 := by
  let μ := signedPrincipalSpectrum g x (potentialUnitNormal g f x)
  obtain ⟨c, hc, hON, hd, ho, _⟩ := exists_frame_for_signedPrincipalSpectrum g hdim x _
    (potentialUnitNormal_unit g f x hp)
  obtain ⟨G⟩ := exists_potentialSynchronousFrameAt g f x hp (fun i => c i.succ)
    (fun i => by rw [← hc, hON]; exact ite_eq_right (Fin.succ_ne_zero i))
    (fun i j => by simpa only [Fin.succ_inj] using hON i.succ j.succ)
  let A := horizontalHodgeSectionalMatrix g G.horizontal
  have hA : ContMDiff I 𝓘(ℝ, Mat) ∞ A := fun y =>
    horizontalHodgeSectionalMatrix_contMDiffAt g G.horizontal y
  have hdiag : A x = Matrix.diagonal μ := G.hodge_center.trans hd
  obtain ⟨u, w, hu0, hw0, he⟩ := exists_smooth_manifold_isolated_top_coefficients
    A hA x μ hdiag (ho.trans_lt hgap) hgap
  let n := topCoefficientsField G.horizontal u
  have hunit : ∀ᶠ y in 𝓝 x, g.inner y (n y) (n y) = 1 ∧
      g.inner y (n y) (G.normal y) = 0 := by
    filter_upwards [he, G.orthonormal_germ] with y hy hyON
    exact ⟨(topCoefficientsField_normSq g G.horizontal u y hyON.2.2).trans hy.1,
      topCoefficientsField_horizontal g G.horizontal u y (G.normal y) hyON.2.1⟩
  have hEigen := signedPlaneTensor_top_field_eigen_germ g f hdim x
    (fun i => c i.succ) G u w (he.mono fun _ h => h.2)
  have hpos : ∀ᶠ y in 𝓝 x, 0 < normGradSqFun g f y :=
    (normGradSqFun_continuous g f.contMDiff).continuousAt.eventually (isOpen_Ioi.mem_nhds hp)
  have hnear : ∀ᶠ y in 𝓝 x,
      signedPrincipalSpectrum g y (potentialUnitNormal g f y) 2 < w y := by
    have ht := w.contMDiff.continuous.continuousAt.sub
      (signedPrincipalSpectrum_continuousAt g f hdim hp 2)
    have hz : 0 < w x - signedPrincipalSpectrum g x (potentialUnitNormal g f x) 2 := by
      rw [hw0]; exact sub_pos.mpr hgap
    filter_upwards [ht.eventually (isOpen_Ioi.mem_nhds hz)] with y hy
    exact sub_pos.mp hy
  have htrace : ContMDiff I 𝓘(ℝ) ∞ (fun y => (A y).trace) := by
    unfold Matrix.trace Matrix.diag
    apply ContMDiff.sum
    intro i _
    exact (exteriorGermEntry i i).contDiff.contMDiff.comp hA
  let b : C^∞⟮I, M; ℝ⟯ := ⟨fun y => (A y).trace-w y, htrace.sub w.contMDiff⟩
  refine ⟨G.normal, n, w, b, ?_⟩
  filter_upwards [G.normal_germ, G.orthonormal_germ, hunit, hEigen, hpos, hnear]
    with y hyν hyON hyn heig hyp hwy
  intro μy
  obtain ⟨c', hc', hON', hd', ho', _⟩ := exists_frame_for_signedPrincipalSpectrum g hdim y _
    (potentialUnitNormal_unit g f y hyp)
  have hcν : c' 0 = G.normal y := hc'.trans hyν.symm
  have hE := exterior_signedPlaneTensor_principal_components g G.normal y c' μy hON' hcν hd'
  obtain ⟨hwy0, hsign⟩ := exterior_unit_above_lower_tensor_eigenvector_sign g y c' μy hON'
    (signedPlaneTensor g G.normal y) hE (n y) (by rw [hcν]; exact hyn.2)
    hyn.1 ho' (w y) hwy heig
  have hgapY : μy 2 < μy 0 := hwy.trans_eq hwy0
  obtain ⟨e, he0, he1, heON, hed⟩ := exterior_principal_basis_with_signed_top
    g y c' μy hON' hd' (n y) hsign
  have ht := exterior_horizontal_gauge_trace g f hdim G.normal G.horizontal y hyON hyν hgapY
  refine ⟨hyν, hwy0, ?_, e, heON, he0.trans hcν, he1, hed, ho', hgapY⟩
  change (A y).trace - w y = μy 1 + μy 2
  change (A y).trace = μy 0 + μy 1 + μy 2 at ht
  linarith only [ht, hwy0]

/-- The intrinsic top value is smooth on the actual regular simple-top set. -/
theorem exterior_intrinsic_top_contMDiffAt (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (hdim : Module.finrank ℝ E = 4) (x : M)
    (hp : 0 < normGradSqFun g f x)
    (hgap : signedPrincipalSpectrum g x (potentialUnitNormal g f x) 2 <
      signedPrincipalSpectrum g x (potentialUnitNormal g f x) 0) :
    ContMDiffAt I 𝓘(ℝ) ∞
      (fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y) 0) x := by
  obtain ⟨ν, n, w, b, he⟩ := exists_exterior_smooth_principal_germ g f hdim x hp hgap
  have heq : (fun y => w y) =ᶠ[𝓝 x]
      (fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y) 0) :=
    he.mono fun _ h => h.2.1
  exact w.contMDiff.contMDiffAt.congr_of_eventuallyEq heq.symm

/-- The genuine lower trace stays smooth through a collision of the lower values. -/
theorem exterior_intrinsic_lower_trace_contMDiffAt (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (hdim : Module.finrank ℝ E = 4) (x : M)
    (hp : 0 < normGradSqFun g f x)
    (hgap : signedPrincipalSpectrum g x (potentialUnitNormal g f x) 2 <
      signedPrincipalSpectrum g x (potentialUnitNormal g f x) 0) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y) 1 +
      signedPrincipalSpectrum g y (potentialUnitNormal g f y) 2) x := by
  obtain ⟨ν, n, w, b, he⟩ := exists_exterior_smooth_principal_germ g f hdim x hp hgap
  have heq : (fun y => b y) =ᶠ[𝓝 x]
      (fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y) 1 +
        signedPrincipalSpectrum g y (potentialUnitNormal g f y) 2) :=
    he.mono fun _ h => h.2.2.1
  exact b.contMDiff.contMDiffAt.congr_of_eventuallyEq heq.symm

end RicciFlow.VolumeDichotomy
