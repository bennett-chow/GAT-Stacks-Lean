/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedPrincipalMatrix
import RicciFlow.VolumeDichotomy.SignedTopField
import RicciFlow.VolumeDichotomy.SignedIntrinsicSpectrumRegularity
import RicciFlow.VolumeDichotomy.SignedExteriorCore

/-! # Identification of all three signed-core germs with the intrinsic curvature data -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set Matrix DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- The same neighborhood identifies all three spectral weights for every regularizer.
Only the frame on the quotient is used, and its lower basis vectors can be arbitrary. -/
theorem synchronous_signed_spectral_germs (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (hdim : Module.finrank ℝ E = 4) {x : M}
    {e : Fin 3 → TangentSpace I x} (G : PotentialSynchronousFrameAt g f x e)
    (hp : 0 < normGradSqFun g f x) :
    let μ := fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y)
    let H := horizontalHodgeSectionalMatrix g G.horizontal
    μ x 2 < μ x 0 → ∀ᶠ y in 𝓝 x,
      ((H y)*topLineProjection (H y)).trace = μ y 0 ∧
      (H y).trace-((H y)*topLineProjection (H y)).trace = μ y 1+μ y 2 ∧
      ∀ ε : ℝ, regularizedLowerBlockGap ε (H y) = Real.sqrt ((μ y 2-μ y 1)^2+ε^2) := by
  intro μ H hgap
  have hc := signedPrincipalSpectrum_continuousAt g f hdim hp
  have hne := (hc 2).eventually_lt (hc 0) hgap
  filter_upwards [G.orthonormal_germ,G.normal_germ,hne] with y hON hn hy
  let ν := G.normal
  let Y := G.horizontal
  let F : Fin 4 → TangentSpace I y := Fin.cons (ν y) (fun j => Y j y)
  have hF (i j : Fin 4) : g.inner y (F i) (F j) = if i = j then 1 else 0 := by
    refine Fin.cases ?_ (fun p => ?_) i <;> refine Fin.cases ?_ (fun q => ?_) j
    · simpa [F] using hON.1
    · simpa [F,g.symm y (ν y) (Y q y),Ne.symm (Fin.succ_ne_zero q)] using hON.2.1 q
    · simpa [F,Fin.succ_ne_zero p] using hON.2.1 p
    · simpa [F] using hON.2.2 p q
  obtain ⟨B,hB⟩ := basis_of_orthonormal_four_frame g y hdim F hF
  have ho (i j : Fin 4) : g.inner y (B i) (B j) = if i = j then 1 else 0 := by
    rw [hB,hB,hF]
  have hBn : B 0 = potentialUnitNormal g f y := (hB 0).trans hn
  have hmat : pointwiseHorizontalHodgeMatrix g y (fun j => B j.succ) =
      horizontalHodgeSectionalMatrix g Y y := by
    ext i j
    simp only [pointwiseHorizontalHodgeMatrix,horizontalHodgeSectionalMatrix,hB,F,Fin.cons_succ]
  have hv (ε : ℝ) : ((H y)*topLineProjection (H y)).trace = μ y 0 ∧
      (H y).trace-((H y)*topLineProjection (H y)).trace = μ y 1+μ y 2 ∧
      regularizedLowerBlockGap ε (H y) = Real.sqrt ((μ y 2-μ y 1)^2+ε^2) := by
    have hh := signedPrincipalSpectrum_local_matrix g hdim y B ho ε
    dsimp only at hh
    rw [hBn,hmat] at hh
    exact hh hy
  exact ⟨(hv 0).1,(hv 0).2.1,fun ε => (hv ε).2.2⟩

/-- Smooth scalar representatives used in the signed-core inequality agree near x with
the intrinsic top, lower trace and regularized lower gap. Hence the actual curvature
polynomial admits a smooth representative with the same pointwise differential bound. -/
theorem signed_core_test_intrinsic_germ
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hdim : Module.finrank ℝ E = 4) {x : M} {e : Fin 3 → TangentSpace I x}
    (G : PotentialSynchronousFrameAt g f x e) (hp : 0 < normGradSqFun g f x)
    (W B v : C^∞⟮I, M; ℝ⟯) (hW : ∀ y, W y ≠ 0) (N A α ε : ℝ) :
    let μ := fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y)
    let H := horizontalHodgeSectionalMatrix g G.horizontal
    let w := fun y => ((H y)*topLineProjection (H y)).trace
    μ x 2 < μ x 0 → (W : M → ℝ) =ᶠ[𝓝 x] w →
      (B : M → ℝ) =ᶠ[𝓝 x] (fun y => (H y).trace-w y) →
      (v : M → ℝ) =ᶠ[𝓝 x] (fun y => regularizedLowerBlockGap ε (H y)) →
      (signedCoreTest W B v hW N A α : M → ℝ) =ᶠ[𝓝 x] fun y =>
        let b := μ y 1+μ y 2
        μ y 0-(N+2*μ y 0)*b + A*b^2/μ y 0 + α*Real.sqrt ((μ y 2-μ y 1)^2+ε^2) := by
  intro μ H w hgap hw hb hv
  filter_upwards [synchronous_signed_spectral_germs g f hdim G hp hgap,hw,hb,hv]
    with y hy hwy hby hvy
  change W y + -N*B y + -2*(W y*B y) + A*((B y)^2/W y) + α*v y = _
  rw [hwy.trans hy.1,hby.trans hy.2.1,hvy.trans (hy.2.2 ε)]
  ring

end RicciFlow.VolumeDichotomy
