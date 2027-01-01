/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted work on the pulled back volume in ambient coordinates.
-/
import ComplexBasisRatio
import ChartWeight

noncomputable section
open Filter Set MeasureTheory Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof
open scoped Manifold ContDiff Topology ENNReal

namespace MMPCheck
open Projective DifferentialGeometry.PDE.RicciFlow
attribute [local instance] ComplexManifold.realIsManifold

variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

open Matrix
open scoped Matrix ComplexOrder

/-- The numerator is the unnormalized top power. The reference measure
in the denominator is Riemannian volume. -/
def ambientJacobian (h : SmoothRiemannianMetric II N) (γ : Form E N 2) (x : N) : ℝ :=
  ((Module.finrank ℂ E).factorial : ℝ) * volumeRatio γ (canonicalFundamentalForm h) x

omit [T2Space N] [SigmaCompactSpace N] in
/-- The paired real frame gives exactly the smooth chart density for the
denominator. The numerator is allowed to vanish. -/
theorem jacobian_ratio (h : SmoothRiemannianMetric II N) (hk : CanonicalKahlerPotential.IsKahler h)
    (γ : Form E N 2) (p : N) {z : E} (hz : z ∈ (chartAt E p).target) :
    let c := chartAt E p
    let ρ := MixedTrace.chartGramDensity h c (complexRealBasis (Module.finBasis ℂ E))
    ambientJacobian h γ (c.symm z) =
      ((Module.finrank ℂ E).factorial : ℝ) / ρ z *
        Real.sqrt (interleavedGram γ p (c.symm z)).det := by
  intro c ρ
  let x := c.symm z
  let e := complexRealBasis (Module.finBasis ℂ E)
  let D := mfderiv II II c.symm z
  let η := canonicalFundamentalForm h
  have eq : interleavedGram η p x =
      Matrix.of (fun i j => h.inner x (D (e i)) (D (e j))) := by
    ext i j
    unfold interleavedGram
    rw [show chartAt E p x = z from c.right_inv hz, Matrix.of_apply,
      canonicalFundamentalForm_apply h hk.1, hk.1]
    rfl
  have hv : Real.sqrt (interleavedGram η p x).det = ρ z := by rw [eq]; rfl
  have pos := (chart_denominator h p).2 z hz
  have hd : 0 < (interleavedGram η p x).det := Real.sqrt_pos.mp (hv.symm ▸ pos)
  unfold ambientJacobian
  rw [volume_ratio_chart γ η p (c.map_target hz), Real.sqrt_div' _ hd.le, hv]
  ring

end MMPCheck
end
