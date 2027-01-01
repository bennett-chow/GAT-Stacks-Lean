/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted work on the pulled back volume in ambient coordinates.
-/
import ComplexBasisRatio
import PolarizedGram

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
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "JJ" => canonicalRealTangentJ (E := E) (M := N)

omit [T2Space N] [SigmaCompactSpace N] in
/-- In a single holomorphic chart, convert the diagonal formula for the
pullback of a real (1,1)-form to its full real determinant. -/
theorem pullback_block {γ : Form E N 2} (hγ : IsClosedReal11 γ)
    (p : N) {z : E} (hz : z ∈ (chartAt E p).target)
    {m : ℕ} (u : Fin m → E → ℂ) (hu : ∀ i, AnalyticAt ℂ (u i) z)
    {H : Matrix (Fin m) (Fin m) ℂ} (hh : H.PosDef)
    (he : let x := (chartAt E p).symm z
      let D := mfderiv II II (chartAt E p).symm z
      let A := fderiv ℂ (fun y i => u i y) z
      ∀ w, γ x ![D w, JJ x (D w)] = (star (A w) ⬝ᵥ H *ᵥ A w).re) :
    let L := ambientColumns u (Module.finBasis ℂ E) z
    Real.sqrt (interleavedGram γ p ((chartAt E p).symm z)).det =
      (Lᴴ * H * L).det.re := by
  intro L
  let x := (chartAt E p).symm z
  let D : E →L[ℝ] TangentSpace II x := mfderiv II II (chartAt E p).symm z
  let A := fderiv ℂ (fun y i => u i y) z
  let b := fun v w => γ.twistedBilinear JJ x (D v) (D w)
  have hs (v w) : b v w = b w v := γ.twistedBilinear_symm JJ
    canonicalRealTangentJ_sq hγ.2 x (D v) (D w)
  have ha (v w y) : b (v + w) y = b v y + b w y := by
    simp only [b, map_add, _root_.add_apply]
  have hb (v) : b v v = (star (A v) ⬝ᵥ H *ᵥ A v).re := by
    rw [show b v v = γ x ![D v, JJ x (D v)] from γ.twistedBilinear_apply JJ x (D v) (D v)]
    exact he v
  have hL : Matrix.of (fun i j => A (Module.finBasis ℂ E j) i) = L := by
    dsimp only [A]
    rw [fderiv_pi (fun i => (hu i).differentiableAt)]
    rfl
  have hg : interleavedGram γ p x = realBlock (Lᴴ * H * L) := by
    have g := real_pair_matrix b hs ha A hh.isHermitian hb (Module.finBasis ℂ E)
    dsimp only at g
    rw [hL] at g
    rw [← g]
    ext i j
    unfold interleavedGram
    rw [show chartAt E p x = z from (chartAt E p).right_inv hz]
    exact (γ.twistedBilinear_apply JJ x _ _).symm
  rw [hg, real_block_det, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  exact (Complex.re_eq_norm.mpr (hh.posSemidef.conjTranspose_mul_mul_same L).det_nonneg).symm

end MMPCheck
end
