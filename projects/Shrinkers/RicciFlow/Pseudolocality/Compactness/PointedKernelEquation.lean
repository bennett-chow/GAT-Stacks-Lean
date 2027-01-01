/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.ClosedPointedMetric
import RicciFlow.Geometry.Operator.LocalPullbackHeat
import RicciFlow.Geometry.Operator.ParabolicChart

/-! # Original pointed maps preserve the actual backward kernel equation -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.Schauder
open RicciFlow.Analysis.Parabolic.LocalCylinder
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.Pseudolocality.Compactness
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
variable {X : PointedRiemannianSeq.{u, uE, uH} I}
  {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M} {T : ℝ} {hT : 0 < T}
private local instance (L : ClosedPointedFlowLimit X g T hT) (k : ℕ) :
    SigmaCompactSpace (L.domain k) := isSigmaCompact_iff_sigmaCompactSpace.mp
  (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I (L.domain k).isOpen)

namespace ClosedPointedFlowLimit

omit [I.Boundaryless] in
/-- The same original pointed map gives joint smoothness of the pulled scalar
on each fixed exhaustion domain, with no new subsequence or map choice. -/
theorem local_pullback_density_contMDiffOn (L : ClosedPointedFlowLimit X g T hT)
    (u : ∀ i, ℝ → (X.obj i).M → ℝ) {J : Set ℝ}
    (hu : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (u i)) (J ×ˢ univ))
    (k n : ℕ) (hn : L.tail k ≤ n) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × L.domain k => u (L.subseq n) z.1 (L.maps.map n z.2.val))
      (J ×ˢ univ) := by
  have hf : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun z : ℝ × L.domain k => (z.1, L.localMap k n hn z.2)) :=
    contMDiff_fst.prodMk ((L.localDiffeomorph k n hn).contMDiff.comp contMDiff_snd)
  have hm : MapsTo (fun z : ℝ × L.domain k => (z.1, L.localMap k n hn z.2))
      (J ×ˢ univ) (J ×ˢ univ) := fun z hz => ⟨hz.1, mem_univ _⟩
  have hh := (hu (L.subseq n)).comp hf.contMDiffOn hm
  simpa only [Function.comp_def, Function.uncurry_apply_pair, L.localMap_eq k n hn] using hh

/-- The original pointed pullback satisfies the actual backward adjoint equation
for the same totalized local metric, on its eventual original tail. -/
theorem local_pullback_density_equation (L : ClosedPointedFlowLimit X g T hT)
    (u : ∀ i, ℝ → (X.obj i).M → ℝ) {J : Set ℝ}
    (hu : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (u i)) (J ×ˢ univ))
    (hPDE : ∀ i t, t ∈ J → ∀ x, HasDerivWithinAt (fun s => u i s x)
      (laplacian (LeviCivita (g i (-t))) (g i (-t)) (u i t) x -
        metricScalarAt (g i (-t)) x * u i t x) J t)
    (k n : ℕ) (hn : L.tail k ≤ n) {t : ℝ} (ht : t ∈ J) (x : L.domain k) :
    HasDerivWithinAt (fun s => u (L.subseq n) s (L.maps.map n x.val))
      (laplacian (LeviCivita (L.localMetric k n (-t))) (L.localMetric k n (-t))
        (fun y : L.domain k => u (L.subseq n) t (L.maps.map n y.val)) x -
        metricScalarAt (L.localMetric k n (-t)) x * u (L.subseq n) t (L.maps.map n x.val)) J t := by
  have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u (L.subseq n) t) :=
    (hu (L.subseq n)).comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun y => ⟨ht, mem_univ y⟩)
  have hh := RicciFlow.Geometry.Operator.hasDerivWithinAt_scalar_heat_localPull
    (fun s => g (L.subseq n) (-s)) (L.localMap k n hn) (L.localDiffeomorph k n hn)
    (u (L.subseq n)) x hs (hPDE (L.subseq n) t ht (L.localMap k n hn x))
  simpa only [L.localMetric_eq_pullback k n hn, Function.comp_def,
    L.localMap_eq k n hn] using hh

/-- The actual original pointed density solves the existing Euclidean cylinder
operator equation with the actual pulled metric and negative scalar potential. -/
theorem euclidean_local_pullback_density_equation (L : ClosedPointedFlowLimit X g T hT)
    (u : ∀ i, ℝ → (X.obj i).M → ℝ) {a b : ℝ} (hab : a < b)
    (hu : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (u i)) (Icc a b ×ˢ univ))
    (hPDE : ∀ i t, t ∈ Icc a b → ∀ x, HasDerivWithinAt (fun s => u i s x)
      (laplacian (LeviCivita (g i (-t))) (g i (-t)) (u i t) x -
        metricScalarAt (g i (-t)) x * u i t x) (Icc a b) t)
    (k n : ℕ) (hn : L.tail k ≤ n) (p : L.domain k)
    (z : ParabolicPoint (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (ht : z.time ∈ Icc a b)
    (hx : (toEuclidean (E := E)).symm z.space ∈ (extChartAt I p).target) :
    cylinderOperator a b (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
      (fun t y => Matrix.of (fun i j => parabolicChartPrincipalCoefficient
        (fun s => L.localMetric k n (-s)) p i j (parabolicPoint t y)))
      (fun t y => ∑ i, parabolicChartDriftCoefficient
        (fun s => L.localMetric k n (-s)) p i (parabolicPoint t y) •
          EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i)
      (parabolicEuclideanChartRepresentation I p
        (fun t x => u (L.subseq n) t (L.maps.map n x.val))) z.time z.space =
      parabolicChartPotentialCoefficient (I := I)
        (fun t x => -metricScalarAt (L.localMetric k n (-t)) x) p z *
      parabolicEuclideanChartRepresentation I p
        (fun t x => u (L.subseq n) t (L.maps.map n x.val)) z.time z.space := by
  have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x : L.domain k => u (L.subseq n) z.time (L.maps.map n x.val)) :=
    (L.local_pullback_density_contMDiffOn u hu k n hn).comp_contMDiff
      (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨ht, mem_univ x⟩)
  apply RicciFlow.Geometry.Operator.cylinder_equation_of_intrinsic_heat_equation
    a b (fun t => L.localMetric k n (-t))
    (fun t x => -metricScalarAt (L.localMetric k n (-t)) x) p _ z hs hx
    (uniqueDiffOn_Icc hab z.time ht)
  simpa only [neg_mul, sub_eq_add_neg] using
    L.local_pullback_density_equation u hu hPDE k n hn ht (euclideanChartPoint (I := I) p z)

end ClosedPointedFlowLimit
end RicciFlow.Pseudolocality.Compactness
